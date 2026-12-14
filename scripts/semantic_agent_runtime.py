"""Local, checkpointed proposal loop and offline Lean evaluation. No CI model calls."""
from __future__ import annotations

import argparse
import hashlib
import http.client
import inspect
import json
import os
import re
import sqlite3
import tempfile
import time
from collections import Counter
from contextlib import closing
from pathlib import Path

import semantic_boundary as workload

ROUNDS = 4
MAX_OUTPUT = 64
ADAPTERS = ("openai", "ollama", "midpoint")


def require(condition, message="malformed trace"):
    if not condition:
        raise ValueError(message)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def decode(raw):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "duplicate JSON field")
        return dict(pairs)

    return json.loads(raw, object_pairs_hook=unique)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def protocol():
    """Pin both splits, proof templates, audit policy, prompts and transport."""
    root = workload.ROOT
    tasks = workload.DEV + workload.HOLDOUT
    require(len({t.module for t in tasks}) == len(tasks), "module leakage")
    files = [Path(__file__).resolve(), Path(workload.__file__).resolve(),
             root / "lean-toolchain", *(t.path for t in tasks)]
    inputs = {f.relative_to(root).as_posix(): digest(f.read_text(encoding="utf-8"))
              for f in files}
    # verify.py may be a compatibility shim. Pin the actual, self-contained
    # audit function used by Task.judge, independent of its module location.
    inputs["verify_axiom_output_allowlist"] = digest(
        inspect.getsource(workload.verify_axiom_output_allowlist))
    return digest(encode(inputs))


def manifest(split, adapter, model):
    require(adapter in ADAPTERS and split in workload.SPLITS)
    require(type(model) is str and re.fullmatch(r"[\w.:-]{1,80}", model), "invalid model alias")
    require((adapter == "midpoint") == (model == "midpoint"))
    return dict(protocol=protocol(), split=split, adapter=adapter, model=model, rounds=ROUNDS,
                tasks=[t.fn for t in workload.SPLITS[split]])


def nat(n):
    return type(n) is int and 0 <= n <= 10**12


def parse_response(adapter, data):
    if adapter == "openai":
        raw = data["choices"][0]["message"]["content"]
        usage = data.get("usage") or {}
        counts = [usage.get("prompt_tokens"), usage.get("completion_tokens")]
    else:
        raw = data["message"]["content"]
        counts = [data.get("prompt_eval_count"), data.get("eval_count")]
    tokens = counts if all(map(nat, counts)) else None
    try:
        require(type(raw) is str)
        proposal = decode(raw)
        workload.validate(proposal)
    except (ValueError, RecursionError):
        return dict(kind="invalid", tokens=tokens, proposal=None)
    return dict(kind="answer", tokens=tokens, proposal=proposal)


def infer(plan, port, prompt):
    """No bearer token, redirects, remote hosts, tools or raw response storage."""
    body = dict(model=plan["model"], messages=[dict(role="user", content=prompt)])
    if plan["adapter"] == "openai":
        path = "/v1/chat/completions"
        body.update(temperature=0, max_tokens=MAX_OUTPUT, response_format={"type": "json_object"})
    else:
        path = "/api/chat"
        body.update(stream=False, format="json", options=dict(temperature=0, num_predict=MAX_OUTPUT))
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=45)
    try:
        conn.request("POST", path, encode(body), {"Content-Type": "application/json"})
        response = conn.getresponse()
        require(response.status == 200, "model HTTP error")
        payload = response.read(65537)
        require(len(payload) <= 65536, "oversize response")
        return parse_response(plan["adapter"], decode(payload))
    except (OSError, http.client.HTTPException, ValueError, KeyError, IndexError,
            TypeError, AttributeError, RecursionError):
        return dict(kind="transport", proposal=None, tokens=None)
    finally:
        conn.close()


def save(path, state):
    """Atomic publication under the per-run writer lock."""
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n",
                                     dir=path.parent, delete=False) as temp:
        temp.write(json.dumps(dict(state, checksum=digest(encode(state))), sort_keys=True,
                              indent=2, ensure_ascii=False) + "\n")
        temp.flush()
        os.fsync(temp.fileno())
    os.replace(temp.name, path)


def read(path):
    state = decode(path.read_bytes())
    require(state.pop("checksum") == digest(encode(state)), "damaged checkpoint")
    return state


def check_answer(row):
    require(set(row) == {"kind", "proposal", "tokens", "ms"})
    require(nat(row["ms"]))
    counts = row["tokens"]
    require(counts is None or (type(counts) is list and len(counts) == 2 and all(map(nat, counts))))
    if row["kind"] == "answer":
        workload.validate(row["proposal"])
    else:
        require(row["kind"] in ("transport", "invalid", "interrupted") and row["proposal"] is None)
        if row["kind"] != "invalid":
            require(counts is None)


def reservation(task, turn, prompt):
    return dict(task=task.fn, turn=turn, prompt_sha256=digest(prompt))


def verdict(task, answer):
    check_answer(answer)
    if answer["kind"] == "answer":
        return task.judge(answer["proposal"])
    return {"status": answer["kind"]}


def walk(state, persist=None, client=None, stop_after=None):
    """Reconstruct the legal next step. With no client, accept only complete runs."""
    plan, events = state["plan"], state["events"]
    require(set(state) == {"plan", "events"} and type(events) is list)
    expected = manifest(plan["split"], plan["adapter"], plan["model"])
    require(encode(plan) == encode(expected), "protocol or task drift")
    i = calls = 0
    for task in workload.SPLITS[plan["split"]]:
        samples = task.observe()
        history = []
        for turn in range(1, ROUNDS + 1):
            prompt = workload.prompt(samples, history)
            header = reservation(task, turn, prompt)
            baseline = None
            if plan["adapter"] == "midpoint":
                op, lo, hi = workload.bounds(samples, history)
                baseline = dict(kind="answer", tokens=[0, 0], proposal=dict(op=op, cut=(lo + hi) // 2))
            if i == len(events):
                require(client is not None, "incomplete trace")
                if stop_after is not None and calls >= stop_after:
                    return False
                event = dict(header)
                events.append(event)
                persist(state)  # Reserve budget before any external call.
                started = time.monotonic_ns()
                answer = baseline or client(prompt)
                event["answer"] = dict(answer, ms=(time.monotonic_ns() - started) // 1_000_000)
                calls += 1
                persist(state)  # A subsequent Lean failure must not re-query the model.
            event = events[i]
            require(encode({k: event[k] for k in header}) == encode(header), "wrong task or prompt")
            if "verdict" not in event:
                require(client is not None and i == len(events) - 1, "incomplete event")
                require(set(event) in (set(header), set(header) | {"answer"}))
                if "answer" not in event:
                    # The previous request might have reached the server. Charge the turn once.
                    event["answer"] = dict(kind="interrupted", proposal=None, ms=0, tokens=None)
                event["verdict"] = verdict(task, event["answer"])
                persist(state)
            else:
                require(set(event) == set(header) | {"answer", "verdict"})
                actual = verdict(task, event["answer"])
                require(encode(event["verdict"]) == encode(actual), "Lean replay mismatch")
            if baseline and event["answer"]["kind"] != "interrupted":
                require(encode(dict(baseline, ms=event["answer"]["ms"])) == encode(event["answer"]))
            history.append(dict(proposal=event["answer"]["proposal"], verdict=event["verdict"]))
            i += 1
            if event["verdict"]["status"] == "proved":
                break
    require(i == len(events), "extra events")
    return True


def metrics(state):
    events = state["events"]
    usage = [e["answer"]["tokens"] for e in events if e["answer"]["tokens"] is not None]
    proofs = {e["task"]: e["turn"] for e in events if e["verdict"]["status"] == "proved"}
    tasks = state["plan"]["tasks"]
    return dict(total=len(tasks), first=sum(t == 1 for t in proofs.values()), solved=len(proofs),
                attempts=len(events), solved_at={t: proofs.get(t) for t in tasks},
                outcomes=dict(Counter(e["verdict"]["status"] for e in events)),
                known_input=sum(x for x, _ in usage), known_output=sum(y for _, y in usage),
                unknown_usage=len(events) - len(usage), model_ms=sum(e["answer"]["ms"] for e in events))


def evaluate(path):
    state = read(path)
    walk(state)
    return metrics(state)


def run(path, plan, client, stop_after=None):
    # SQLite supplies a process-scoped, crash-released writer lock, including on Windows.
    with closing(sqlite3.connect(str(path) + ".lock", timeout=0)) as lock:
        lock.execute("BEGIN IMMEDIATE")
        state = read(path) if path.exists() else dict(plan=plan, events=[])
        require(encode(plan) == encode(state["plan"]), "run configuration changed")
        if walk(state, lambda s: save(path, s), client, stop_after):
            return metrics(state)
        return {"paused_after": len(state["events"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("freeze")
    commands.add_parser("evaluate").add_argument("trace", type=Path)
    job = commands.add_parser("run")
    job.add_argument("trace", type=Path)
    job.add_argument("--split", choices=workload.SPLITS, required=True)
    job.add_argument("--adapter", choices=ADAPTERS, default="openai")
    job.add_argument("--model", required=True, help="public local model alias")
    job.add_argument("--port", type=int)
    job.add_argument("--protocol", required=True, help="digest printed by freeze")
    job.add_argument("--stop-after", type=int, help="pause after N new model requests")
    args = parser.parse_args()
    if args.mode == "freeze":
        print(protocol())
    elif args.mode == "evaluate":
        print(encode(evaluate(args.trace)))
    else:
        require(args.adapter == "midpoint" or (args.port and 1 <= args.port <= 65535))
        require(args.stop_after is None or args.stop_after > 0)
        plan = manifest(args.split, args.adapter, args.model)
        require(args.protocol == plan["protocol"], "protocol changed")
        print(encode(run(args.trace, plan, lambda p: infer(plan, args.port, p), args.stop_after)))


if __name__ == "__main__":
    main()
