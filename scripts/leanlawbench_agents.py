"""Dispatch bounded local agents and replay their Lean feedback against a TaskSpec batch."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

import evaluate_semantic_agents as frozen
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt


def dispatch(jobs, workers, execute):
    rt.require(1 <= workers <= 3 and 1 <= len(jobs) <= 8, "invalid parallelism or agent count")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(execute, jobs))


def summarize(tasks, state, replay_protocol):
    """Only called after the complete event stream has passed rt.walk."""
    plan = state["plan"]
    records = []
    for name in plan["tasks"]:
        key = "boundary/" + name
        events = [e for e in state["events"] if e["task"] == name]
        answers = [e["answer"] for e in events]
        usage = [a["tokens"] for a in answers if a["tokens"] is not None]
        records.append(dict(
            task_id=key, task_sha256=spec.digest(tasks[key]), evidence_sha256=spec.digest(events),
            downstream_ref=None, turns=len(events), first=events[0]["verdict"]["status"],
            final=events[-1]["verdict"]["status"], model_ms=sum(a["ms"] for a in answers),
            known_input=sum(i for i, _ in usage), known_output=sum(o for _, o in usage),
            unknown_usage=len(answers) - len(usage)))
    return dict(model=plan["model"], adapter=plan["adapter"], protocol=plan["protocol"],
                replay_protocol=replay_protocol, turn_limit=plan["rounds"], trace_sha256=spec.digest(state),
                records=records)


def historical(tasks, workers):
    """Use exactly the verifier migration allowed by the existing frozen suite."""
    protocol = rt.protocol()
    rt.require(protocol == frozen.REPLAY_PROTOCOL, "changed replay inputs")

    def verify(job):
        _, state = job
        rt.require(state["plan"]["protocol"] == frozen.FROZEN_PROTOCOL, "unknown frozen protocol")
        rt.walk(dict(state, plan=dict(state["plan"], protocol=protocol)))
        return summarize(tasks, state, protocol)

    return dispatch(list(frozen.traces()), workers, verify)


def local(tasks, split, directory, agents, workers, offline):
    # Only explicit CLI arguments select adapters or ports. No endpoint is read from a task.
    jobs = []
    names = set()
    for adapter, model, port in agents:
        plan = rt.manifest(split, adapter, model)
        rt.require(model not in names, "duplicate agent")
        names.add(model)
        port = int(port)
        if offline or adapter == "midpoint":
            rt.require(port == 0, "expected port zero")
        else:
            rt.require(1 <= port <= 65535, "invalid port")
        path = directory / (spec.digest(plan) + ".json")
        jobs.append((plan, port, path))
    if not offline:
        directory.mkdir(parents=True, exist_ok=True)

    def execute(job):
        plan, port, path = job
        if not offline:
            rt.run(path, plan, lambda prompt: rt.infer(plan, port, prompt))
        state = rt.read(path)
        rt.require(rt.encode(state["plan"]) == rt.encode(plan), "wrong checkpoint")
        rt.walk(state)  # Re-prove even a freshly completed or resumed run, without a client.
        return summarize(tasks, state, plan["protocol"])

    return dispatch(jobs, workers, execute)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("frozen", "run", "replay"))
    parser.add_argument("split", choices=rt.workload.SPLITS)
    parser.add_argument("tasks", type=Path)
    parser.add_argument("--workers", type=int, default=2, choices=(1, 2, 3))
    parser.add_argument("--directory", type=Path)
    parser.add_argument("--agent", action="append", nargs=3, metavar=("ADAPTER", "MODEL", "PORT"))
    args = parser.parse_args()
    try:
        tasks = spec.validate(rt.decode(args.tasks.read_bytes()), spec.catalog(args.split))
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=spec.ROOT,
                                          encoding="utf-8", timeout=90).strip()
        rt.require(version.startswith("Lean (version " + spec.TOOLCHAIN.split(":v")[1] + ","),
                   "wrong Lean version")
        if args.action == "frozen":
            rt.require(args.split == "holdout" and not args.directory and not args.agent,
                       "frozen expects the public holdout batch with no local agents")
            runs = historical(tasks, args.workers)
        else:
            rt.require(args.directory and args.agent, "provide --directory and --agent")
            runs = local(tasks, args.split, args.directory, args.agent, args.workers, args.action == "replay")
        print(rt.encode(dict(schema="agent-runs/0.1-draft", profile=args.split,
                             tasks_sha256=spec.digest(tasks), lean_version=version, runs=runs)))
    except (KeyError, ValueError, TypeError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
