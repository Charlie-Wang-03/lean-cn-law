"""Compare downstream runs and check external inputs against local replays."""
from __future__ import annotations

import argparse
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
import re

import bench_evidence_view as evidence
import evaluate_semantic_agents as frozen
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

REPLAY = "lean-proposal-replay/2"


@dataclass(frozen=True)
class ExternalScope:
    """Receiver-owned inputs. Never discover callbacks or the field list from a packet."""
    profile: str
    tasks: dict[str, dict]
    consumer_sha256: str
    replays: dict[str, dict[str, Callable[[], dict]]]


def _external_batch(scope, raw):
    packet = rt.decode(raw)
    rt.require(isinstance(packet, dict) and packet.keys() == {"receipt", "records"}, "batch")
    spec.check_receipt(packet["receipt"], scope.profile, scope.tasks)
    records = packet["records"]
    rt.require(isinstance(records, dict) and records.keys() == scope.tasks.keys(), "task set")
    rt.require(scope.replays.keys() == scope.tasks.keys(), "local bindings")
    rt.require(all(task["task_id"] == job and task["schema"] == spec.SCHEMA
                   for job, task in scope.tasks.items()), "local catalog")
    rt.require(re.fullmatch("[0-9a-f]{64}", scope.consumer_sha256), "consumer identity")
    return records, spec.digest([scope.consumer_sha256, packet])


def _external_records(rows, bindings):
    """Compare whole Boolean records against independent, zero-argument local replays."""
    def complete(obj, keys):
        return (isinstance(obj, dict) and obj.keys() == keys and
                all(isinstance(s, str) and s.strip() for s in obj.values()))

    rt.require(isinstance(rows, list) and bindings and len(rows) == len(bindings), "field set")
    verified = {}
    for row in rows:
        rt.require(isinstance(row, dict) and
                   row.keys() == {"key", "field", "source", "calculation", "value"}, "record")
        field = row["field"]
        rt.require(isinstance(field, str) and field.strip() and field in bindings and
                   field not in verified, "field")
        rt.require(isinstance(row["key"], str) and row["key"].strip() and
                   type(row["value"]) is bool, "material or value")
        rt.require(complete(row["source"], {"law", "article", "edition"}), "source")
        rt.require(complete(row["calculation"], {"producer", "revision", "facts", "as_of"}),
                   "calculation")
        try:
            expected = rt.encode(bindings[field]())
        except Exception as exc:
            # A failed local tool cannot justify omitting a consumer.
            raise ValueError("replay failed") from exc
        rt.require(expected == rt.encode(row), "replay mismatch")
        verified[field] = row
    return verified


def external_plan(before: ExternalScope, after: ExternalScope, first: bytes, second: bytes,
                  *, selected=()):
    """Add external reasons to a local rerun plan. No cache reads, writes or opinion transfers."""
    jobs = sorted(after.tasks)
    prior = set(selected)
    rt.require(jobs and prior.issubset(jobs), "empty catalog or unknown prior selection")
    reasons = {job: {"prior"} for job in prior}

    def selection():
        # Derive the list and its explanations together. Never emit raw facts or dates.
        picked = {job: sorted(reasons[job]) for job in sorted(reasons)}
        return dict(selected=list(picked), selection_reasons=picked,
                    omitted=sorted(set(jobs) - picked.keys()))

    try:
        rt.require(before.profile == after.profile and before.tasks.keys() == after.tasks.keys(),
                   "catalog drift")
        old, left = _external_batch(before, first)
        new, right = _external_batch(after, second)
    except (KeyError, AttributeError, TypeError, ValueError, RecursionError):
        for job in jobs:
            reasons.setdefault(job, set()).add("unbound_batch")
        return dict(mode="full", reason="unbound_batch", fallback=jobs,
                    changed=[], watch=jobs, tasks=[], **selection())

    details, watch, changed, fallback = [], set(), set(), set()
    for job in jobs:
        a, b = before.tasks[job], after.tasks[job]
        row = dict(task_id=job, task_sha256=[spec.digest(a), spec.digest(b)],
                   record_sha256=[spec.digest(old[job]), spec.digest(new[job])],
                   prior=job in prior)
        details.append(row)
        try:
            side = "before"
            previous = _external_records(old[job], before.replays[job])
            side = "after"
            current = _external_records(new[job], after.replays[job])
            side = "pair"
            rt.require(previous.keys() == current.keys(), "field set changed")
        except (TypeError, ValueError, RecursionError) as exc:
            row.update(state="unverified", side=side,
                       reason=str(exc) if type(exc) is ValueError else "record")
            fallback.add(job)
            watch.add(job)
            reasons.setdefault(job, set()).add("unverified")
            continue

        changes = {}
        triggers = set()
        for name in sorted(current):
            x, y = previous[name], current[name]
            delta = [k for k in ("key", "source", "calculation", "value") if x[k] != y[k]]
            if delta:
                changes[name] = delta
            triggers.update({"key", "value"}.intersection(delta))
            # Facts and time may also be direct inputs to this consumer.
            triggers.update(k for k in ("facts", "as_of")
                            if x["calculation"][k] != y["calculation"][k])
        if "value" in triggers:
            changed.add(job)
        if before.consumer_sha256 != after.consumer_sha256:
            triggers.add("consumer")
        if row["task_sha256"][0] != row["task_sha256"][1]:
            triggers.add("task")
        if triggers:
            reasons.setdefault(job, set()).update(triggers)
        consumer_changed = bool(triggers & {"consumer", "task"})
        if consumer_changed or changes:
            watch.add(job)
        row.update(state="replayed", changes=changes, consumer_changed=consumer_changed)
    return dict(mode="shadow", batch_sha256=[left, right], fallback=sorted(fallback),
                changed=sorted(changed), watch=sorted(watch), tasks=details, **selection())


def verified(checkout, base, path, folder):
    report = evidence.verify_run(checkout, base, path, folder)
    manifest = evidence.load(folder / "manifest.json")
    rt.require(manifest.pop("run_id") == report["run_id"] == spec.digest(manifest),
               "manifest changed after verification")
    return report, manifest["context"]


def decisions(row):
    # A stop in an earlier task shifts absolute call numbers for every later task.
    checks = [{k: v for k, v in check.items() if k != "call"} for check in row["checks"]]
    return dict(checks=checks, **{k: row[k] for k in ("status", "reason", "skipped", "gaps")})


def compare(first, second):
    left, context = first
    right, other = second
    rt.require(left["run_id"] != right["run_id"], "same run twice")
    rt.require(rt.encode(context) == rt.encode(other), "different execution contexts")
    pairs = {}
    for item in context["plan"]["receipt"]["records"]:
        key = item["task_id"]
        name = key.split("/", 1)[1]
        a, b = left["records"][name], right["records"][name]
        baseline = a["baseline"]
        rt.require(baseline == b["baseline"], "baseline mismatch")
        changes = {}
        for label, record in (("baseline", baseline), ("mutation", name)):
            before = decisions(left["records"][record])
            after = decisions(right["records"][record])
            if rt.encode(before) != rt.encode(after):
                changes[label] = dict(first=before, second=after)
        pairs[key] = dict(**item, baseline=baseline, changes=changes,
                          record_sha256=[r["references"][name + ".json"] for r in (left, right)],
                          incomplete="incomplete" in (a["status"], b["status"]))
    return dict(verification="record_consistency_only", context_sha256=spec.digest(context),
                runs=[dict(run_id=r["run_id"], downstream=r["downstream"], counts=r["counts"])
                      for r in (left, right)], tasks=list(pairs.values()),
                changed=[k for k, p in pairs.items() if p["changes"]],
                incomplete=[k for k, p in pairs.items() if p["incomplete"]])


def holdout(report):
    """Check the reported jobs against frozen events. Never open a cache or trust a hit."""
    tasks = spec.catalog("holdout")
    rt.require(report["schema"] == REPLAY and re.fullmatch("[0-9a-f]{40}", report["revision"]),
               "unexpected replay format")
    spec.check_receipt(report["receipt"], "holdout", tasks)
    traces = dict(frozen.traces())
    state = traces[report["agent"]]
    trace = spec.digest(state)
    rt.require(report["trace_sha256"] == trace, "trace mismatch")
    origins = {spec.digest(s): s["events"] for s in traces.values()}
    graph = report["graph"]
    environment = spec.digest(report["environment"])
    rows = []
    for job, event in zip(report["records"], state["events"], strict=True):
        key = "boundary/" + event["task"]
        task = tasks[key]
        target = task["target"]
        root = graph["roots"][key]
        node = graph["nodes"][root]
        rt.require(root == target["module"][:-5].replace("/", ".") and
                   node["source"] == target["source_sha256"], "wrong replay target")
        checker = spec.digest([environment, node["digest"]])
        proposal = event["answer"]["proposal"]
        identity = spec.digest([REPLAY, checker, spec.digest(task), proposal])
        action, origin = job["action"], job["origin"]
        rt.require((action == "run" and origin == trace) or
                   (action == "reuse" and any(e["task"] == event["task"] and
                    e["answer"]["proposal"] == proposal for e in origins.get(origin, []))),
                   "unexpected replay origin")
        expected = dict(task_id=key, task_sha256=spec.digest(task), turn=event["turn"],
                        proposal=proposal, key=identity, verdict=event["verdict"],
                        action=action, origin=origin)
        rt.require(rt.encode(job) == rt.encode(expected), "frozen job mismatch")
        rows.append(dict(task_id=key, task_sha256=job["task_sha256"], turn=job["turn"],
                         action=action, key=identity, status=job["verdict"]["status"]))
    return dict(verification="reported", agent=report["agent"], revision=report["revision"],
                trace_sha256=trace, report_sha256=spec.digest(report), records=rows)


def build(args):
    tasks = spec.catalog("mutation")
    spec.validate(evidence.load(args.tasks), tasks)
    spec.check_receipt(evidence.load(args.receipt), "mutation", tasks)
    runs = [verified(args.checkout, args.base, args.tasks, path) for path in args.run]
    for _, context in runs:
        spec.check_receipt(context["plan"]["receipt"], "mutation", tasks)
    comparison = compare(*runs)
    view = evidence.view(tasks, evidence.load(args.probe), evidence.load(args.search),
                         evidence.load(args.join), evidence.load(args.supplement) if args.supplement else [],
                         runs[0][0])
    view["base"] = args.base
    reports = [holdout(evidence.load(path)) for path in args.replay]
    rt.require(len({r["report_sha256"] for r in reports}) == len(reports), "duplicate replay")
    return dict(schema="bench-execution-index/0.1-draft", base=args.base,
                mutation=dict(receipt=spec.receipt("mutation", tasks), comparison=comparison,
                              first_run_view=view), holdout=reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("tasks", "receipt", "probe", "search", "join", "checkout"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--run", type=Path, nargs=2, required=True)
    parser.add_argument("--supplement", type=Path)
    parser.add_argument("--replay", type=Path, action="append", default=[])
    args = parser.parse_args()
    try:
        print(rt.encode(build(args)))
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
