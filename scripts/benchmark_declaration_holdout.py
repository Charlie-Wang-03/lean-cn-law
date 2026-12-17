"""Replay all three pinned proposal traces at two trusted source endpoints."""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
from time import perf_counter_ns as clock

from benchmark_declaration_shadow import metrics, SCHEMA
import declaration_impact as graph
import evaluate_semantic_agents as frozen
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

TRACES = "9f0c92cc91d32715daf1d6e9e49b4bb5de5ddce6825f87ba715c34f9c3bba84b"


def replay(root, jobs, targets, selected):
    # The existing judge compiles the source and checks the axiom allowlist.
    # Only the trusted workload root changes. Never change the frozen fixture.
    original = rt.workload.ROOT
    try:
        rt.workload.ROOT = root
        return {job: rt.verdict(targets[key], answer)
                for job, key, answer in jobs if key in selected}
    finally:
        rt.workload.ROOT = original


def benchmark(before, after):
    start = clock()
    tasks = spec.catalog("holdout")
    traces = dict(frozen.traces())
    rt.require(spec.digest(traces) == TRACES and rt.protocol() == frozen.REPLAY_PROTOCOL,
               "frozen workload drift")
    targets = {"boundary/" + t.fn: t for t in rt.workload.HOLDOUT}
    roots = {key: ["CnLaw.Semantics." + t.namespace + "." + t.fn] for key, t in targets.items()}
    modules = ["CnLaw.Semantics." + t.module for t in targets.values()]
    jobs = [(f"{agent}/{i}", "boundary/" + e["task"], e["answer"])
            for agent, state in traces.items() for i, e in enumerate(state["events"])]
    for root in (before, after):
        rt.require((root / "lean-toolchain").read_text().strip() == spec.TOOLCHAIN, "wrong toolchain")
        for task in tasks.values():
            target = task["target"]
            rt.require(rt.digest((root / target["module"]).read_text(encoding="utf-8")) ==
                       target["source_sha256"], "changed frozen task")
        subprocess.run(["lake", "--rehash", "build", *["+" + m + ":olean" for m in modules]],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
    initial = replay(before, jobs, targets, tasks)
    for agent, state in traces.items():
        for i, event in enumerate(state["events"]):
            rt.require(rt.encode(initial[f"{agent}/{i}"]) == rt.encode(event["verdict"]),
                       "old result disagrees with frozen verdict")
    prepared = clock() - start
    start = clock()
    revisions = []
    try:
        a, b = [graph.snapshot(modules, root) for root in (before, after)]
        revisions = [a["revision"], b["revision"]]
        decision = graph.plan(a, b, roots)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError):
        decision = graph.fallback(tasks, "extraction_failed")
    selected = replay(after, jobs, targets, decision["selected"])
    incremental_ns = clock() - start
    start = clock()
    full = replay(after, jobs, targets, tasks)
    full_ns = clock() - start
    rows = []
    for job, key, _ in jobs:
        if job in selected:
            rt.require(rt.encode(selected[job]) == rt.encode(full[job]), "selected verdict diverged")
        rows.append(dict(job=job, task_id=key, before=spec.digest(initial[job]), after=spec.digest(full[job]),
                         selected=job in selected, changed=rt.encode(initial[job]) != rt.encode(full[job]),
                         fallback=decision["mode"] == "full" or key in decision["missing_roots"]))
    return dict(schema=SCHEMA, profile="holdout", receipt=spec.receipt("holdout", tasks),
                trace_sha256=TRACES, revisions=revisions, metrics=metrics(rows), calls=rows,
                decision=decision, prepared_ns=prepared, full_ns=full_ns, incremental_ns=incremental_ns,
                full_total_ns=prepared + full_ns, incremental_total_ns=prepared + incremental_ns)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("before", type=Path)
    cli.add_argument("after", type=Path)
    args = cli.parse_args()
    result = benchmark(args.before.resolve(), args.after.resolve())
    print(rt.encode(result))
    return int(result["metrics"]["missed"] > 0)


if __name__ == "__main__":
    raise SystemExit(main())
