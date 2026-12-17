"""Paired, offline shadow measurements. Always execute an independent full arm."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter_ns as clock

import declaration_impact as graph
import downstream_evidence as downstream
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

SCHEMA = "declaration-shadow/1"


def metrics(rows):
    """One decision per task/consumer (or per frozen event), not per graph edge."""
    selected = sum(r["selected"] for r in rows)
    changed = sum(r["changed"] for r in rows)
    misses = sum(r["changed"] and not r["selected"] for r in rows)
    extra = sum(r["selected"] and not r["changed"] for r in rows)
    back = sum(r["fallback"] for r in rows)

    def rate(n, d):
        return n / d if d else None

    return dict(total=len(rows), changed=changed, selected=selected, omitted=len(rows) - selected,
                missed=misses, miss_rate=rate(misses, changed), extra=extra,
                false_positive_rate=rate(extra, len(rows) - changed),
                fallback=back, fallback_rate=rate(back, len(rows)))


def check(compiler, key, source, text, consumer=None, edit=None):
    obs = compiler.compile(key, source, text, consumer)
    reason, owners, line = downstream.classify(edit, text, consumer, obs["code"], obs["log"])
    rt.require(not consumer or obs["loaded"], "unconfirmed target load")
    rt.require(reason == "passed" or (edit and consumer and reason == "downstream_proof_rejected"),
               f"inconclusive compile: {key} {consumer} {reason}")
    return dict(reason=reason, owners=owners, line=line)


def capture(compiler, library, modules):
    return graph.extract(modules, cwd=compiler.src, command=[compiler.lean],
                         env=dict(compiler.env, LEAN_PATH=str(library)))


def projected_plan(compiler, context, baseline, key, source, group):
    """Overlay the recompiled target on *old* consumer edges, before testing consumers."""
    jobs = group["planned"]
    if group["gaps"] or baseline is None:
        return graph.fallback(jobs, "coverage_gap")
    module = downstream.module(source)
    work, _, digest = compiler.targets[key]
    try:
        fresh = capture(compiler, work / "lib", [module])
        old = baseline["nodes"]
        updated = {n: r for n, r in old.items() if r["module"] != module}
        updated.update(fresh)
        after = graph.seal(updated, baseline["modules"], context, digest)
        roots = {p: [n for n, r in old.items() if r["module"] == downstream.module(p)] for p in jobs}
        return graph.plan(baseline, after, roots)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError):
        return graph.fallback(jobs, "extraction_failed")


def mutation(compiler, workers, full_first=False):
    start = clock()
    tasks = spec.catalog("mutation")
    plan, edits = downstream.prepare(list(tasks.values()))
    groups = plan["modules"]
    targets = set(plan["targets"])
    for group in groups.values():
        targets.update(downstream.module(p) for p in group["planned"] if p.startswith("CnLaw/"))
    build = compiler.prepare(sorted(targets))
    for path, digest in plan["sources"].items():
        rt.require(downstream.sha((compiler.src / path).read_bytes()) == digest, "checkout drift")
    for path, group in groups.items():
        for consumer in group["planned"]:
            rt.require((compiler.src / consumer).read_bytes() == (spec.ROOT / consumer).read_bytes(),
                       "consumer drift")
    context = graph.environment(compiler.src, build["lean"])
    sources = {p: (compiler.src / p).read_bytes().decode() for p in groups}
    for i, (path, group) in enumerate(groups.items()):
        key = f"baseline-{i}"
        check(compiler, key, path, sources[path])
        for consumer in group["planned"]:
            check(compiler, key, path, sources[path], consumer)
    prepared = clock() - start
    ids = sorted(edits)
    baselines = {}

    def run(item, shadow):
        edit = edits[item]
        source = edit.module_rel
        text = downstream.engine.apply_mutant(sources[source], edit)
        key = ("shadow-" if shadow else "full-") + edit.mutant_id
        check(compiler, key, source, text, edit=edit)
        group = groups[source]
        selection = (projected_plan(compiler, context, baselines[source], key, source, group)
                     if shadow else None)
        jobs = selection["selected"] if shadow else group["planned"]
        # No protocol stop here. We need ground truth even for the suffix after a rejection.
        checks = {p: check(compiler, key, source, text, p, edit) for p in group["planned"] if p in jobs}
        return item, (selection, checks)

    def capture_baselines():
        for path, group in groups.items():
            modules = {downstream.module(p) for p in [path, *group["planned"]] if p.startswith("CnLaw/")}
            try:
                nodes = capture(compiler, compiler.lib, modules)
                baselines[path] = graph.seal(nodes, modules, context, spec.digest(build))
            except (ValueError, KeyError, OSError, subprocess.SubprocessError):
                baselines[path] = None
    with ThreadPoolExecutor(max_workers=workers) as pool:
        def arm(incremental):
            start = clock()
            if incremental:
                capture_baselines()
            records = dict(pool.map(lambda item: run(item, incremental), ids))
            return records, clock() - start

        if full_first:
            full, full_ns = arm(False)
            shadow, incremental_ns = arm(True)
        else:
            shadow, incremental_ns = arm(True)
            full, full_ns = arm(False)

    rows, decisions = [], {}
    for item in ids:
        selection, observed = shadow[item]
        decisions[item] = selection
        for path, result in full[item][1].items():
            picked = path in observed
            rt.require(not picked or result == observed[path], "selected result diverged")
            rows.append(dict(task_id=item, consumer=path, full=result, selected=picked,
                             changed=result["reason"] != "passed",
                             fallback=selection["mode"] == "full" or path in selection["missing_roots"]))
    return dict(schema=SCHEMA, profile="mutation", workers=workers, receipt=plan["receipt"],
                build_sha256=spec.digest(build), full_first=full_first,
                source_plan_sha256=spec.digest(plan), context=context, metrics=metrics(rows),
                prepared_ns=prepared, full_ns=full_ns, incremental_ns=incremental_ns,
                full_total_ns=prepared + full_ns, incremental_total_ns=prepared + incremental_ns,
                calls=rows, decisions=decisions)


def main():
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    cli.add_argument("--full-first", action="store_true", help="reverse the paired run order")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        with closing(downstream.Compiler(Path(folder), 120)) as compiler:
            result = mutation(compiler, args.workers, args.full_first)
    print(rt.encode(result))
    return int(result["metrics"]["missed"] > 0)


if __name__ == "__main__":
    raise SystemExit(main())
