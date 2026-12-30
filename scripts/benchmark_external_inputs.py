"""Synthetic Boolean handoff. Run a fixed Lean producer, replay locally, then check both consumers."""
from __future__ import annotations

import argparse
from collections import Counter
from functools import partial
from itertools import product
import subprocess

from bench_execution_index import ExternalScope, external_plan
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

PROFILE = "synthetic-external-flag"
FIXTURE_TIME = "fixture-time"
FACTS = list(product(range(11, 17), range(3), range(3), range(3), range(2), range(2), range(2)))

# No packet text is interpolated into Lean. The consumer receives only a
# Boolean and its own two switches (the low bits of the synthetic case ID).
PRODUCER = """
def main : IO Unit := do
  for i in [:1296] do
    let age := 11 + i / 216
    let old := age >= 14
    let extra := age >= 12 && (i / 8) % 27 == 26 && (i / 4) % 2 == 1
    IO.println s!"[{i},{decide old},{decide old || extra}]"
"""
CONSUMER = """
def main (jobs : List String) : IO Unit := do
  for job in jobs do
    let n := job.toNat!
    let i := n / 2
    let flag := n % 2 == 1
    let a := (i / 2) % 2 == 1
    let b := i % 2 == 1
    IO.println s!"[{i},{flag && a},{flag && (!a || b)}]"
"""


def execute(program, args, ids):
    data = subprocess.check_output(["lean", "--stdin", "--run", "-", *args],
                                   input=program.encode(), cwd=spec.ROOT, timeout=90)
    results = {}
    for expected, line in zip(ids, data.splitlines(), strict=True):
        i, x, y = rt.decode(line)
        rt.require(type(i) is int and i == expected and type(x) is type(y) is bool,
                   "unexpected Lean output")
        results[i] = (x, y)
    return results


def task_id(i):
    return f"fixture/{i:04d}"


def record(i, version, value, as_of=FIXTURE_TIME):
    return dict(key=spec.digest(["material", FACTS[i]])[:24], field="threshold", value=value,
                source=dict(law="fixture", article="gate", edition=f"edition-{version}"),
                calculation=dict(producer="threshold", revision=f"r{version}",
                                 facts=spec.digest(FACTS[i]), as_of=as_of))


def replay(i, version, as_of=FIXTURE_TIME):
    age, x, y, z, active, _, _ = FACTS[i]
    lowered = version == 2 and active and x == y == z == 2
    return record(i, version, age >= (12 if lowered else 14), as_of)


def endpoint(flags, version, identity, as_of=FIXTURE_TIME):
    tasks = spec.index([spec.spec(task_id(i), "compare_flags", "synthetic",
                                  dict(facts_sha256=spec.digest(facts)))
                        for i, facts in enumerate(FACTS)])
    bindings = {task_id(i): {"threshold": partial(replay, i, version, as_of)}
                for i in range(len(FACTS))}
    rows = {task_id(i): [record(i, version, pair[version - 1], as_of)] for i, pair in flags.items()}
    scope = ExternalScope(PROFILE, tasks, identity, bindings)
    return scope, rt.encode(dict(receipt=spec.receipt(PROFILE, tasks), records=rows)).encode()


def benchmark(*, as_of=(FIXTURE_TIME, FIXTURE_TIME)):
    old_time, new_time = as_of
    lean = subprocess.check_output(["lean", "--version"], cwd=spec.ROOT, text=True).strip()
    rt.require(lean.startswith("Lean (version " + spec.TOOLCHAIN.split(":v")[1] + ","), "toolchain")
    identity = spec.digest([lean, CONSUMER])
    ids = list(range(len(FACTS)))
    flags = execute(PRODUCER, [], ids)
    before, first = endpoint(flags, 1, identity, old_time)
    after, second = endpoint(flags, 2, identity, new_time)
    plan = external_plan(before, after, first, second)
    rt.require(plan["mode"] == "shadow" and not plan["fallback"], "unverified fixture")

    # Two failure controls: a sender kept old bits under the new edition,
    # or omitted the sources entirely. Neither permits trusting a cached flag.
    stale = rt.decode(second)
    for i, (old, _) in flags.items():
        stale["records"][task_id(i)][0]["value"] = old
    rejected = external_plan(before, after, first, rt.encode(stale).encode())
    missing = rt.decode(second)
    for rows in missing["records"].values():
        rows[0]["source"] = None
    unknown = external_plan(before, after, first, rt.encode(missing).encode())
    rt.require(rejected["fallback"] == plan["changed"] and unknown["fallback"] == sorted(after.tasks),
               "invalid negative control")

    def consume(group, side):
        return execute(CONSUMER, [str(2 * i + int(flags[i][side])) for i in group], group)

    # Freeze selection before observing either downstream verdict.
    selected = set(plan["selected"])
    picked = consume([i for i in ids if task_id(i) in selected], 1)
    baseline, full = consume(ids, 0), consume(ids, 1)
    rt.require(all(full[i] == pair for i, pair in picked.items()), "selected output diverged")
    changed = [task_id(i) for i in ids if baseline[i] != full[i]]
    missed = sorted(set(changed) - selected)
    counts = Counter("+".join(codes) for codes in plan["selection_reasons"].values())
    return dict(profile=PROFILE, lean=lean, cases=len(ids), external_checks=2 * len(ids),
                source_watch=len(plan["watch"]), value_changes=len(plan["changed"]),
                stale_fallback=len(rejected["fallback"]), missing_fallback=len(unknown["fallback"]),
                selected=len(selected), selection_counts=dict(counts), consumer_changes=changed, missed=missed,
                extra=sorted(selected - set(changed)), plan_sha256=spec.digest(plan),
                full_sha256=spec.digest([list(baseline.values()), list(full.values())])), plan


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--details", action="store_true", help="Include per-task execution evidence")
    cli.add_argument("--as-of", nargs=2, metavar=("OLD", "NEW"), default=(FIXTURE_TIME, FIXTURE_TIME),
                     help="Use two local time labels without changing the threshold or consumers")
    args = cli.parse_args()
    result, plan = benchmark(as_of=args.as_of)
    if args.details:
        result["plan"] = plan
    print(rt.encode(result))
    return int(bool(result["missed"]))


if __name__ == "__main__":
    raise SystemExit(main())
