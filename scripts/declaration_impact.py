"""Offline declaration fingerprints and two-sided impact paths. No cache authority."""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from pathlib import Path
import re
import subprocess

import leanlawbench_tasks as spec
import semantic_agent_runtime as rt

EXTRACTOR = spec.ROOT / "CnLawNormVerify/DeclarationSnapshot.lean"
SCHEMA = "lean-declaration-graph/1"
LABELS = ("type", "definition", "proof")
BODIES = ("definition", "theorem", "opaque")
KINDS = BODIES + ("constructor", "inductive", "recursor")


def environment(root, lean):
    pins = {p: rt.digest((root / p).read_text(encoding="utf-8"))
            for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
    return dict(lean=lean, inputs=pins, extractor=rt.digest(EXTRACTOR.read_text(encoding="utf-8")),
                reader=rt.digest(Path(__file__).read_text(encoding="utf-8")))


def read_nodes(lines):
    nodes = {}
    for line in lines:
        row = rt.decode(line)
        name = row["name"]
        rt.require(name not in nodes and name, "duplicate or empty declaration")
        kind, body = row["kind"], row["body"]
        rt.require(kind in KINDS, "unsupported project declaration")
        if kind in BODIES:
            rt.require(body, "missing declaration body")
        edges = sorted({(label, target) for label, target in row["edges"]})
        rt.require(all(label in LABELS and target for label, target in edges), "invalid edge")
        nodes[name] = dict(module=row["module"], kind=kind, private=row["private"],
                           type=spec.digest(row["type"]), body=spec.digest(body) if body else None,
                           edges=[list(e) for e in edges])
    return nodes


def check_modules(modules):
    rt.require(modules, "empty module scope")
    for mod in modules:
        rt.require(mod.startswith("CnLaw.") and all(s.isidentifier() for s in mod.split(".")),
                   "invalid module")


def extract(modules, *, cwd, command, env=None):
    """The caller supplies a freshly built, isolated search path."""
    check_modules(modules)
    # Use only the fixed local source here. Modules travel as argv, never as Lean code.
    driver = EXTRACTOR.read_bytes() + b"\ndef main := CnLawAudit.declarationSnapshot\n"
    raw = subprocess.check_output([*command, "--stdin", "--run", "-", *sorted(modules)],
                                  input=driver, cwd=cwd, env=env, timeout=240)
    return read_nodes(raw.splitlines())


def seal(nodes, modules, context, revision):
    data = dict(schema=SCHEMA, context=context, modules=sorted(modules), revision=revision,
                nodes=nodes)
    return dict(data, sha256=spec.digest(data))


def problems(snapshot):
    if snapshot.get("schema") != SCHEMA:
        return "schema"
    payload = {k: v for k, v in snapshot.items() if k != "sha256"}
    if spec.digest(payload) != snapshot.get("sha256"):
        return "checksum"
    if set(payload) != {"schema", "context", "revision", "modules", "nodes"} or not payload["revision"]:
        return "invalid_snapshot"
    nodes = snapshot["nodes"]
    check_modules(snapshot["modules"])
    if set(snapshot["modules"]) - {v["module"] for v in nodes.values()}:
        return "missing_module"
    for name, row in nodes.items():
        if (not name or row["kind"] not in KINDS or type(row["private"]) is not bool or
                not row["module"].startswith("CnLaw.") or not isinstance(row["edges"], list)):
            return "invalid_declaration"
        body_label = "proof" if row["kind"] == "theorem" else "definition"
        if any(label not in ("type", body_label) or dep not in nodes for label, dep in row["edges"]):
            return "incomplete_graph"
        if (not re.fullmatch("[a-f0-9]{64}", row["type"]) or
                (row["kind"] in BODIES and not re.fullmatch("[a-f0-9]{64}", row["body"] or ""))):
            return "missing_expression"
    return None


def snapshot(modules, root=spec.ROOT):
    """Build only named project modules and their dependencies in a trusted checkout."""
    modules = sorted(set(modules))
    check_modules(modules)
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=root,
                                      text=True).strip()
    rt.require(version.startswith("Lean (version " + spec.TOOLCHAIN.split(":v")[1] + ","),
               "toolchain drift")
    subprocess.run(["lake", "--rehash", "build", *["+" + m + ":olean" for m in modules]],
                   stdout=subprocess.DEVNULL, cwd=root, check=True)
    nodes = extract(modules, cwd=root, command=["lake", "env", "lean"])
    sources = {m: rt.digest((root / (m.replace(".", "/") + ".lean")).read_text(encoding="utf-8"))
               for m in {v["module"] for v in nodes.values()}}
    return seal(nodes, modules, environment(root, version), spec.digest(sources))


def differences(left, right):
    added = sorted(right.keys() - left.keys())
    removed = sorted(left.keys() - right.keys())
    changed = {}
    for name in sorted(left.keys() & right.keys()):
        a, b = left[name], right[name]
        fields = [f for f in ("module", "kind", "private", "type", "edges") if a[f] != b[f]]
        if a["body"] != b["body"]:
            fields.append("proof" if b["kind"] == "theorem" else "definition")
        if fields:
            changed[name] = fields
    # Identical non-recursive leaves suggest a rename. Never erase either endpoint.
    by_shape = defaultdict(list)
    for name in added:
        by_shape[spec.digest(right[name])].append(name)
    candidates = {name: matches for name in removed
                  if (matches := by_shape.get(spec.digest(left[name])))}
    return dict(added=added, removed=removed, changed=changed, rename_candidates=candidates)


def reverse_paths(nodes, seeds):
    """One deterministic shortest witness from every reachable caller to any seed."""
    reverse = defaultdict(list)
    for name, row in nodes.items():
        for label, target in row["edges"]:
            reverse[target].append((name, label))
    todo = deque(sorted(set(seeds) & nodes.keys()))
    paths = {s: [] for s in todo}
    while todo:
        target = todo.popleft()
        for name, label in sorted(reverse[target]):
            if name not in paths:
                paths[name] = [[name, label, target], *paths[target]]
                todo.append(name)
    return paths


def fallback(tasks, reason):
    return dict(mode="full", reason=reason, selected=sorted(tasks), omitted=[], paths={})


def plan(before, after, tasks):
    """tasks maps stable job ids to declaration roots. Missing evidence selects everything."""
    try:
        for graph in (before, after):
            reason = problems(graph)
            if reason:
                return fallback(tasks, reason)
        if not before["context"] or before["context"] != after["context"]:
            return fallback(tasks, "environment_changed")
        if before["modules"] != after["modules"]:
            return fallback(tasks, "scope_changed")
        left, right = before["nodes"], after["nodes"]
        delta = differences(left, right)
        seeds = set(delta["added"] + delta["removed"]) | delta["changed"].keys()
        paths = {}
        for side, nodes in (("before", left), ("after", right)):
            found = reverse_paths(nodes, seeds)
            paths[side] = {key: {n: found[n] for n in sorted(set(roots) & found.keys())}
                           for key, roots in sorted(tasks.items()) if set(roots) & found.keys()}
        missing = [key for key, roots in tasks.items() if not roots or
                   any(n not in left or n not in right for n in roots)]
        selected = set(paths["before"]) | set(paths["after"]) | set(missing)
        return dict(mode="shadow", delta=delta, paths=paths, missing_roots=sorted(missing),
                    selected=sorted(selected), omitted=sorted(tasks.keys() - selected))
    except (AttributeError, KeyError, TypeError, ValueError, RecursionError):
        return fallback(tasks, "invalid_snapshot")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    commands.add_parser("snapshot").add_argument("modules", nargs="+")
    compare = commands.add_parser("diff")
    for name in ("before", "after", "tasks"):
        compare.add_argument(name, type=Path)
    args = cli.parse_args()
    if args.action == "snapshot":
        result = snapshot(args.modules)
        rt.require(not problems(result), "incomplete snapshot")
    else:
        tasks = rt.decode(args.tasks.read_bytes())
        rt.require(isinstance(tasks, dict) and tasks and
                   all(isinstance(v, list) and all(isinstance(n, str) and n for n in v)
                       for v in tasks.values()), "expected task -> declaration names")
        try:
            result = plan(rt.decode(args.before.read_bytes()), rt.decode(args.after.read_bytes()), tasks)
        except (OSError, ValueError, RecursionError):
            result = fallback(tasks, "unreadable_snapshot")
    print(rt.encode(result))


if __name__ == "__main__":
    main()
