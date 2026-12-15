"""LeanLawBench draft. Build trusted task inputs or join two untrusted reports by input only."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

import semantic_agent_runtime as rt
import semantic_survivor_feedback as replay

ROOT = rt.workload.ROOT
SCHEMA = "taskspec/0.1-draft"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
BENCHMARK = "2695145c480b13faddd8ec32068afae3fdf9f61820520321f10100d9629cb1fc"
# A profile change needs an explicit version review even when both endpoints upgrade.
PINS = {
    "paragraph": "2f375afc26d5bd73b780efa56a46f2449f37496b70d37b58aa1766401e71b8d5",
    "mutation": "827ef7f445805c77893b95807975d1d52b6a4496d69298fdbdbeb5af1d336c8a",
    "dev": "b58f77ffe16d28b0a9089c40d509e2f7814f090d9d78acd35c81e70f806c888e",
    "holdout": "64f06d1e4f84c9a241683b2798767e4c464e6482f49bda9126c7525e052b5f6e",
}


def check(ok, code, task=""):
    if not ok:
        raise ValueError(f"{code} {task}".strip())


def digest(value):
    return rt.digest(rt.encode(value))


def spec(key, request, scope, target, **fields):
    return dict(schema=SCHEMA, task_id=key, task_version=1, split="public_regression",
                toolchain=TOOLCHAIN, request=request, scope=scope, target=target,
                law_binding=dict(status="unreviewed", refs=[]), **fields)


def paragraphs():
    """Read only source-side records. Rebind every core quote to its checked corpus."""
    import element_reference as source
    from evaluate_elements import load_reference, location

    laws = {s["law_id"]: s for s in rt.decode(source.INDEX.read_bytes())["statutes"]}
    deep = {(law, str(number).replace("_", "-"), para): value
            for (law, number, para), value in source.deep_paragraphs(list(laws.values())).items()}
    for row in load_reference(source.SOURCE.read_bytes(), laws):
        if row["split"] != "core":
            continue
        law, article, para = location(row)
        key = f"paragraph/{law}/{article}/{para}"
        match = deep.get((law, article, para))
        check(match is not None, "missing_source", key)
        p, corpus, path = match
        check(not p.items and p.text == row["text"] and
              (corpus, path, p.line_no) == (row["corpus_id"], row["corpus_path"], row["corpus_line"]),
              "source_drift", key)
        ref = {k: row[k] for k in ("law_id", "title", "effective_date", "article", "para", "text")}
        ref["department"] = laws[law]["department"]
        task = spec(key, "extract_elements", "paragraph", dict(fields=list(source.FIELDS)))
        task["law_binding"]["refs"].append(ref)
        yield task


def mutations():
    raw = replay.engine.OUT_JSON.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == BENCHMARK, "benchmark_drift")
    for case in replay.benchmark_cases(rt.decode(raw)):
        edit = case.edit
        target = dict(module=edit.module_rel, declaration=edit.decl_name, line=edit.line,
                      before=edit.original, after=edit.replacement, fingerprint=edit.fingerprint,
                      source_sha256=rt.digest(case.source),
                      mutant_sha256=rt.digest(replay.engine.apply_mutant(case.source, edit)))
        yield spec("semantic_mutation/" + case.name, "compare_behavior", "module_local",
                   target, benchmark_sha256=BENCHMARK)


def boundaries(split):
    for task in rt.workload.SPLITS[split]:
        target = dict(module=task.path.relative_to(ROOT).as_posix(), declaration=task.fn,
                      source_sha256=rt.digest(task.path.read_text(encoding="utf-8")))
        yield spec("boundary/" + task.fn, "prove_threshold", "all_nat", target)


def index(rows):
    result = {}
    check(isinstance(rows, list), "invalid_batch")
    for row in rows:
        check(isinstance(row, dict) and type(row.get("task_id")) is str, "invalid_task")
        key = row["task_id"]
        check(key not in result, "duplicate_task", key)
        result[key] = row
    return dict(sorted(result.items()))


def catalog(profile):
    check((ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == TOOLCHAIN, "toolchain_drift")
    if profile == "paragraph":
        rows = paragraphs()
    elif profile == "mutation":
        rows = mutations()
    else:
        rows = boundaries(profile)
    tasks = index(list(rows))
    check(digest(tasks) == PINS[profile], "catalog_drift", profile)
    return tasks


def validate(rows, expected):
    actual = index(rows)
    for key in actual:
        check(key in expected, "unknown_task", key)
    for key, task in expected.items():
        check(key in actual, "missing_task", key)
        row = actual[key]
        check(row.keys() == task.keys(), "schema_drift", key)
        for field, value in task.items():
            check(rt.encode(row[field]) == rt.encode(value), field + "_drift", key)
    return actual


def bind(report, tasks, executor):
    """Compare canonical inputs. Do not upgrade imported outcomes to verified evidence."""
    check(isinstance(report, dict) and type(report.get("schema_version")) is int
          and report["schema_version"] == 1, "schema_drift")
    check(report.get("benchmark_sha256") == BENCHMARK, "benchmark_drift")
    check(report.get("lean_version") == rt.decode(replay.engine.OUT_JSON.read_bytes())["lean_version"],
          "toolchain_drift")
    check(report.get("scope") == "module_local", "scope_drift")
    if executor == "search":
        check(report.get("cohort") == "historical", "cohort_drift")
    status = "verdict" if executor == "probe" else "status"
    rows = {}
    check(type(report.get("cases")) is list, "invalid_batch")
    for row in report["cases"]:
        check(isinstance(row, dict) and type(row.get("id")) is str, "invalid_row")
        key = "semantic_mutation/" + row["id"]
        if executor == "probe" and row["id"] == "property-control" and row.get("scope") == "synthetic":
            check(key not in rows, "duplicate_task", key)
            rows[key] = None
            continue
        check(key in tasks, "unknown_task", key)
        check(key not in rows, "duplicate_task", key)
        for field, value in tasks[key]["target"].items():
            check(rt.encode(row.get(field)) == rt.encode(value), field + "_drift", key)
        check(type(row.get(status)) is str and row[status], "missing_outcome", key)
        rows[key] = dict(reported=row[status], evidence_sha256=digest(row))
    control = "semantic_mutation/property-control"
    excluded = control in rows
    rows.pop(control, None)
    check(rows.keys() == tasks.keys(), "missing_task")
    return rows, excluded


def join(tasks, probe, search):
    a, excluded = bind(probe, tasks, "probe")
    b, _ = bind(search, tasks, "search")
    return dict(schema="input-alignment/0.1-draft", verification="inputs_only",
                property_control_excluded=excluded,
                pairs=[dict(task_id=k, task_sha256=digest(t), probe=a[k], search=b[k])
                       for k, t in tasks.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for name in ("export", "check"):
        command = commands.add_parser(name)
        command.add_argument("profile", choices=PINS)
        if name == "check":
            command.add_argument("tasks", type=Path)
    command = commands.add_parser("join")
    command.add_argument("probe", type=Path)
    command.add_argument("search", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "join":
            result = join(catalog("mutation"), rt.decode(args.probe.read_bytes()),
                          rt.decode(args.search.read_bytes()))
        else:
            expected = catalog(args.profile)
            if args.action == "export":
                result = list(expected.values())
            else:
                validate(rt.decode(args.tasks.read_bytes()), expected)
                result = dict(count=len(expected), tasks_sha256=digest(expected))
        print(rt.encode(result))
    except (ValueError, KeyError, TypeError, OSError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
