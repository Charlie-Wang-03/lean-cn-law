"""Print a read-only expert brief from the same questions as the review portal."""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
import sys

import build_review
import review_prioritizer
from build_defect_ledger import build_ledger
from practice_portal import matched_verdicts, read_verdicts

QUEUES = {"review": "核对争点", "model": "排查建模", "reference": "核对引用与版本"}
REFERENCES = {"stale_agency_name", "stale_or_broken_ref"}


def candidate(item, practice):
    """Keep independent signals visible even when the primary routing differs."""
    reference = item["topic_class"] in REFERENCES
    signal = practice["slug"] if practice else None
    queue = "model" if signal == "false-positive" else "reference" if reference else "review"
    return dict(
        id=item["id"], department=item["department"], queue=queue,
        title=item["title_zh"], citation=item["citation_zh"], topic=item["topic_class"],
        reference_check=reference, priority=item["priority"], proof=item["has_lean_proof"],
        proof_files=item["lean_files"], theorems=item["lean_theorems"],
        question_url="https://lean-cn-law.com/review.html#" + item["primary_id"],
        practice={key: practice[key] for key in ("status", "as_of", "record", "limits")}
        if practice else None,
        practice_alert=signal in {"risk", "exploited"},
    )


def rank(row):
    return (list(QUEUES).index(row["queue"]), not row["practice_alert"],
            row["priority"] != "high", not row["proof"], row["id"])


def brief(ledger, data, verdicts, department=None, queue=None, limit=100, prioritizer=None):
    if limit < 0:
        raise ValueError("limit must be nonnegative")
    if department and not any(i["department"] == department for i in ledger["items"]):
        raise ValueError(f"Unknown department: {department}")
    questions = {q["id"]: q for group in data["groups"] for q in group}
    matches = matched_verdicts(ledger, verdicts)
    annotations = prioritizer.annotate(ledger["items"], matches) if prioritizer else None
    rows = []
    for item in ledger["items"]:
        key = item["primary_id"]
        if department and item["department"] != department:
            continue
        if build_review.available(questions[key]):
            row = candidate(item, matches.get(key))
            if annotations is not None:
                prioritizer.attach_row(row, annotations[item["id"]])
            rows.append(row)
    counts = Counter(row["queue"] for row in rows)
    if prioritizer is None:
        selected = sorted((r for r in rows if not queue or r["queue"] == queue), key=rank)
        return dict(edition=data["edition"], department=department, queue=queue,
                    available=len(rows), counts={k: counts[k] for k in QUEUES},
                    matched=len(selected), items=selected[:limit or None])
    selected = sorted((r for r in rows if not queue or r["queue"] == queue), key=prioritizer.row_sort_key)
    rerank_meta = prioritizer.rerank(
        selected, {item["id"]: item for item in ledger["items"]})
    selected = sorted(selected, key=prioritizer.row_sort_key)
    prioritization = {"enabled": True, "noise_folded": sum(1 for r in selected if r.get("noise")), **rerank_meta}
    return dict(edition=data["edition"], department=department, queue=queue,
                available=len(rows), counts={k: counts[k] for k in QUEUES},
                matched=len(selected), prioritization=prioritization,
                items=selected[:limit or None])


def render(report):
    counts = "、".join(f"{name} {report['counts'][key]}" for key, name in QUEUES.items())
    yield f"复核简报 · {report['department'] or '全部部门'} · 法源镜像 {report['edition']}"
    yield f"可选 {report['available']} 条（{counts}），筛选后 {report['matched']} 条，列出 {len(report['items'])} 条。"
    yield "实务初筛仅供分流，须独立复核。引用待查不表示规范已废止。Lean 记录不等于法学确认。"
    if report.get("prioritization"):
        p = report["prioritization"]
        llm = p.get("llm") or {}
        if p.get("mode") == "llm_rerank":
            summary = (f"确定性初排 + LLM 精排（新评估 {llm.get('evaluated_fresh', 0)}、"
                       f"缓存 {llm.get('cache_hits', 0)}、回退 {llm.get('fallback_items', 0)}）")
        else:
            summary = "确定性初排"
        line = f"优先级排序　{summary} · 降噪折叠 {p.get('noise_folded', 0)} 条（仅沉底不删除）"
        if p.get("degraded"):
            detail = llm.get("detail") or llm.get("status") or "部分批次失败"
            line += f" · 已降级回退确定性排序：{detail}"
        yield line
    for row in report["items"]:
        yield ""
        yield f"[{QUEUES[row['queue']]}] {row['department']} · {row['citation']} · {row['id']}"
        yield f"待核主张　{row['title']}"
        proof = "有 Lean 记录" if row["proof"] else "无 Lean 记录"
        yield f"{row['topic']} · {row['priority']} · {proof} · {row['question_url']}"
        if report.get("prioritization"):
            tier_label = review_prioritizer.SOURCE_TIER_LABELS.get(row.get("source_tier"))
            level = f" · {tier_label}" if tier_label else ""
            final = row.get("final_score")
            final_txt = f"综合分 {final:.1f} · " if isinstance(final, (int, float)) else ""
            yield f"{final_txt}排序分 {row['score']}{level} · {row['rank_reason']}"
            if row.get("noise"):
                yield f"降噪标注　{row['noise_reason']}（仅折叠沉底，不删除线索）"
            line = review_prioritizer.llm_score_line(row.get("llm_rerank"))
            if line:
                yield line
        if row["reference_check"]:
            yield "核对引用版本、适用时点和替代依据。"
        if p := row["practice"]:
            yield f"实务初筛（{p['as_of']}）{p['status']} · {p['record']}"
            yield f"范围限制　{p['limits']}"
        else:
            yield "未匹配实务初筛记录。"


def build_parser():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--department", help="Exact Chinese department name")
    parser.add_argument("--queue", choices=QUEUES)
    parser.add_argument("--limit", type=int, default=100, help="0 for all matching questions")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--prioritize", action="store_true",
                        help="Stage 1: deterministic noise annotation + ranking (tracking #3060)")
    stage2 = parser.add_argument_group("stage 2: optional full-coverage LLM rerank")
    stage2.add_argument("--llm-rerank", action="store_true",
                        help="Stage 2 over ALL filtered leads; implies --prioritize; any failure falls back to stage 1")
    stage2.add_argument("--llm-model", default=os.environ.get("OPENAI_MODEL", ""))
    stage2.add_argument("--llm-batch-size", type=review_prioritizer.positive_int,
                        default=review_prioritizer.DEFAULT_LLM_BATCH_SIZE)
    stage2.add_argument("--llm-max-items", type=review_prioritizer.nonnegative_int, default=0,
                        help="Cap for debugging; 0 = evaluate ALL leads")
    stage2.add_argument("--llm-cache", help="Incremental cache file keyed by (item, content, model, prompt version)")
    stage2.add_argument("--llm-timeout", type=review_prioritizer.positive_float,
                        default=review_prioritizer.DEFAULT_LLM_TIMEOUT)
    stage2.add_argument("--llm-base-url",
                        default=os.environ.get("OPENAI_BASE_URL", review_prioritizer.DEFAULT_LLM_BASE_URL))
    stage2.add_argument("--llm-api-key", default="", help="Default: OPENAI_API_KEY environment variable")
    return parser


def main():
    if not sys.stdout.isatty() and hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = build_parser()
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("--limit must be nonnegative")
    prioritizer = None
    if args.prioritize or args.llm_rerank:
        llm = None
        if args.llm_rerank:
            llm = review_prioritizer.LlmReranker(
                model=args.llm_model, api_key=args.llm_api_key, base_url=args.llm_base_url,
                batch_size=args.llm_batch_size, max_items=args.llm_max_items,
                cache_path=args.llm_cache, timeout=args.llm_timeout,
            )
        prioritizer = review_prioritizer.ReviewPrioritizer(
            registry=review_prioritizer.load_noise_registry(build_review.ROOT), llm=llm)
    ledger = build_ledger(include_source_proofs=True)
    data = build_review.collect(ledger=ledger)
    try:
        report = brief(ledger, data, read_verdicts(build_review.ROOT),
                       args.department, args.queue, args.limit, prioritizer=prioritizer)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(report, ensure_ascii=False) if args.json else "\n".join(render(report)))


if __name__ == "__main__":
    main()
