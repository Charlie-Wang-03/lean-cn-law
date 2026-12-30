"""Two-stage pluggable prioritizer for pending-review leads (tracking #3060).

Stage 1 (default, zero third-party dependency, 100% deterministic, offline):
  - Deterministic noise annotation: cross-reference the repeal registries already
    committed in this repository (repealed statutes, repealed/replaced judicial
    interpretations, repealed-offence screening signals, human-adjudicated buckets)
    and annotate hits with a `noise_reason`. Nothing is deleted; noise entries are
    folded to the bottom so human reviewers can still inspect them.
  - Deterministic ranking: order candidates only by objective ledger fields
    (topic class, counterexample completeness, article location, Lean proof,
    multi-channel cross hits, practice screening alert, fixed IDs). Same input,
    same output, every run.

Stage 2 (optional `--llm-rerank`): full-coverage batched LLM scoring of ALL
  filtered leads through any OpenAI-compatible HTTP endpoint (stdlib `urllib`,
  no new third-party SDK). Each lead gets three independent sub-scores
  (verifiability 0-35, impact 0-40, specificity 0-25; no fixed quota), summed
  by the program into `llm_score` (0-100), plus a verbatim `evidence_quote`
  that must occur in that lead's own material (otherwise the entry is flagged
  `suspect_mismatch`, never cached, and falls back to stage 1). A single
  continuous composite `final_score` (0.6*llm_score + 0.4*stage1_norm) drives
  the ranking. Incremental local cache keyed by
  `(item_id, content_hash, model, prompt_version)`, and automatic fail-safe
  fallback to the Stage 1 deterministic order on missing credentials, network
  timeouts, invalid JSON, or partial batch failures. LLM output is written
  ONLY into the isolated `llm_rerank`/`final_score` fields and never into any
  human adjudication field (`decision`, review buckets, dispositions).

Standalone usage:
  python scripts/review_prioritizer.py --ledger results/unified_defects_ledger.json --top 15
  python scripts/review_prioritizer.py --ledger ... --top 0 --json

Noise annotation is a screening aid (review_status = needs_legal_review): a
`noise_reason` never constitutes a legal determination and never mutates the
underlying ledger item.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parent.parent
PROMPT_VERSION = "review-rerank.v3"
DEFAULT_LLM_BASE_URL = "https://api.openai.com/v1"
DEFAULT_LLM_BATCH_SIZE = 20
# Thinking-mode endpoints (e.g. GLM with reasoning enabled) answer a 20-item
# batch in ~200s, so a 60s read timeout times out every batch. 300s fits them.
DEFAULT_LLM_TIMEOUT = 300.0

# Stage-1 objective score ceiling: the sum of every stage-1 component's
# theoretical maximum (topic 3 + cross-channel 3 + counterexample 2 + Lean 1 +
# article location 1 + high priority 1 + practice alert 3).
MAX_STAGE1_SCORE = 14
# Stage-2 sub-score maxima; the program sums them into a 0-100 llm_score.
VERIFIABILITY_MAX = 35
IMPACT_MAX = 40
SPECIFICITY_MAX = 25
# Single continuous composite score weights.
LLM_WEIGHT = 0.6
STAGE1_WEIGHT = 0.4
# A cleaned evidence quote must be at least this long to count as evidence.
MIN_EVIDENCE_QUOTE_CHARS = 6
EVIDENCE_MATERIAL_FIELDS = ("claim", "summary", "counterexample", "verbatim_quote", "law_articles")

# Fields the prioritizer is allowed to add to a brief row. Anything else — in
# particular every human adjudication field — is off-limits by construction.
ALLOWED_ROW_KEYS = frozenset({
    "score", "rank_reason", "noise", "noise_reason", "source_tier", "final_score", "llm_rerank",
})
# Human legal adjudication fields that stage 2 must never write, by red line.
HUMAN_ADJUDICATION_FIELDS = frozenset({"decision", "review_bucket", "disposition", "doctrinal_verdict"})

TOPIC_WEIGHTS = {
    "arithmetic_or_penalty_inversion": 3,
    "deadlock_or_contradiction": 3,
    "threshold_or_boundary_gap": 3,
    "conflicting_definition": 2,
    "obligation_or_ambiguity_gap": 2,
    "procedure_or_limitation_clash": 2,
    "stale_agency_name": 0,
    "stale_or_broken_ref": 0,
    "punctuation_error": 0,
}
UNKNOWN_TOPIC_WEIGHT = 1

# 法源层级同分决胜（owner 拍板「先改1」）：全国人大法律(1) > 行政法规(2) > 司法解释(3) >
# 其他(4)。与 scripts/cross_level_cascade_audit.py 的 tier 语义一致，按 ledger 通道判定，
# 多通道命中时取最高层级（就高不就低）；纯决胜键，不改变得分。
SOURCE_TIER_BY_CHANNEL = {
    "core_deep_audit": 1,
    "national_semantic_300": 1,
    "national_static_300": 1,
    "national_z3_300": 1,
    "deep_semantics_exposed": 1,
    "admin_regs_z3": 2,
    "ji_static_audit": 3,
}
UNKNOWN_SOURCE_TIER = 4
SOURCE_TIER_LABELS = {1: "法律", 2: "行政法规", 3: "司法解释", 4: "其他"}


def source_tier(item: dict[str, Any]) -> int:
    """Deterministic legal-source hierarchy from ledger discovery channels."""
    tiers = [SOURCE_TIER_BY_CHANNEL.get(str(c), UNKNOWN_SOURCE_TIER)
             for c in item.get("source_channels", [])]
    return min(tiers) if tiers else UNKNOWN_SOURCE_TIER

# Screening list for repealed offences. Entries must cite in-repo evidence of an
# upstream human doctrinal report; the signal only folds the lead to the bottom
# with an explicit reason, it never adjudicates anything.
REPEALED_OFFENCE_SIGNALS = (
    {
        "match_token": "嫖宿幼女罪",
        "label": "嫖宿幼女罪",
        "evidence": "现行刑法已删除该罪（刑法修正案（九）），仓库线索跟踪见 upstream issue #2726 的法学复核报告",
    },
)

NOISE_RULE_LABELS = {
    "subject_law_repealed": "所载法律已废止",
    "subject_interpretation_repealed": "所载司法解释已废止",
    "subject_interpretation_superseded": "所载司法解释已被明示取代/修正",
    "subject_offence_repealed": "所涉罪名已被废除",
    "already_resolved_false_positive": "人工复核已排除误报",
    "already_confirmed": "人工复核已实锤定性",
}

_BRACKET_RE = re.compile(r"[《〈》〉\"\"''　\s]")


def normalize_title(value: str) -> str:
    """Canonicalize a law/interpretation title for exact registry matching."""
    return _BRACKET_RE.sub("", (value or "").strip())


def canonical(obj: Any) -> str:
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def sha256_hex(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def stage1_normalized(score: Any) -> float:
    """Map the stage-1 objective score onto the 0-100 scale (raw float)."""
    try:
        value = float(score)
    except (TypeError, ValueError):
        value = 0.0
    value = max(0.0, min(value, float(MAX_STAGE1_SCORE)))
    return value / float(MAX_STAGE1_SCORE) * 100.0


def llm_score_of(llm: Any) -> int | None:
    """Summed 0-100 stage-2 score for a valid (ok/cached) rerank entry, else None."""
    if not isinstance(llm, dict) or llm.get("status") not in {"ok", "cached"}:
        return None
    total = llm.get("llm_score")
    if total is None:
        parts = (llm.get("verifiability_score"), llm.get("impact_score"), llm.get("specificity_score"))
        if not all(isinstance(p, (int, float)) and not isinstance(p, bool) for p in parts):
            return None
        total = int(parts[0]) + int(parts[1]) + int(parts[2])
    if isinstance(total, bool) or not isinstance(total, (int, float)):
        return None
    return int(total)


def compute_final_score(score: Any, llm: Any) -> float:
    """Single continuous 0-100 composite score.

    Valid LLM entry: 0.6 * llm_score + 0.4 * stage1_norm. Missing/degraded/
    suspect entries fall back to pure stage1_norm, which keeps the
    deterministic-only ordering identical to the stage-1 baseline.
    """
    base = stage1_normalized(score)
    total = llm_score_of(llm)
    if total is None:
        return base
    return LLM_WEIGHT * float(total) + STAGE1_WEIGHT * base


def llm_score_line(llm: Any) -> str | None:
    """One-line stage-2 text rendering (sub-scores, reason, focus, fallbacks)."""
    if not isinstance(llm, dict) or not llm.get("status"):
        return None
    status = llm.get("status")
    provisional = " · 暂定名次，待补评后确认全榜" if llm.get("provisional") else ""
    if status in {"ok", "cached"}:
        focus = f" · 复核焦点 {llm['focus_question']}" if llm.get("focus_question") else ""
        return (
            f"LLM 评分 {llm.get('llm_score', 0)}"
            f"（可验证 {llm.get('verifiability_score')}/35 · 影响 {llm.get('impact_score')}/40 · "
            f"具体度 {llm.get('specificity_score')}/25）· {llm.get('one_line_reason', '')}{focus}"
            + provisional
        )
    if status == "suspect_mismatch":
        return (
            "LLM 评分 suspect_mismatch（原文短引未命中本条材料，疑似串扰，已回退阶段1）"
            f" · {llm.get('one_line_reason', '')}" + provisional
        )
    return f"LLM 评分 {status}（该条回退确定性排序）" + provisional


# Only discard typographic separators. Decimal points, signs, comparison
# operators and other numeric punctuation carry meaning in a quotation.
_QUOTE_PUNCT_RE = re.compile(r"""[\s，。、；：？！…;?"'“”‘’()（）\[\]【】{}《》〈〉]+""")
_QUOTE_NUMBER_RE = re.compile(r"[<>!=≤≥≠＜＞＝]*[+\-−＋－]?(?:\d+(?:[.,，．]\d+)*|\.\d+)(?:[%％‰])?")


def clean_quote_text(text: Any) -> str:
    """Ignore typography without joining adjacent numbers such as 第1、2条."""
    source = str(text or "")

    def separator(match: re.Match[str]) -> str:
        left, right = match.span()
        if source[left - 1:left].isdigit() and source[right:right + 1].isdigit():
            return match.group()
        return ""

    return _QUOTE_PUNCT_RE.sub(separator, source)


def evidence_quote_matches(quote: Any, digest: dict[str, Any]) -> bool:
    """True when the cleaned quote is >= 6 chars and verbatim in this item's material."""
    cleaned = clean_quote_text(quote)
    if len(cleaned) < MIN_EVIDENCE_QUOTE_CHARS:
        return False
    for field in EVIDENCE_MATERIAL_FIELDS:
        text = clean_quote_text(digest.get(field, ""))
        offset = text.find(cleaned)
        if offset < 0:
            continue
        # Neither boundary may cut through a number or its sign/comparator.
        interior = {pos for token in _QUOTE_NUMBER_RE.finditer(text)
                    for pos in range(token.start() + 1, token.end())}
        while offset >= 0:
            if offset not in interior and offset + len(cleaned) not in interior:
                return True
            offset = text.find(cleaned, offset + 1)
    return False


# Fixed calibration anchors shipped inside the stage-2 prompt so every batch is
# scored on the same ruler. They are synthetic ("示例法") and never output.
ANCHOR_EXAMPLES = (
    {
        "item_id": "anchor_high",
        "law_articles": "《示例法》第10条",
        "topic": "arithmetic_or_penalty_inversion",
        "claim": "无违法所得处1万元以上5万元以下罚款；有违法所得处违法所得1至5倍罚款，违法所得1元时上限仅5元",
        "summary": "两档罚则按有无违法所得互斥切换，违法所得1元时罚款上限由5万元断崖跌至5元",
        "counterexample": "违法所得1元 → 上限5元；无违法所得 → 下限1万元",
        "verbatim_quote": "没有违法所得的，处一万元以上五万元以下罚款；有违法所得的，处违法所得一倍以上五倍以下罚款",
        "verifiability_score": 31,
        "impact_score": 34,
        "specificity_score": 22,
        "evidence_quote": "有违法所得的，处违法所得一倍以上五倍以下罚款",
        "one_line_reason": "临界点上下罚款上限断崖倒挂，可由原文数字直接验算",
        "focus_question": "核对是否另有裁量基准衔接规定适用",
    },
    {
        "item_id": "anchor_mid",
        "law_articles": "《示例法》第22条",
        "topic": "obligation_or_ambiguity_gap",
        "claim": "条文要求'及时'向主管部门报告，但未明确期限，执法口径不一",
        "summary": "期限未量化，需结合实施条例理解，影响面中等",
        "counterexample": "",
        "verbatim_quote": "应当及时向主管部门报告",
        "verifiability_score": 21,
        "impact_score": 18,
        "specificity_score": 13,
        "evidence_quote": "应当及时向主管部门报告",
        "one_line_reason": "义务期限表述模糊，需核对实施细则是否已量化",
        "focus_question": "核对配套实施条例是否明确具体天数",
    },
    {
        "item_id": "anchor_low",
        "law_articles": "《示例办法》第3条",
        "topic": "stale_agency_name",
        "claim": "条文提到'某办公室'，名称与现行机构名称不一致",
        "summary": "机构名称核对类线索，影响引用准确性",
        "counterexample": "",
        "verbatim_quote": "由某办公室负责解释",
        "verifiability_score": 9,
        "impact_score": 7,
        "specificity_score": 5,
        "evidence_quote": "由某办公室负责解释",
        "one_line_reason": "仅机构名称用语陈旧，无实质规范冲突",
        "focus_question": "核对现行机构名称与职责承接文件",
    },
    {
        "item_id": "anchor_conflict",
        "law_articles": "《示例法》第30条",
        "topic": "threshold_or_boundary_gap",
        "claim": "摘要称逾期未改正处5万元以上50万元以下罚款，与原文引文的1万元以上10万元以下冲突",
        "summary": "摘要数值与原文引文不一致，无法据此验算临界点",
        "counterexample": "摘要称下限5万元，原文引文为下限1万元",
        "verbatim_quote": "逾期未改正的，处一万元以上十万元以下罚款",
        "verifiability_score": 7,
        "impact_score": 10,
        "specificity_score": 5,
        "evidence_quote": "逾期未改正的，处一万元以上十万元以下罚款",
        "one_line_reason": "摘要数值与原文引文冲突，须先核对原文，不盲信摘要",
        "focus_question": "核对原文罚款幅度与摘要数值是否误引",
    },
)


class NoiseRegistry:
    """Deterministic repeal registries loaded from committed repo artifacts."""

    def __init__(self) -> None:
        self.laws: dict[str, dict[str, Any]] = {}
        self.interpretations: dict[str, dict[str, Any]] = {}
        self.offences: tuple[dict[str, str], ...] = REPEALED_OFFENCE_SIGNALS
        self.sources: list[str] = []
        self.unavailable: list[str] = []

    def _add_law(self, short: str, full: str, info: dict[str, Any]) -> None:
        entry = dict(info)
        for alias in (short, full):
            key = normalize_title(alias)
            if key:
                self.laws.setdefault(key, entry)

    def _add_interpretation(self, title: str, info: dict[str, Any]) -> None:
        key = normalize_title(title)
        if key:
            self.interpretations.setdefault(key, dict(info))

    def describe(self) -> dict[str, int]:
        return {
            "repealed_laws": len({normalize_title(v.get("law_full") or "") for v in self.laws.values()}),
            "repealed_interpretations": len(self.interpretations),
            "repealed_offence_signals": len(self.offences),
            "unavailable_sources": len(self.unavailable),
        }


def load_noise_registry(root: Path = ROOT) -> NoiseRegistry:
    """Load every repeal registry already present in the repo; never fetch.

    Missing or unloadable sources degrade to "no annotation from that source"
    instead of failing: stage 1 must stay runnable in any environment.
    """
    registry = NoiseRegistry()

    # 1) Repealed statutes — canonical registry in scripts/national_batch_audit.py.
    try:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from national_batch_audit import REPEALED_STATUTES  # noqa: PLC0415

        for short, row in REPEALED_STATUTES.items():
            registry._add_law(
                short,
                row.get("full", ""),
                {
                    "kind": "subject_law_repealed",
                    "law_full": row.get("full", short),
                    "repealed_on": row.get("repealed_on", ""),
                    "repealed_by": row.get("by", ""),
                },
            )
        registry.sources.append("scripts/national_batch_audit.py:REPEALED_STATUTES")
    except Exception as exc:  # pragma: no cover - depends on repo state
        registry.unavailable.append(f"repealed_statutes: {exc}")

    # 2) Judicial interpretations — ji_authority reconciled status joined with the
    #    frozen-baseline registry of known officially repealed JIs (record ids).
    records_path = root / "results" / "ji_authority" / "records.jsonl"
    known_repealed_ids: dict[str, dict[str, Any]] = {}
    try:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from cross_level_cascade_audit import FROZEN_BASELINE_KNOWN_REPEALED_JIS  # noqa: PLC0415

        for spec in FROZEN_BASELINE_KNOWN_REPEALED_JIS:
            known_repealed_ids[spec["record_id"]] = {
                "repealed_on": spec.get("repealed_on", ""),
                "repealed_by": spec.get("repealing_instrument", ""),
            }
        registry.sources.append("scripts/cross_level_cascade_audit.py:FROZEN_BASELINE_KNOWN_REPEALED_JIS")
    except Exception as exc:  # pragma: no cover - depends on repo state
        registry.unavailable.append(f"frozen_baseline_repealed_jis: {exc}")

    if records_path.is_file():
        try:
            for line in records_path.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                row = json.loads(line)
                title = row.get("title", "")
                spec = known_repealed_ids.get(row.get("record_id", ""))
                status = row.get("reconciled_status", "")
                if spec or status in {"repealed", "amended_or_superseded"}:
                    kind = (
                        "subject_interpretation_repealed"
                        if status != "amended_or_superseded"
                        else "subject_interpretation_superseded"
                    )
                    info = {
                        "kind": kind,
                        "repealed_on": (spec or {}).get("repealed_on", ""),
                        "repealed_by": (spec or {}).get("repealed_by", ""),
                        "ji_status": status,
                    }
                    if spec and not info["repealed_on"]:
                        info["repealed_on"] = spec.get("repealed_on", "")
                    registry._add_interpretation(title, info)
            registry.sources.append("results/ji_authority/records.jsonl:reconciled_status")
        except Exception as exc:  # pragma: no cover - depends on repo state
            registry.unavailable.append(f"ji_authority_records: {exc}")
    else:
        registry.unavailable.append("ji_authority_records: results/ji_authority/records.jsonl missing")

    return registry


def _noise_reason_text(kind: str, info: dict[str, Any]) -> str:
    label = NOISE_RULE_LABELS.get(kind, kind)
    parts = [label]
    if info.get("repealed_on"):
        parts.append(f"废止/失效日 {info['repealed_on']}")
    if info.get("repealed_by"):
        parts.append(f"依据 {info['repealed_by']}")
    if info.get("evidence"):
        parts.append(info["evidence"])
    return "：".join(parts[:1]) + "（" + "；".join(parts[1:]) + "）" if len(parts) > 1 else label


def annotate_item(item: dict[str, Any], registry: NoiseRegistry) -> list[dict[str, Any]]:
    """Return deterministic noise annotations for one ledger item (may be empty)."""
    reasons: list[dict[str, Any]] = []
    law = normalize_title(item.get("law", ""))
    law_hit = registry.laws.get(law)
    if law_hit:
        reasons.append(dict(law_hit))
    ji_hit = registry.interpretations.get(law)
    if ji_hit:
        reasons.append(dict(ji_hit))
    blob = "".join(
        item.get(field, "") for field in ("law", "title_zh", "citation_zh", "summary_zh")
    )
    for signal in registry.offences:
        if signal["match_token"] in blob:
            reasons.append({"kind": "subject_offence_repealed", **signal})
            break
    bucket = item.get("review_bucket", "")
    if bucket == "resolved_false_positive":
        reasons.append({"kind": "already_resolved_false_positive"})
    elif bucket == "confirmed":
        reasons.append({"kind": "already_confirmed"})
    return reasons


def score_item(item: dict[str, Any], practice_alert: bool = False) -> tuple[int, str]:
    """Deterministic stage-1 score and a readable reason from objective fields only."""
    tags: list[str] = []
    score = 0

    topic = item.get("topic_class", "")
    topic_weight = TOPIC_WEIGHTS.get(topic, UNKNOWN_TOPIC_WEIGHT)
    score += topic_weight
    if topic_weight:
        tags.append(item.get("topic_label_zh") or topic)

    channels = sorted({str(c) for c in item.get("source_channels", [])})
    channel_bonus = min(max(len(channels) - 1, 0), 3)
    score += channel_bonus
    if channel_bonus:
        tags.append(f"多引擎交叉命中{len(channels)}路")

    if str(item.get("counterexample_zh", "")).strip():
        score += 2
        tags.append("附具体反例")
    if item.get("has_lean_proof"):
        score += 1
        tags.append("有Lean证明记录")
    if item.get("articles"):
        score += 1
        tags.append("条文定位明确")
    if item.get("priority") == "high":
        score += 1
        tags.append("高优先级线索")
    if practice_alert:
        score += 3
        tags.append("实务初筛风险在案")

    reason = "；".join(tags) if tags else "客观信号较少，暂列后段"
    return score, reason


class ReviewPrioritizer:
    """Stage 1 deterministic annotate + rank, with optional Stage 2 LLM rerank."""

    def __init__(self, registry: NoiseRegistry | None = None, llm: "LlmReranker | None" = None) -> None:
        self.registry = registry if registry is not None else NoiseRegistry()
        self.llm = llm

    def annotate(self, ledger_items, matches=None) -> dict[str, dict[str, Any]]:
        """Return {item_id: annotation} computed only from objective fields."""
        annotations: dict[str, dict[str, Any]] = {}
        for item in ledger_items:
            practice_alert = bool((matches or {}).get(item["primary_id"], {}).get("slug") in {"risk", "exploited"})
            score, reason = score_item(item, practice_alert)
            noise_hits = annotate_item(item, self.registry)
            annotations[item["id"]] = {
                "score": score,
                "rank_reason": reason,
                "noise": bool(noise_hits),
                "noise_reason": "；".join(_noise_reason_text(h.get("kind", ""), h) for h in noise_hits) or None,
                "source_tier": source_tier(item),
                "final_score": stage1_normalized(score),
            }
        return annotations

    @staticmethod
    def attach_row(row: dict[str, Any], annotation: dict[str, Any]) -> None:
        for key, value in annotation.items():
            if key in ALLOWED_ROW_KEYS:
                row[key] = value

    @staticmethod
    def row_sort_key(row: dict[str, Any]) -> tuple:
        """Noise-free leads first; then the continuous composite final_score
        (raw float, never rounded) from high to low, ties broken by LLM impact,
        LLM verifiability, legal-source hierarchy (national law > administrative
        regulation > judicial interpretation) and finally the fixed ID."""
        llm = row.get("llm_rerank")
        valid = isinstance(llm, dict) and llm.get("status") in {"ok", "cached"}
        impact = llm.get("impact_score", -1) if valid else -1
        verifiability = llm.get("verifiability_score", -1) if valid else -1
        final_score = row.get("final_score")
        if final_score is None:
            final_score = compute_final_score(row.get("score", 0), llm)
        return (
            1 if row.get("noise") else 0,
            -float(final_score),
            -int(impact),
            -int(verifiability),
            int(row.get("source_tier", UNKNOWN_SOURCE_TIER)),
            str(row.get("id", "")),
        )

    def rerank(self, rows, items_by_id) -> dict[str, Any]:
        """Stage 2. Mutates rows ONLY via allowlisted keys (`llm_rerank`,
        `final_score`), never any human adjudication field."""
        if self.llm is None:
            for row in rows:
                if "llm_rerank" in row:
                    row.pop("llm_rerank")
                    row["final_score"] = stage1_normalized(row.get("score", 0))
            return {"mode": "deterministic", "degraded": False, "llm": None}
        meta = self.llm.run(rows, items_by_id)
        for row in rows:
            row["final_score"] = compute_final_score(row.get("score", 0), row.get("llm_rerank"))
        return {"mode": "llm_rerank", "degraded": meta.get("degraded", False), "llm": meta}


class LlmReranker:
    """OpenAI-compatible batched reranker with incremental cache and fail-safe."""

    def __init__(
        self,
        model: str | None = None,
        api_key: str | None = None,
        base_url: str | None = None,
        batch_size: int = DEFAULT_LLM_BATCH_SIZE,
        max_items: int = 0,
        cache_path: str | Path | None = None,
        timeout: float = DEFAULT_LLM_TIMEOUT,
        transport: Callable[[str, dict[str, Any], str, float], dict[str, Any]] | None = None,
        retry_delay: float = 2.0,
    ) -> None:
        self.model = model or os.environ.get("OPENAI_MODEL", "")
        self.api_key = api_key or os.environ.get("OPENAI_API_KEY", "")
        self.base_url = (base_url or os.environ.get("OPENAI_BASE_URL") or DEFAULT_LLM_BASE_URL).rstrip("/")
        self.batch_size = batch_size
        self.max_items = max_items
        self.cache_path = Path(cache_path) if cache_path else None
        self.timeout = timeout
        self.transport = transport
        self.retry_delay = retry_delay
        self.disabled_reason = ""
        if not self.model:
            self.disabled_reason = "未提供 --llm-model 且环境变量 OPENAI_MODEL 为空"
        elif not self.api_key:
            self.disabled_reason = "未提供 API Key（环境变量 OPENAI_API_KEY 为空）"
        self._cache: dict[str, dict[str, Any]] = {}
        if self.cache_path is not None:
            self._cache = self._load_cache(self.cache_path)

    # ---- cache ----
    @staticmethod
    def _read_cache(path: Path) -> dict[str, Any]:
        """Only files written in this cache format may be replaced."""
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except FileNotFoundError:
            return {}
        except ValueError as exc:
            raise OSError(f"not a review cache: {path}") from exc
        if not (isinstance(raw, dict) and set(raw) == {"prompt_version", "entries"}
                and isinstance(raw["prompt_version"], str) and raw["prompt_version"].startswith("review-rerank.")
                and isinstance(raw["entries"], dict)):
            raise OSError(f"not a review cache: {path}")
        return raw

    @classmethod
    def _load_cache(cls, path: Path) -> dict[str, dict[str, Any]]:
        try:
            raw = cls._read_cache(path)
        except OSError:
            return {}
        if raw.get("prompt_version") != PROMPT_VERSION:
            return {}
        return raw["entries"]

    def _save_cache(self) -> None:
        if self.cache_path is None:
            return
        self.cache_path.parent.mkdir(parents=True, exist_ok=True)
        self._read_cache(self.cache_path)  # Recheck the destination immediately before writing.
        payload = {"prompt_version": PROMPT_VERSION, "entries": self._cache}
        tmp = tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=self.cache_path.parent, delete=False)
        try:
            with tmp:
                json.dump(payload, tmp, ensure_ascii=False, sort_keys=True, indent=1)
                tmp.write("\n")
            Path(tmp.name).replace(self.cache_path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)

    def cache_key(self, item_id: str, digest: str) -> str:
        return sha256_hex("\x00".join((item_id, digest, self.model, PROMPT_VERSION)))

    # ---- prompt ----
    @staticmethod
    def item_digest(item: dict[str, Any], row: dict[str, Any]) -> dict[str, Any]:
        def clip(value, limit):
            text = str(value or "")
            return text[:limit]

        return {
            "item_id": row.get("id", item.get("id", "")),
            "queue": row.get("queue", "review"),
            "department": row.get("department", ""),
            "law_articles": row.get("citation", ""),
            "topic": row.get("topic", ""),
            "claim": clip(item.get("title_zh"), 500),
            "summary": clip(item.get("summary_zh"), 600),
            "counterexample": clip(item.get("counterexample_zh"), 400),
            "verbatim_quote": clip(item.get("quote"), 300),
            "cross_channel_hits": len(set(item.get("source_channels", []))),
            "has_lean_proof": bool(item.get("has_lean_proof")),
            "noise_reason": row.get("noise_reason"),
        }

    def build_prompt(self, batch_digests: list[dict[str, Any]]) -> list[dict[str, str]]:
        schema = (
            '{"items": [{"item_id": "<原样返回 item_id>", '
            '"verifiability_score": <0-35整数>, "impact_score": <0-40整数>, '
            '"specificity_score": <0-25整数>, '
            '"evidence_quote": "<该条输入材料中逐字摘录的 8-30 字短引>", '
            '"one_line_reason": "<不超过60字的理由>", '
            '"focus_question": "<不超过60字的复核焦点>"}]}'
        )
        system = (
            "你是中国法律形式化复核线索的评分助手。给定一批待复核线索，请对每条线索独立打三个维度的整数分。"
            "不限高分条数、不设比例配额，按材料实际水平给分（够好就给高分，普通的就是普通分）。\n"
            "三个维度：\n"
            "1) verifiability_score（0-35）：争点中的逻辑或数值冲突是否具体明确、可被给定材料客观证伪；"
            "能直接从条文引证/主张/摘要/反例/原文引文核对的给高分，笼统描述给低分。\n"
            "2) impact_score（0-40）：法学与实务影响面，仅按给定材料实际支持的影响范围给分；"
            "禁止编造法条、案例、数据或实务频率。\n"
            "3) specificity_score（0-25）：问题具体度与独立复核价值；泛泛而谈、材料不足或明显模板化重复给低分。\n"
            "硬性要求：只依据给定材料判断；材料不足就在对应维度给低分并在理由中注明；"
            "evidence_quote 必须是从该条输入材料中逐字摘录的 8-30 字原文短引（不得改写、不得拼接，供程序核对该条身份）；"
            "one_line_reason 不超过 60 字；focus_question 为建议人工核对的一个关键点，不超过 60 字。\n"
            "若摘要主张与原文引文在数值或例外条件上冲突，不得盲信摘要，verifiability_score 应给低分，"
            "并在 one_line_reason 与 focus_question 中明确标注待核对原文。\n"
            "评分尺度锚点（固定样例，仅供校准各维度尺度，不要输出它们）："
            + json.dumps(list(ANCHOR_EXAMPLES), ensure_ascii=False)
            + "\n"
            f"输出必须是且仅是这个 JSON 结构（不要包含任何其他文字或代码围栏）：{schema}"
        )
        user = "待评估线索（JSON 数组）：\n" + json.dumps(batch_digests, ensure_ascii=False)
        return [{"role": "system", "content": system}, {"role": "user", "content": user}]

    # ---- transport ----
    def _default_transport(self, url: str, payload: dict[str, Any], api_key: str, timeout: float) -> dict[str, Any]:
        request = urllib.request.Request(
            url,
            data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
            },
            method="POST",
        )
        with urllib.request.urlopen(request, timeout=timeout) as response:
            return json.loads(response.read().decode("utf-8"))

    def _chat(self, messages: list[dict[str, str]]) -> str:
        payload = {
            "model": self.model,
            "messages": messages,
            "temperature": 0,
        }
        url = f"{self.base_url}/chat/completions"
        transport = self.transport or self._default_transport
        last_error: Exception | None = None
        for attempt in range(2):
            try:
                response = transport(url, payload, self.api_key, self.timeout)
                content = response["choices"][0]["message"]["content"]
                if not isinstance(content, str):
                    raise ValueError("LLM 返回的 message.content 不是字符串")
                return content
            except urllib.error.HTTPError as exc:
                if 400 <= exc.code < 500:
                    raise  # client error (e.g. auth): retrying cannot help
                last_error = exc
            except Exception as exc:  # network / shape errors all degrade
                last_error = exc
            if attempt == 0 and self.retry_delay > 0:
                time.sleep(self.retry_delay)
        raise RuntimeError(f"LLM 调用失败：{last_error}")

    @staticmethod
    def _validate_entry(entry: dict[str, Any], item_id: Any) -> dict[str, Any]:
        bounds = (
            ("verifiability_score", VERIFIABILITY_MAX),
            ("impact_score", IMPACT_MAX),
            ("specificity_score", SPECIFICITY_MAX),
        )
        scores: dict[str, int] = {}
        for key, top in bounds:
            value = entry.get(key)
            if isinstance(value, bool) or not isinstance(value, int) or not (0 <= value <= top):
                raise ValueError(f"LLM 返回条目不满足固定 schema：{item_id!r} 的 {key} 越界")
            scores[key] = value
        reason = entry.get("one_line_reason")
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError(f"LLM 返回条目不满足固定 schema：{item_id!r} 缺少 one_line_reason")
        quote = entry.get("evidence_quote")
        if not isinstance(quote, str) or not quote.strip():
            raise ValueError(f"LLM 返回条目不满足固定 schema：{item_id!r} 缺少 evidence_quote")
        focus = entry.get("focus_question")
        if not isinstance(focus, str) or not focus.strip():
            raise ValueError(f"LLM 返回条目不满足固定 schema：{item_id!r} 缺少 focus_question")
        return {
            **scores,
            "llm_score": scores["verifiability_score"] + scores["impact_score"] + scores["specificity_score"],
            "evidence_quote": quote.strip(),
            "one_line_reason": reason.strip(),
            "focus_question": focus.strip(),
        }

    @staticmethod
    def parse_response(content: str, expected_ids: set[str]) -> dict[str, dict[str, Any]]:
        """Strictly parse and validate the fixed schema; return {item_id: entry}."""
        text = content.strip()
        fence = re.match(r"^```(?:json)?\s*(.*?)\s*```$", text, re.S)
        if fence:
            text = fence.group(1).strip()
        data = json.loads(text)
        if isinstance(data, dict):
            data = data.get("items")
        if not isinstance(data, list):
            raise ValueError("LLM 返回的不是 JSON 数组或含 items 数组的对象")
        # Group recognizable ids before schema validation: a conflicting duplicate
        # whose extra copy is malformed (e.g. blank focus_question) must only
        # invalidate that id, never fail the whole batch or drop normal peers.
        grouped: dict[str, list[dict[str, Any]]] = {}
        for entry in data:
            if not isinstance(entry, dict):
                raise ValueError("LLM 返回的 items 元素不是对象")
            item_id = entry.get("item_id")
            if item_id not in expected_ids:
                continue  # stray id: ignore rather than fail the whole batch
            grouped.setdefault(item_id, []).append(entry)

        parsed: dict[str, dict[str, Any]] = {}
        for item_id, entries in grouped.items():
            if len(entries) == 1:
                # Single entries stay strict: any schema violation fails the batch.
                parsed[item_id] = LlmReranker._validate_entry(entries[0], item_id)
                continue
            normalized_entries: list[dict[str, Any]] = []
            invalid_duplicate = False
            for entry in entries:
                try:
                    normalized_entries.append(LlmReranker._validate_entry(entry, item_id))
                except ValueError:
                    invalid_duplicate = True
                    break
            if invalid_duplicate or len({canonical(e) for e in normalized_entries}) > 1:
                # Conflicting duplicates never overwrite or cache: mark only that
                # id for a stage-1 fallback; same-batch peers stay unaffected.
                parsed[item_id] = {"status": "duplicate_conflict"}
            else:
                parsed[item_id] = normalized_entries[0]
        return parsed

    # ---- orchestration ----
    def run(self, rows, items_by_id) -> dict[str, Any]:
        """Rerank ALL given rows in batches; every failure falls back silently."""
        targets = list(rows)
        # Reusing a report must never carry old scores into an unprocessed row.
        for row in targets:
            row.pop("llm_rerank", None)
        meta: dict[str, Any] = {
            "model": self.model,
            "prompt_version": PROMPT_VERSION,
            "requested": 0,
            "batches": 0,
            "evaluated_fresh": 0,
            "cache_hits": 0,
            "fallback_items": 0,
            "provisional_items": 0,
            "suspect_mismatch": 0,
            "duplicate_conflict": 0,
            "cache_path": str(self.cache_path) if self.cache_path else None,
            "degraded": False,
            "status": "ok",
        }
        if self.disabled_reason:
            meta["status"] = "skipped_missing_credentials"
            meta["degraded"] = True
            meta["detail"] = self.disabled_reason
            print(f"[review-prioritizer] LLM 精排未启用（已回退确定性排序）：{self.disabled_reason}", file=sys.stderr)
            return meta

        if self.max_items > 0:
            targets = targets[: self.max_items]
        meta["requested"] = len(targets)

        rows_by_id: dict[str, dict[str, Any]] = {}
        digests: dict[str, dict[str, Any]] = {}
        keys: dict[str, str] = {}
        for row in targets:
            item_id = str(row.get("id", ""))
            item = items_by_id.get(item_id, {})
            digest_data = self.item_digest(item, row)
            rows_by_id[item_id] = row
            digests[item_id] = digest_data
            keys[item_id] = self.cache_key(item_id, canonical(digest_data))

        pending: list[str] = []
        for row in targets:
            item_id = str(row.get("id", ""))
            cached = self._cache.get(keys[item_id])
            if isinstance(cached, dict) and cached.get("status") == "ok" and isinstance(cached.get("entry"), dict):
                raw = cached["entry"]
                try:
                    entry = self._validate_entry(raw, item_id)
                except ValueError:
                    pass
                else:
                    if (type(raw.get("llm_score")) is int and raw["llm_score"] == entry["llm_score"]
                            and evidence_quote_matches(entry["evidence_quote"], digests[item_id])):
                        row["llm_rerank"] = {**entry, "status": "cached"}
                        meta["cache_hits"] += 1
                        continue
            self._cache.pop(keys[item_id], None)
            pending.append(item_id)

        batches = [pending[i : i + self.batch_size] for i in range(0, len(pending), self.batch_size)] if pending else []
        meta["batches"] = len(batches)
        for batch_ids in batches:
            batch_digests = [digests[i] for i in batch_ids]
            try:
                content = self._chat(self.build_prompt(batch_digests))
                parsed = self.parse_response(content, set(batch_ids))
            except Exception as exc:
                meta["degraded"] = True
                meta["status"] = "degraded_batch_failure"
                meta.setdefault("errors", []).append(str(exc))
                print(f"[review-prioritizer] 批次失败，该批 {len(batch_ids)} 条回退确定性排序：{exc}", file=sys.stderr)
                continue
            for item_id in batch_ids:
                entry = parsed.get(item_id)
                if entry is None:
                    rows_by_id[item_id]["llm_rerank"] = {"status": "missing_from_response"}
                    meta["degraded"] = True
                    if meta["status"] == "ok":
                        meta["status"] = "degraded_partial_response"
                    continue
                if entry.get("status") == "duplicate_conflict":
                    # Same-batch duplicate id with conflicting fields: never
                    # overwrite or cache; fall back only this lead to stage 1.
                    rows_by_id[item_id]["llm_rerank"] = {"status": "duplicate_conflict"}
                    meta["degraded"] = True
                    meta["duplicate_conflict"] += 1
                    if meta["status"] == "ok":
                        meta["status"] = "degraded_duplicate_conflict"
                    continue
                if not evidence_quote_matches(entry.get("evidence_quote", ""), digests[item_id]):
                    # Suspected cross-talk: the verbatim quote is not from this
                    # item's own material. Never cache or expose its scores; fall
                    # back to stage 1 with only diagnostic text.
                    rows_by_id[item_id]["llm_rerank"] = {
                        "status": "suspect_mismatch",
                        "evidence_quote": entry.get("evidence_quote", ""),
                        "one_line_reason": entry.get("one_line_reason", ""),
                        "focus_question": entry.get("focus_question", ""),
                    }
                    meta["degraded"] = True
                    meta["suspect_mismatch"] += 1
                    if meta["status"] == "ok":
                        meta["status"] = "degraded_suspect_mismatch"
                    continue
                rows_by_id[item_id]["llm_rerank"] = {**entry, "status": "ok"}
                self._cache[keys[item_id]] = {"entry": entry, "status": "ok"}
                meta["evaluated_fresh"] += 1
            try:
                self._save_cache()
            except OSError as exc:
                meta.setdefault("errors", []).append(f"cache write failed: {exc}")

        fallback_items = 0
        provisional_items = 0
        for row in targets:
            llm = row.get("llm_rerank")
            if not (isinstance(llm, dict) and llm.get("status") in {"ok", "cached"}):
                current = dict(llm) if isinstance(llm, dict) else {"status": "fallback"}
                current["provisional"] = True
                row["llm_rerank"] = current
                fallback_items += 1
                provisional_items += 1
        meta["fallback_items"] = fallback_items
        meta["provisional_items"] = provisional_items
        if meta["degraded"]:
            meta["detail"] = meta.get("detail", "") or (
                "存在批次失败、响应缺失、同批重复条目冲突或原文短引未命中（疑似串扰），相关线索回退确定性排序"
            )
        return meta


def default_top() -> int:
    return 15


def positive_int(value: str) -> int:
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return number


def nonnegative_int(value: str) -> int:
    number = int(value)
    if number < 0:
        raise argparse.ArgumentTypeError("must be nonnegative")
    return number


def positive_float(value: str) -> float:
    number = float(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("must be positive")
    return number


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ledger", help="Path to unified_defects_ledger.json; default rebuilds from repo")
    parser.add_argument("--root", help="Repository root; default is the repo containing this script")
    parser.add_argument("--department", help="Exact Chinese department name filter")
    parser.add_argument("--top", type=nonnegative_int, default=default_top(), help="Rows to list; 0 for all")
    parser.add_argument("--json", action="store_true", help="Emit JSON instead of a text table")
    parser.add_argument("--no-noise", action="store_true", help="Hide noise-folded rows from the output")
    stage2 = parser.add_argument_group("stage 2: optional full-coverage LLM rerank")
    stage2.add_argument("--llm-rerank", action="store_true", help="Enable stage 2; implies stage 1 ordering")
    stage2.add_argument("--llm-model", default=os.environ.get("OPENAI_MODEL", ""))
    stage2.add_argument("--llm-batch-size", type=positive_int, default=DEFAULT_LLM_BATCH_SIZE)
    stage2.add_argument("--llm-max-items", type=nonnegative_int, default=0, help="Cap for debugging; 0 = evaluate ALL leads")
    stage2.add_argument("--llm-cache", help="Incremental cache file shared across runs")
    stage2.add_argument("--llm-timeout", type=positive_float, default=DEFAULT_LLM_TIMEOUT)
    stage2.add_argument("--llm-base-url", default=os.environ.get("OPENAI_BASE_URL", DEFAULT_LLM_BASE_URL))
    stage2.add_argument("--llm-api-key", default="")
    return parser


def load_ledger_items(args: argparse.Namespace) -> list[dict[str, Any]]:
    root = Path(args.root).resolve() if args.root else ROOT
    if args.ledger:
        payload = json.loads(Path(args.ledger).read_text(encoding="utf-8"))
        items = payload["items"]
    else:
        if str(root / "scripts") not in sys.path:
            sys.path.insert(0, str(root / "scripts"))
        from build_defect_ledger import build_ledger  # noqa: PLC0415

        items = build_ledger(root, include_source_proofs=True)["items"]
    if args.department:
        items = [i for i in items if i["department"] == args.department]
    return items


def prioritize_items(
    items: list[dict[str, Any]], args: argparse.Namespace, registry: NoiseRegistry | None = None
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Standalone pipeline: annotate + rank (+ optional rerank) over ledger items."""
    registry = registry if registry is not None else load_noise_registry(
        Path(args.root).resolve() if args.root else ROOT)
    llm = None
    if args.llm_rerank:
        llm = LlmReranker(
            model=args.llm_model,
            api_key=args.llm_api_key,
            base_url=args.llm_base_url,
            batch_size=args.llm_batch_size,
            max_items=args.llm_max_items,
            cache_path=args.llm_cache,
            timeout=args.llm_timeout,
        )
    prioritizer = ReviewPrioritizer(registry=registry, llm=llm)
    annotations = prioritizer.annotate(items)
    rows = []
    for item in items:
        row = {
            "id": item["id"],
            "department": item["department"],
            "queue": "review",
            "title": item.get("title_zh", ""),
            "citation": item.get("citation_zh", ""),
            "topic": item.get("topic_class", ""),
            "priority": item.get("priority", ""),
            "proof": bool(item.get("has_lean_proof")),
        }
        prioritizer.attach_row(row, annotations[item["id"]])
        rows.append(row)
    meta: dict[str, Any] = {"mode": "deterministic", "degraded": False, "llm": None}
    if args.llm_rerank:
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})
    rows.sort(key=prioritizer.row_sort_key)
    return rows, meta


def main(argv: list[str] | None = None) -> int:
    if not sys.stdout.isatty() and hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.llm_rerank and args.ledger and args.llm_cache:
        cache, ledger = Path(args.llm_cache), Path(args.ledger)
        if cache.resolve() == ledger.resolve() or (cache.exists() and ledger.exists() and cache.samefile(ledger)):
            parser.error("--llm-cache must be separate from the input --ledger")
    root = Path(args.root).resolve() if args.root else ROOT
    registry = load_noise_registry(root)
    items = load_ledger_items(args)
    rows, meta = prioritize_items(items, args, registry=registry)
    shown = [r for r in rows if not (args.no_noise and r.get("noise"))]
    listed = shown[: args.top or None]
    noise_count = sum(1 for r in rows if r.get("noise"))
    registry_desc = registry.describe()
    if args.json:
        print(json.dumps({"prioritization": {**meta, "noise_folded": noise_count, "registry": registry_desc},
                          "total": len(rows), "items": listed}, ensure_ascii=False))
        return 0
    status = meta.get("llm", {}) or {}
    print(f"待复核线索优先级 · 共 {len(rows)} 条（降噪折叠 {noise_count} 条，不删除） · 列出 {len(listed)} 条")
    print(f"注册表 {registry_desc} · 排序模式 {meta['mode']}"
          + (f" · LLM {status.get('status')}（评估 {status.get('evaluated_fresh', 0)}，缓存 {status.get('cache_hits', 0)}，回退 {status.get('fallback_items', 0)}）" if status else ""))
    print("降噪与排序仅为分流辅助，不构成法律定性，不写入任何人工裁断字段。")
    for row in listed:
        flag = "【降噪折叠】" if row.get("noise") else ""
        print(f"\n{flag}{row['department']} · {row['citation']} · {row['id']}")
        print(f"待核主张　{row['title']}")
        tier_label = SOURCE_TIER_LABELS.get(row.get("source_tier"))
        level = f" · {tier_label}" if tier_label else ""
        final = row.get("final_score")
        final_txt = f"综合分 {final:.1f} · " if isinstance(final, (int, float)) else ""
        print(f"{final_txt}排序分 {row['score']}{level} · {row['rank_reason']}")
        if row.get("noise"):
            print(f"降噪标注　{row['noise_reason']}")
        line = llm_score_line(row.get("llm_rerank"))
        if line:
            print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
