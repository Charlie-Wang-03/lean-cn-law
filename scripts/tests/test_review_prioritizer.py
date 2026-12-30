"""Tests for the two-stage review prioritizer (tracking #3060).

Stage 1 must be deterministic, offline, and purely objective; stage 2 must cover
ALL leads in batches, cache incrementally, degrade gracefully, and never touch
human adjudication fields. The legacy expert-brief behavior must stay intact
when no prioritizer is requested.
"""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import export_expert_brief as brief_mod  # noqa: E402
import review_prioritizer as rp  # noqa: E402


def ledger_item(key, *, law="劳动合同法", topic="arithmetic_or_penalty_inversion",
                priority="high", proof=False, counterexample="", articles=(),
                channels=("national_semantic_300",), bucket="candidate_to_review",
                title="待核问题", summary="摘要", citation="《劳动合同法》第1条", **kw):
    channels = list(channels)
    return {**dict(
        id=f"national_semantic_300:{key}", primary_id=key, review_bucket=bucket,
        law=law, articles=list(articles), citation_zh=citation, department="社会法",
        topic_class=topic, topic_label_zh="示例专题", priority=priority,
        title_zh=title, summary_zh=summary, counterexample_zh=counterexample,
        quote="原文引用", has_lean_proof=proof, lean_files=[], lean_theorems=[],
        source_channels=channels,
    ), **kw}


def brief_row(item):
    return brief_mod.candidate(item, None)


def make_rows(items):
    return [brief_row(i) for i in items]


def data(*rows):
    return dict(edition="a" * 40, groups=[list(rows)])


def signal(key, slug):
    return dict(id=f"national_semantic_300:{key}", slug=slug, status="示例", as_of="2026-01-01",
                limits="仅示例", record="https://example.org/")


def registry_with(**overrides):
    registry = rp.NoiseRegistry()
    registry._add_law("合同法", "中华人民共和国合同法", {
        "kind": "subject_law_repealed", "law_full": "中华人民共和国合同法",
        "repealed_on": "2021-01-01", "repealed_by": "《中华人民共和国民法典》第1260条"})
    registry._add_interpretation("最高人民法院关于旧解释若干问题的规定", {
        "kind": "subject_interpretation_repealed", "repealed_on": "2023-09-01",
        "repealed_by": "《新解释》第29条", "ji_status": "repealed"})
    for key, value in overrides.items():
        setattr(registry, key, value)
    return registry


class FakeTransport:
    """Scripted OpenAI-compatible transport for offline stage-2 tests."""

    def __init__(self, reply=None, fail_times=0, error=TimeoutError("net down")):
        self.calls = []
        self.reply = reply
        self.fail_times = fail_times
        self.error = error

    def __call__(self, url, payload, api_key, timeout):
        self.calls.append(payload)
        if self.fail_times > 0:
            self.fail_times -= 1
            raise self.error
        batch = json.loads(payload["messages"][1]["content"].split("：\n", 1)[1])
        content = self.reply(batch) if self.reply else json.dumps({"items": [
            make_entry(row, index=i) for i, row in enumerate(batch)]}, ensure_ascii=False)
        return {"choices": [{"message": {"content": content}}]}


def make_entry(row, index=0, **overrides):
    """Schema-valid v2 stage-2 entry whose evidence quote is this item's own citation."""
    entry = {
        "item_id": row["item_id"],
        "verifiability_score": 20 + (index % 3) * 5,
        "impact_score": 25 + (index % 4) * 3,
        "specificity_score": 10 + (index % 2) * 5,
        "evidence_quote": row.get("law_articles", ""),
        "one_line_reason": f"理由 {row['item_id']}",
        "focus_question": "焦点",
    }
    entry.update(overrides)
    return entry


def stage2_prioritizer(items, llm):
    prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=llm)
    annotations = prioritizer.annotate(items)
    rows = make_rows(items)
    for row, item in zip(rows, items):
        prioritizer.attach_row(row, annotations[item["id"]])
    return prioritizer, rows


class NoiseAnnotationTests(unittest.TestCase):
    def test_repealed_law_is_annotated_with_evidence(self):
        registry = registry_with()
        reasons = rp.annotate_item(ledger_item("a", law="合同法", law_full=None), registry)
        self.assertEqual([r["kind"] for r in reasons], ["subject_law_repealed"])
        text = rp._noise_reason_text(reasons[0]["kind"], reasons[0])
        self.assertIn("2021-01-01", text)
        self.assertIn("民法典", text)

    def test_full_title_and_bracket_variants_match(self):
        registry = registry_with()
        for title in ("中华人民共和国合同法", "《合同法》", "中华人民共和国《合同法》 "):
            reasons = rp.annotate_item(ledger_item("a", law=title), registry)
            self.assertTrue(reasons, title)

    def test_substring_law_names_do_not_match(self):
        registry = registry_with()
        self.assertEqual(rp.annotate_item(ledger_item("a", law="劳动合同法"), registry), [])
        self.assertEqual(rp.annotate_item(ledger_item("a", law="保险法"), registry), [])

    def test_repealed_interpretation_and_offence_signals(self):
        registry = registry_with()
        ji = ledger_item("b", law="《最高人民法院关于旧解释若干问题的规定》")
        self.assertEqual(rp.annotate_item(ji, registry)[0]["kind"], "subject_interpretation_repealed")
        offence = ledger_item("c", law="刑法",
                              title="最高人民检察院关于构成嫖宿幼女罪主观上是否需要具备明知要件的解释")
        self.assertEqual(rp.annotate_item(offence, registry)[0]["kind"], "subject_offence_repealed")

    def test_human_adjudicated_buckets_fold(self):
        registry = rp.NoiseRegistry()
        confirmed = rp.annotate_item(ledger_item("d", bucket="confirmed"), registry)
        dismissed = rp.annotate_item(ledger_item("e", bucket="resolved_false_positive"), registry)
        self.assertEqual(confirmed[0]["kind"], "already_confirmed")
        self.assertEqual(dismissed[0]["kind"], "already_resolved_false_positive")

    def test_clean_item_stays_clean(self):
        self.assertEqual(rp.annotate_item(ledger_item("f"), registry_with()), [])


class Stage1RankingTests(unittest.TestCase):
    def test_score_components_are_objective_and_reason_readable(self):
        plain = ledger_item("a")
        score, reason = rp.score_item(plain)
        self.assertEqual(score, 3 + 1)  # topic weight + priority=high
        self.assertIn("高优先级线索", reason)
        rich = ledger_item("b", counterexample="算例：…", proof=True, articles=[92],
                           channels=("c1", "c2", "c3"))
        score, reason = rp.score_item(rich)
        self.assertEqual(score, 3 + 2 + 2 + 1 + 1 + 1)  # topic + counterexample + 3 channels + proof + articles + high
        for tag in ("多引擎交叉命中3路", "附具体反例", "有Lean证明记录", "条文定位明确"):
            self.assertIn(tag, reason)

    def test_practice_alert_adds_weight(self):
        base, _ = rp.score_item(ledger_item("a"))
        alert, reason = rp.score_item(ledger_item("a"), practice_alert=True)
        self.assertEqual(alert, base + 3)
        self.assertIn("实务初筛风险在案", reason)

    def test_order_is_stable_and_independent_of_input_order(self):
        items = [ledger_item(k, counterexample=f"c{index}") for index, k in enumerate("abcde")]
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        annotations = prioritizer.annotate(items)
        orders = []
        for permutation in (items, list(reversed(items)), items[2:] + items[:2]):
            rows = make_rows(permutation)
            for row, item in zip(rows, permutation):
                prioritizer.attach_row(row, annotations[item["id"]])
            rows.sort(key=prioritizer.row_sort_key)
            orders.append([row["id"] for row in rows])
        self.assertEqual(orders[0], orders[1])
        self.assertEqual(orders[0], orders[2])

    def test_noise_is_folded_last_without_deletion(self):
        registry = registry_with()
        items = [ledger_item("clean", counterexample="c", articles=[1]),
                 ledger_item("noise", law="合同法")]
        prioritizer = rp.ReviewPrioritizer(registry=registry)
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        rows.sort(key=prioritizer.row_sort_key)
        self.assertFalse(rows[0]["noise"])
        self.assertTrue(rows[1]["noise"])
        self.assertIn("2021-01-01", rows[1]["noise_reason"])

    def test_fixed_id_breaks_ties(self):
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        items = [ledger_item(k) for k in ("b", "a", "c")]
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("a", "b", "c")])

    def test_source_tier_breaks_same_score_ties(self):
        """owner 拍板「先改1」：同分时全国人大法律 > 行政法规 > 司法解释 > 其他。"""
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        items = [
            ledger_item("ji1", channels=("ji_static_audit",)),
            ledger_item("adm1", channels=("admin_regs_z3",)),
            ledger_item("nat_mix", priority="standard",
                        channels=("national_semantic_300", "admin_regs_z3")),  # 交叉命中+1 恰抵掉 priority，与其余同分
            ledger_item("nat0", channels=("core_deep_audit",)),
            ledger_item("unk1", channels=("future_channel",)),
        ]
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        tiers = {row["id"]: row["source_tier"] for row in rows}
        self.assertEqual(tiers, {
            "national_semantic_300:ji1": 3,
            "national_semantic_300:adm1": 2,
            "national_semantic_300:nat_mix": 1,  # 多通道就高不就低
            "national_semantic_300:nat0": 1,
            "national_semantic_300:unk1": 4,
        })
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("nat0", "nat_mix", "adm1", "ji1", "unk1")])
        # 同一条目在乱序输入下结果不变
        rows.reverse()
        rows.sort(key=prioritizer.row_sort_key)
        self.assertEqual([row["id"] for row in rows],
                         [f"national_semantic_300:{k}" for k in ("nat0", "nat_mix", "adm1", "ji1", "unk1")])


class Stage2MockLlmTests(unittest.TestCase):
    def test_cache_revalidates_each_entry_and_preserves_valid_peers(self):
        items = self._items(2)
        items[1]["citation_zh"] = "《另一部法律》第六十条"
        by_id = {item["id"]: item for item in items}
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"

            def run():
                transport = FakeTransport()
                p, rows = stage2_prioritizer(items, rp.LlmReranker(
                    model="mock", api_key="k", cache_path=cache, transport=transport, retry_delay=0))
                meta = p.rerank(rows, by_id)["llm"]
                return meta, rows, transport.calls

            run()
            saved = cache.read_text(encoding="utf-8")
            for change in ({"evidence_quote": items[1]["citation_zh"]}, {"llm_score": 999},
                           {"impact_score": False}, {"specificity_score": 26}, {"focus_question": ""}, None):
                with self.subTest(change=change):
                    payload = json.loads(saved)
                    entries = payload["entries"]
                    key = next(k for k, v in entries.items()
                               if v["entry"]["evidence_quote"] == items[0]["citation_zh"])
                    if change is None:
                        entries[key] = ["corrupt"]
                    else:
                        entries[key]["entry"].update(change)
                    cache.write_text(json.dumps(payload), encoding="utf-8")
                    meta, rows, calls = run()
                    self.assertEqual((meta["cache_hits"], meta["evaluated_fresh"], len(calls)), (1, 1, 1))
                    self.assertEqual([r["llm_rerank"]["status"] for r in rows], ["ok", "cached"])
                    self.assertLessEqual(rows[0]["llm_rerank"]["llm_score"], 100)
                    self.assertEqual(rows[0]["llm_rerank"]["evidence_quote"], items[0]["citation_zh"])

    def test_unrelated_files_and_adjacent_temporary_files_are_preserved(self):
        items = self._items(1)
        with tempfile.TemporaryDirectory() as td:
            for index, content in enumerate(("null", "[]", "invalid", json.dumps({"items": items}), None)):
                with self.subTest(index=index):
                    path = Path(td) / f"{index}.json"
                    adjacent = path.with_suffix(".json.tmp")
                    adjacent.write_text("keep", encoding="utf-8")
                    if content is not None:
                        path.write_text(content, encoding="utf-8")
                    p, rows = stage2_prioritizer(items, rp.LlmReranker(
                        model="mock", api_key="k", cache_path=path, transport=FakeTransport(), retry_delay=0))
                    meta = p.rerank(rows, {i["id"]: i for i in items})["llm"]
                    self.assertEqual(meta["evaluated_fresh"], 1)
                    if content is not None:
                        self.assertEqual(path.read_text(encoding="utf-8"), content)
                        self.assertTrue(meta["errors"])
                    else:
                        self.assertTrue(json.loads(path.read_text(encoding="utf-8"))["entries"])
                    self.assertEqual(adjacent.read_text(encoding="utf-8"), "keep")

    def test_reused_rows_drop_old_scores_on_timeout_truncation_and_disable(self):
        items = self._items(2)
        by_id = {item["id"]: item for item in items}
        transport = FakeTransport()
        llm = rp.LlmReranker(model="mock", api_key="k", transport=transport, retry_delay=0)
        p, rows = stage2_prioritizer(items, llm)
        p.rerank(rows, by_id)
        self.assertEqual([r["llm_rerank"]["status"] for r in rows], ["ok", "ok"])
        items[0]["title_zh"] = "修订后的线索"
        transport.fail_times = 2
        llm.max_items = 1
        meta = p.rerank(rows, by_id)["llm"]
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 1)
        self.assertEqual(rows[0]["llm_rerank"]["status"], "fallback")
        self.assertNotIn("llm_rerank", rows[1])
        for row in rows:
            self.assertEqual(row["final_score"], rp.stage1_normalized(row["score"]))
        p.rerank(rows, by_id)
        self.assertEqual(rows[0]["llm_rerank"]["status"], "ok")
        llm.disabled_reason = "disabled"
        p.rerank(rows, by_id)
        self.assertNotIn("llm_rerank", rows[0])
        self.assertEqual(rows[0]["final_score"], rp.stage1_normalized(rows[0]["score"]))

    def _items(self, count=45):
        return [ledger_item(f"k{index:03d}", counterexample=f"c{index}",
                            articles=[index + 1]) for index in range(count)]

    def test_full_coverage_batching_never_truncates(self):
        items = self._items(45)
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=20, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(meta["requested"], 45)
        self.assertEqual([len(json.loads(c["messages"][1]["content"].split("：\n", 1)[1]))
                          for c in transport.calls], [20, 20, 5])
        self.assertEqual(meta["evaluated_fresh"], 45)
        self.assertEqual(meta["fallback_items"], 0)
        self.assertEqual(meta["suspect_mismatch"], 0)
        self.assertTrue(all(isinstance(row.get("llm_rerank"), dict)
                            and row["llm_rerank"]["status"] == "ok" for row in rows))
        clean = [row for row in sorted(rows, key=prioritizer.row_sort_key) if not row["noise"]]
        finals = [row["final_score"] for row in clean]
        self.assertEqual(finals, sorted(finals, reverse=True))
        for row in clean:
            llm = row["llm_rerank"]
            self.assertEqual(
                llm["llm_score"],
                llm["verifiability_score"] + llm["impact_score"] + llm["specificity_score"])
            self.assertAlmostEqual(
                row["final_score"],
                rp.LLM_WEIGHT * llm["llm_score"] + rp.STAGE1_WEIGHT * rp.stage1_normalized(row["score"]),
                places=9)

    def test_cached_rows_keep_llm_score_in_sorting(self):
        """cached 条目必须保留 LLM 子分与 llm_score：全缓存轮与增量轮顺序均与首轮一致。"""
        items = self._items(6)

        def reply(batch):
            entries = []
            for row in batch:
                h = sum(ord(c) for c in row["item_id"])  # per-id deterministic
                entries.append(make_entry(
                    row, verifiability_score=10 + h % 20, impact_score=15 + h % 25,
                    specificity_score=5 + h % 15))
            return json.dumps({"items": entries}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=reply)
            prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=6, cache_path=cache,
                transport=transport, retry_delay=0))
            annotations = prioritizer.annotate(items)

            def build_rows(source):
                anns = prioritizer.annotate(source)
                rows = make_rows(source)
                for row, item in zip(rows, source):
                    prioritizer.attach_row(row, anns[item["id"]])
                return rows

            rows = build_rows(items)
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            scores_by_id = {r["id"]: r["llm_rerank"]["llm_score"] for r in rows}
            self.assertNotEqual(len(set(scores_by_id.values())), 1)  # mock scores actually vary
            first_order = [r["id"] for r in sorted(rows, key=prioritizer.row_sort_key)]
            finals_by_id = {r["id"]: r["final_score"] for r in rows}
            self.assertEqual(
                [finals_by_id[r["id"]] for r in sorted(rows, key=prioritizer.row_sort_key)],
                sorted(finals_by_id.values(), reverse=True))

            # 全缓存轮：cached 条目保留子分与 llm_score，顺序与首轮一致
            rows2 = build_rows(items)
            meta2 = prioritizer.rerank(rows2, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta2["cache_hits"], 6)
            rows2_sorted = sorted(rows2, key=prioritizer.row_sort_key)
            self.assertTrue(all(r["llm_rerank"]["status"] == "cached" for r in rows2_sorted))
            self.assertEqual([r["id"] for r in rows2_sorted], first_order)
            self.assertEqual({r["id"]: r["llm_rerank"]["llm_score"] for r in rows2_sorted}, scores_by_id)
            self.assertEqual({r["id"]: r["final_score"] for r in rows2_sorted}, finals_by_id)

            # 增量轮：1 条 fresh ok + 5 条 cached，混合状态顺序仍与首轮一致
            changed = json.loads(json.dumps(items))
            changed[2]["title_zh"] = "内容已变化的主张"
            transport2 = FakeTransport(reply=reply)
            prioritizer3 = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=6, cache_path=cache,
                transport=transport2, retry_delay=0))
            rows3 = build_rows(changed)
            meta3 = prioritizer3.rerank(rows3, {i["id"]: i for i in changed})["llm"]
            self.assertEqual((meta3["cache_hits"], meta3["evaluated_fresh"]), (5, 1))
            rows3_sorted = sorted(rows3, key=prioritizer.row_sort_key)
            self.assertEqual([r["id"] for r in rows3_sorted], first_order)
            statuses = {r["llm_rerank"]["status"] for r in rows3_sorted}
            self.assertEqual(statuses, {"ok", "cached"})
            self.assertEqual({r["id"]: r["final_score"] for r in rows3_sorted}, finals_by_id)

    def test_max_items_caps_only_for_debugging(self):
        items = self._items(10)
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=4, max_items=6,
            transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(meta["requested"], 6)
        self.assertEqual(len(transport.calls), 2)

    def test_incremental_cache_hits_skip_network(self):
        items = self._items(8)
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=3, cache_path=cache,
                transport=transport, retry_delay=0))
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            self.assertTrue(cache.is_file())
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(saved["prompt_version"], rp.PROMPT_VERSION)
            fresh_rows = make_rows(items)
            prioritizer.rerank(fresh_rows, {i["id"]: i for i in items})
            self.assertEqual(len(transport.calls), 3)  # unchanged: no new network calls
            self.assertTrue(all(row["llm_rerank"]["status"] == "cached" for row in fresh_rows))
            # mutating one item re-evaluates exactly that one
            changed = json.loads(json.dumps(items))
            changed[5]["title_zh"] = "内容已变化的主张"
            transport2 = FakeTransport()
            prioritizer2 = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
                model="mock", api_key="k", batch_size=3, cache_path=cache,
                transport=transport2, retry_delay=0))
            rows3 = make_rows(changed)
            for row, item in zip(rows3, changed):
                prioritizer2.attach_row(row, prioritizer2.annotate([item])[item["id"]])
            meta = prioritizer2.rerank(rows3, {i["id"]: i for i in changed})["llm"]
            self.assertEqual(meta["cache_hits"], 7)
            self.assertEqual(meta["evaluated_fresh"], 1)

    def test_cache_is_isolated_per_model(self):
        items = self._items(2)
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="model-a", api_key="k", batch_size=2, cache_path=cache,
                transport=transport, retry_delay=0))
            prioritizer.rerank(rows, {i["id"]: i for i in items})
            transport2 = FakeTransport()
            prioritizer_b, rows_b = stage2_prioritizer(items, rp.LlmReranker(
                model="model-b", api_key="k", batch_size=2, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta = prioritizer_b.rerank(rows_b, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 2)

    def test_invalid_json_degrades_to_stage1_without_crash(self):
        items = self._items(4)
        transport = FakeTransport(reply=lambda batch: "这不是 JSON")
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        fallback_order = sorted(rows, key=prioritizer.row_sort_key)
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 4)
        self.assertTrue(all(row["llm_rerank"]["status"] == "fallback" for row in rows))
        self.assertEqual(sorted(rows, key=prioritizer.row_sort_key), fallback_order)

    def test_network_failure_degrades_after_retry(self):
        items = self._items(2)
        transport = FakeTransport(fail_times=2)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(len(transport.calls), 2)  # one retry, then give up
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 2)

    @patch.dict(os.environ, OPENAI_API_KEY="", OPENAI_MODEL="")
    def test_missing_credentials_skip_stage2_silently(self):
        items = self._items(2)
        for kwargs in ({"model": "mock", "api_key": ""}, {"model": "", "api_key": "k"}):
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                batch_size=2, transport=transport, retry_delay=0, **kwargs))
            meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta["status"], "skipped_missing_credentials")
            self.assertEqual(transport.calls, [])
            self.assertEqual([row for row in rows if "llm_rerank" in row], [])

    def test_partial_response_marks_only_missing_lead(self):
        items = self._items(2)
        def reply(batch):
            first = json.loads(json.dumps(batch))[0]
            return json.dumps({"items": [make_entry(first, impact_score=30)]}, ensure_ascii=False)
        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        statuses = sorted(row["llm_rerank"]["status"] for row in rows)
        self.assertEqual(statuses, ["missing_from_response", "ok"])
        self.assertEqual(meta["evaluated_fresh"], 1)
        self.assertEqual(meta["fallback_items"], 1)
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["status"], "degraded_partial_response")

    def test_schema_violation_fails_the_batch(self):
        items = self._items(2)
        def reply(batch):
            return json.dumps({"items": [
                make_entry(batch[0], verifiability_score=40)]}, ensure_ascii=False)
        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertTrue(meta["degraded"])
        self.assertEqual(meta["fallback_items"], 2)

    def test_stray_ids_are_ignored_but_valid_entries_kept(self):
        content = json.dumps({"items": [
            {"item_id": "ghost:id", "verifiability_score": 99},
            {"item_id": "national_semantic_300:a", "verifiability_score": 21,
             "impact_score": 18, "specificity_score": 13,
             "evidence_quote": "劳动合同法第1条", "one_line_reason": "理由",
             "focus_question": "焦点"},
        ]}, ensure_ascii=False)
        parsed = rp.LlmReranker.parse_response(
            content, {"national_semantic_300:a", "national_semantic_300:b"})
        self.assertEqual(set(parsed), {"national_semantic_300:a"})
        self.assertEqual(parsed["national_semantic_300:a"]["llm_score"], 52)
        fenced = rp.LlmReranker.parse_response(
            "```json\n" + content + "\n```", {"national_semantic_300:a"})
        self.assertEqual(fenced["national_semantic_300:a"]["impact_score"], 18)

    def test_subscore_ranges_and_sum_are_validated(self):
        expected = {"national_semantic_300:a"}

        def content(**overrides):
            entry = {"item_id": "national_semantic_300:a", "verifiability_score": 35,
                     "impact_score": 40, "specificity_score": 25,
                     "evidence_quote": "劳动合同法第1条", "one_line_reason": "理由",
                     "focus_question": "焦点"}
            entry.update(overrides)
            return json.dumps({"items": [entry]}, ensure_ascii=False)

        parsed = rp.LlmReranker.parse_response(content(), expected)
        self.assertEqual(parsed["national_semantic_300:a"]["llm_score"], 100)
        for bad in (
            dict(verifiability_score=36), dict(verifiability_score=-1),
            dict(verifiability_score=2.5), dict(verifiability_score="10"),
            dict(verifiability_score=True), dict(impact_score=41),
            dict(specificity_score=26), dict(specificity_score=-1),
            dict(one_line_reason=""), dict(evidence_quote=""),
            dict(focus_question=""), dict(focus_question="   "),
            dict(focus_question=None), dict(focus_question=123),
        ):
            with self.assertRaises(ValueError, msg=str(bad)):
                rp.LlmReranker.parse_response(content(**bad), expected)
        missing_focus = {"item_id": "national_semantic_300:a", "verifiability_score": 35,
                         "impact_score": 40, "specificity_score": 25,
                         "evidence_quote": "劳动合同法第1条", "one_line_reason": "理由"}
        with self.assertRaises(ValueError):
            rp.LlmReranker.parse_response(
                json.dumps({"items": [missing_focus]}, ensure_ascii=False), expected)

    def test_evidence_quote_is_cleaned_and_length_checked(self):
        digest = {"claim": "劳动者解除合同，应当提前三十日书面通知用人单位"}
        self.assertTrue(rp.evidence_quote_matches("劳动者 解除合同，应当提前三十日", digest))
        self.assertFalse(rp.evidence_quote_matches("短引文", {"claim": "短引文"}))
        self.assertFalse(rp.evidence_quote_matches("", digest))
        self.assertFalse(rp.evidence_quote_matches("合同中不存在的另一句话", digest))

    def test_numeric_boundaries_are_checked_at_each_occurrence(self):
        for text, clipped in [
            ("《示例办法》第1、2条规定", "《示例办法》第12条规定"),
            ("应当支付1.5万元罚款及利息", ".5万元罚款及利息"),
            ("应当支付1,500元罚款及利息", "500元罚款及利息"),
            ("违法所得金额<=5000元以上的情形", "=5000元以上的情形"),
        ]:
            with self.subTest(clipped=clipped):
                self.assertFalse(rp.evidence_quote_matches(clipped, {"claim": text}))
                self.assertTrue(rp.evidence_quote_matches(text, {"claim": text}))
        self.assertTrue(rp.evidence_quote_matches(
            "500元罚款及利息", {"claim": "甲缴1,500元罚款及利息，乙缴500元罚款及利息"}))

    def test_numeric_quote_changes_fail_on_fresh_responses_and_legacy_cache(self):
        cases = [
            ("应当支付1.5万元罚款", "应当支付15万元罚款", False),
            ("违法所得金额<5000元", "违法所得金额>5000元", False),
            ("应当支付1.5万元罚款", "应当支付25万元罚款", False),
            ("应当支付1.5万元罚款", "应当支付1.5万元罚款", True),
            ("逾期未改正，应当支付罚款", "逾期未改正应当支付罚款", True),
            ("调节比例为-10个百分点", "调节比例为+10个百分点", False),
            ("罚款上限为5000元", "罚款上限为500", False),
            ("应当支付1.5万元罚款及利息", "5万元罚款及利息", False),
        ]
        items = [ledger_item(str(i), title=title) for i, (title, _, _) in enumerate(cases)]
        by_id = {item["id"]: item for item in items}
        quotes = {item["id"]: case[1] for item, case in zip(items, cases)}

        def reply(batch):
            return json.dumps({"items": [make_entry(d, evidence_quote=quotes[d["item_id"]]) for d in batch]})

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            for legacy in (False, True):
                llm = rp.LlmReranker(model="mock", api_key="k", cache_path=cache,
                                     transport=FakeTransport(reply), retry_delay=0)
                p, rows = stage2_prioritizer(items, llm)
                if legacy:
                    # Simulate a v3 cache written when punctuation erased decimal points and signs.
                    old = json.loads(cache.read_text(encoding="utf-8"))
                    for row, item in zip(rows, items):
                        digest = llm.item_digest(item, row)
                        key = llm.cache_key(item["id"], rp.canonical(digest))
                        entry = make_entry(digest, evidence_quote=quotes[item["id"]])
                        entry.pop("item_id")
                        entry["llm_score"] = 55
                        old["entries"][key] = {"entry": entry, "status": "ok"}
                    cache.write_text(json.dumps(old), encoding="utf-8")
                    p.llm = rp.LlmReranker(model="mock", api_key="k", cache_path=cache,
                                           transport=FakeTransport(reply), retry_delay=0)
                meta = p.rerank(rows, by_id)["llm"]
                self.assertEqual(meta["cache_hits"], 2 if legacy else 0)
                self.assertEqual(meta["fallback_items"], len(cases) - 2)
                for row, (_, quote, valid) in zip(rows, cases):
                    with self.subTest(legacy=legacy, quote=quote):
                        expected = ("cached" if legacy else "ok") if valid else "suspect_mismatch"
                        self.assertEqual(row["llm_rerank"]["status"], expected)
                        if not valid:
                            self.assertEqual(row["final_score"], rp.stage1_normalized(row["score"]))
                self.assertEqual(len(json.loads(cache.read_text(encoding="utf-8"))["entries"]), 2)

    def test_suspect_evidence_quote_is_not_cached_and_falls_back(self):
        items = [
            ledger_item("x", counterexample="临界点一万元两分支均未覆盖的反例文本",
                        citation="《示例法》第10条"),
            ledger_item("y", counterexample="完全不同的另一条反例文本", citation="《示例法》第20条"),
        ]
        y_own_quote = "完全不同的另一条反例文本"

        def reply(batch):
            entries = []
            for row in batch:
                # 同一段短引：来自 x 的材料？不 —— 只来自 y 的反例文本，
                # 因此 x 命中不了自己的材料（串扰），y 命中自己的材料（正常）。
                entries.append(make_entry(row, evidence_quote=y_own_quote, impact_score=30,
                                          verifiability_score=20, specificity_score=10))
            return json.dumps({"items": entries}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=reply)
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
            by_id = {row["id"].split(":")[-1]: row for row in rows}
            self.assertEqual(by_id["x"]["llm_rerank"]["status"], "suspect_mismatch")
            self.assertEqual(by_id["y"]["llm_rerank"]["status"], "ok")
            self.assertTrue(meta["degraded"])
            self.assertEqual(meta["status"], "degraded_suspect_mismatch")
            self.assertEqual(meta["suspect_mismatch"], 1)
            self.assertEqual(meta["evaluated_fresh"], 1)
            self.assertEqual(meta["fallback_items"], 1)
            # 串扰条目不写缓存：缓存里只有 y 一条；x 回退阶段1 分
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(len(saved["entries"]), 1)
            self.assertEqual(by_id["x"]["final_score"], rp.stage1_normalized(by_id["x"]["score"]))
            self.assertAlmostEqual(
                by_id["y"]["final_score"],
                rp.LLM_WEIGHT * 60 + rp.STAGE1_WEIGHT * rp.stage1_normalized(by_id["y"]["score"]),
                places=9)

            # 重跑：x 不在缓存里，会被重新发送；y 命中缓存
            transport2 = FakeTransport()
            prioritizer2, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta2 = prioritizer2.rerank(rows2, {i["id"]: i for i in items})["llm"]
            sent = [row["item_id"] for call in transport2.calls
                    for row in json.loads(call["messages"][1]["content"].split("：\n", 1)[1])]
            self.assertEqual(sent, ["national_semantic_300:x"])
            self.assertEqual(meta2["cache_hits"], 1)


class QuoteVerificationTests(unittest.TestCase):
    REVIEWER_CASES = (
        ("amount10x", "应当支付1.5万元罚款", "应当支付15万元罚款", False),
        ("direction", "违法所得金额<5000元", "违法所得金额>5000元", False),
        ("unrelated", "应当支付1.5万元罚款", "应当支付25万元罚款", False),
        ("exact", "应当支付1.5万元罚款", "应当支付1.5万元罚款", True),
        ("no_comma", "应当支付1.5万元，罚款", "应当支付1.5万元罚款", True),
    )
    HARDENING_CASES = (
        ("leading_decimal", "应当支付.5万元罚款", "应当支付5万元罚款"),
        ("spaced_sign", "余额为- 5000元人民币", "5000元人民币"),
        ("spaced_percent", "适用税率为15 %", "适用税率为15"),
        ("ratio_operator", "应当按1/2支付罚款", "应当按1×2支付罚款"),
    )

    def test_quote_matching_preserves_numeric_meaning_and_tolerates_typography(self):
        cases = (
            ("应当支付1.5万元罚款", "应当支付15万元罚款", False),
            ("违法所得金额<5000元", "违法所得金额>5000元", False),
            ("应当支付1.5万元罚款", "应当支付25万元罚款", False),
            ("应当支付1.5万元罚款", "应当支付1.5万元罚款", True),
            ("应当支付1.5万元，罚款", "应当支付1.5万元罚款", True),
            # 数字边界：不得从 15 万/1.5 万/15% 中截取 5 万或 5%。
            ("违法所得金额15万元", "违法所得金额5万元", False),
            ("违法所得金额1.5万元", "违法所得金额5万元", False),
            ("违法所得金额15%以上", "违法所得金额5%以上", False),
            ("违法所得金额第15条", "违法所得金额第5条", False),
            ("违法所得金额1.5万元", "违法所得金额1.5万元", True),
            # 正负号、百分号与比较符必须保留。
            ("违法所得金额-5000元", "违法所得金额5000元", False),
            ("违法所得金额-5000元", "违法所得金额-5000元", True),
            ("违法所得金额+5000元", "违法所得金额5000元", False),
            ("违法所得金额5%以上", "违法所得金额5以上", False),
            ("违法所得金额5%以上", "违法所得金额5%以上", True),
            ("违法所得金额≥5万元", "违法所得金额>5万元", False),
            ("违法所得金额≥5万元", "违法所得金额≥5万元", True),
            ("违法所得金额<=5000元", "违法所得金额<5000元", False),
            # 省略整数部分的小数、带空白符号/百分号、数学运算符不可当排版标点。
            ("应当支付.5万元罚款", "应当支付5万元罚款", False),
            ("应当支付.5万元罚款及利息", "5万元罚款及利息", False),
            ("应当支付.25万元罚款及利息", "25万元罚款及利息", False),
            ("应当支付.5万元罚款", "应当支付.5万元罚款", True),
            ("余额为- 5000元人民币", "5000元人民币", False),
            ("余额为- 5000元人民币", "余额为- 5000元人民币", True),
            ("余额为- 5000元人民币", "余额为-5000元人民币", True),
            ("适用税率为15 %", "适用税率为15", False),
            ("适用税率为15 %", "适用税率为15%", True),
            ("适用税率为15 %", "适用税率为15 %", True),
            ("应当按1/2支付罚款", "应当按1×2支付罚款", False),
            ("应当按1/2支付罚款", "应当按1*2支付罚款", False),
            ("应当按1/2支付罚款", "应当按1/2支付罚款", True),
            # 书名号与普通中文逗号属于允许的排版差异。
            ("依据《中华人民共和国民事诉讼法》第268条", "民事诉讼法第268条", True),
            ("依据中华人民共和国民事诉讼法第268条", "民事诉讼法第268条", True),
            ("依据中华人民共和国民事诉讼法第268条", "依据《中华人民共和国民事诉讼法》第268条", True),
        )
        for material, quote, expected in cases:
            with self.subTest(material=material, quote=quote):
                self.assertEqual(rp.evidence_quote_matches(quote, {"claim": material}), expected)
        self.assertFalse(rp.evidence_quote_matches(
            "应当支付1.5万元罚款", {"claim": "应当支付1.5万元", "summary": "罚款"}))

    def _quote_only_items(self):
        return [
            ledger_item(key, title=material, summary="", counterexample="",
                        citation="", quote="")
            for key, material, _, _ in self.REVIEWER_CASES
        ]

    def _reviewer_reply(self, batch):
        quotes = {key: quote for key, _, quote, _ in self.REVIEWER_CASES}
        entries = [
            make_entry(row, verifiability_score=35, impact_score=40, specificity_score=25,
                       evidence_quote=quotes[row["item_id"].split(":")[-1]])
            for row in batch
        ]
        return json.dumps({"items": entries}, ensure_ascii=False)

    def test_reviewer_five_cases_fresh_and_cache_rebuild(self):
        items = self._quote_only_items()
        items_by_id = {item["id"]: item for item in items}
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=self._reviewer_reply)
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows, items_by_id)["llm"]
            by_key = {row["id"].split(":")[-1]: row for row in rows}
            self.assertEqual(len(transport.calls), 1)
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 2)
            self.assertEqual(meta["suspect_mismatch"], 3)
            self.assertEqual(meta["fallback_items"], 3)
            self.assertEqual(meta["provisional_items"], 3)
            self.assertTrue(meta["degraded"])
            self.assertEqual(meta["status"], "degraded_suspect_mismatch")
            fresh_scores = {}
            for key, _, _, expected_ok in self.REVIEWER_CASES:
                row = by_key[key]
                llm = row["llm_rerank"]
                if expected_ok:
                    self.assertEqual(llm["status"], "ok")
                    self.assertNotIn("provisional", llm)
                    self.assertAlmostEqual(
                        row["final_score"],
                        rp.LLM_WEIGHT * 100
                        + rp.STAGE1_WEIGHT * rp.stage1_normalized(row["score"]),
                        places=9)
                else:
                    self.assertEqual(llm["status"], "suspect_mismatch")
                    self.assertTrue(llm.get("provisional"))
                    self.assertIsNone(llm.get("llm_score"))
                    self.assertNotIn("verifiability_score", llm)
                    self.assertEqual(row["final_score"],
                                     rp.stage1_normalized(row["score"]))
                fresh_scores[key] = row["final_score"]
            self.assertEqual(len(json.loads(cache.read_text(encoding="utf-8"))["entries"]), 2)

            # 重建排序器再次运行：正确的 2 条命中缓存；错误 3 条不缓存，仍回退。
            transport2 = FakeTransport(reply=self._reviewer_reply)
            prioritizer2, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta2 = prioritizer2.rerank(rows2, items_by_id)["llm"]
            by_key2 = {row["id"].split(":")[-1]: row for row in rows2}
            sent = {
                row["item_id"].split(":")[-1]
                for call in transport2.calls
                for row in json.loads(call["messages"][1]["content"].split("：\n", 1)[1])
            }
            self.assertEqual(sent, {"amount10x", "direction", "unrelated"})
            self.assertEqual(meta2["cache_hits"], 2)
            self.assertEqual(meta2["evaluated_fresh"], 0)
            self.assertEqual(meta2["suspect_mismatch"], 3)
            self.assertEqual(meta2["fallback_items"], 3)
            self.assertEqual(meta2["provisional_items"], 3)
            for key, _, _, expected_ok in self.REVIEWER_CASES:
                row = by_key2[key]
                if expected_ok:
                    self.assertEqual(row["llm_rerank"]["status"], "cached")
                else:
                    self.assertEqual(row["llm_rerank"]["status"], "suspect_mismatch")
                    self.assertTrue(row["llm_rerank"].get("provisional"))
                self.assertEqual(row["final_score"], fresh_scores[key])

    def test_preset_old_wrong_cache_is_rejected_while_valid_cache_reused(self):
        items = self._quote_only_items()
        items_by_id = {item["id"]: item for item in items}
        rows = make_rows(items)
        llm0 = rp.LlmReranker(model="mock", api_key="k", transport=FakeTransport(), retry_delay=0)
        old_entries = {}
        for row, item, (key, _, quote, _) in zip(rows, items, self.REVIEWER_CASES):
            digest = rp.canonical(llm0.item_digest(item, row))
            cache_key = llm0.cache_key(row["id"], digest)
            old_entries[cache_key] = {
                "status": "ok",
                "entry": {
                    "verifiability_score": 35,
                    "impact_score": 40,
                    "specificity_score": 25,
                    "llm_score": 100,
                    "evidence_quote": quote,
                    "one_line_reason": "旧缓存理由",
                    "focus_question": "旧缓存焦点",
                },
            }
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            cache.write_text(json.dumps({
                "prompt_version": rp.PROMPT_VERSION, "entries": old_entries,
            }, ensure_ascii=False), encoding="utf-8")
            transport = FakeTransport(reply=self._reviewer_reply)
            prioritizer, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows2, items_by_id)["llm"]
            by_key = {row["id"].split(":")[-1]: row for row in rows2}
            sent = {
                row["item_id"].split(":")[-1]
                for call in transport.calls
                for row in json.loads(call["messages"][1]["content"].split("：\n", 1)[1])
            }
            self.assertEqual(sent, {"amount10x", "direction", "unrelated"})
            self.assertEqual(meta["cache_hits"], 2)  # only exact + no_comma
            self.assertEqual(meta["evaluated_fresh"], 0)
            self.assertEqual(meta["suspect_mismatch"], 3)
            self.assertEqual(meta["fallback_items"], 3)
            self.assertEqual(meta["provisional_items"], 3)
            for key, _, _, expected_ok in self.REVIEWER_CASES:
                row = by_key[key]
                llm = row["llm_rerank"]
                if expected_ok:
                    self.assertEqual(llm["status"], "cached")
                    self.assertAlmostEqual(
                        row["final_score"],
                        rp.LLM_WEIGHT * 100
                        + rp.STAGE1_WEIGHT * rp.stage1_normalized(row["score"]),
                        places=9)
                else:
                    self.assertEqual(llm["status"], "suspect_mismatch")
                    self.assertTrue(llm.get("provisional"))
                    self.assertIsNone(llm.get("llm_score"))
                    self.assertEqual(row["final_score"],
                                     rp.stage1_normalized(row["score"]))
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(len(saved["entries"]), 2)

    def test_hardening_cases_rejected_on_fresh_response_and_cache_rebuild(self):
        items = [
            ledger_item(key, title=material, summary="", counterexample="",
                        citation="", quote="")
            for key, material, _ in self.HARDENING_CASES
        ]
        items_by_id = {item["id"]: item for item in items}

        def reply(batch):
            quotes = {key: quote for key, _, quote in self.HARDENING_CASES}
            return json.dumps({"items": [
                make_entry(row, verifiability_score=35, impact_score=40,
                           specificity_score=25,
                           evidence_quote=quotes[row["item_id"].split(":")[-1]])
                for row in batch]}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=reply)
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows, items_by_id)["llm"]
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 0)
            self.assertEqual(meta["suspect_mismatch"], 4)
            self.assertEqual(meta["fallback_items"], 4)
            self.assertEqual(meta["provisional_items"], 4)
            self.assertEqual(meta["status"], "degraded_suspect_mismatch")
            for row in rows:
                self.assertEqual(row["llm_rerank"]["status"], "suspect_mismatch")
                self.assertTrue(row["llm_rerank"].get("provisional"))
                self.assertIsNone(row["llm_rerank"].get("llm_score"))
                self.assertEqual(row["final_score"],
                                 rp.stage1_normalized(row["score"]))
            self.assertEqual(len(json.loads(cache.read_text(encoding="utf-8"))["entries"]), 0)

            transport2 = FakeTransport(reply=reply)
            prioritizer2, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta2 = prioritizer2.rerank(rows2, items_by_id)["llm"]
            self.assertEqual(meta2["cache_hits"], 0)
            self.assertEqual(meta2["evaluated_fresh"], 0)
            self.assertEqual(meta2["suspect_mismatch"], 4)
            self.assertEqual(meta2["fallback_items"], 4)
            self.assertEqual(meta2["provisional_items"], 4)
            self.assertTrue(all(row["llm_rerank"]["status"] == "suspect_mismatch"
                                for row in rows2))

    def test_hardening_cases_rejected_from_preset_old_cache(self):
        items = [
            ledger_item(key, title=material, summary="", counterexample="",
                        citation="", quote="")
            for key, material, _ in self.HARDENING_CASES
        ]
        items_by_id = {item["id"]: item for item in items}
        rows = make_rows(items)
        llm0 = rp.LlmReranker(model="mock", api_key="k", transport=FakeTransport(), retry_delay=0)
        old_entries = {}
        for row, item, (_, _, bad_quote) in zip(rows, items, self.HARDENING_CASES):
            digest = rp.canonical(llm0.item_digest(item, row))
            cache_key = llm0.cache_key(row["id"], digest)
            old_entries[cache_key] = {
                "status": "ok",
                "entry": {
                    "verifiability_score": 35, "impact_score": 40,
                    "specificity_score": 25, "llm_score": 100,
                    "evidence_quote": bad_quote,
                    "one_line_reason": "旧缓存理由",
                    "focus_question": "旧缓存焦点",
                },
            }

        def reply(batch):
            quotes = {key: quote for key, _, quote in self.HARDENING_CASES}
            return json.dumps({"items": [
                make_entry(row, verifiability_score=35, impact_score=40,
                           specificity_score=25,
                           evidence_quote=quotes[row["item_id"].split(":")[-1]])
                for row in batch]}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            cache.write_text(json.dumps({
                "prompt_version": rp.PROMPT_VERSION, "entries": old_entries,
            }, ensure_ascii=False), encoding="utf-8")
            transport = FakeTransport(reply=reply)
            prioritizer, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows2, items_by_id)["llm"]
            sent = {
                row["item_id"].split(":")[-1]
                for call in transport.calls
                for row in json.loads(call["messages"][1]["content"].split("：\n", 1)[1])
            }
            self.assertEqual(sent, {key for key, _, _ in self.HARDENING_CASES})
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 0)
            self.assertEqual(meta["suspect_mismatch"], 4)
            self.assertEqual(meta["fallback_items"], 4)
            self.assertEqual(meta["provisional_items"], 4)
            for row in rows2:
                self.assertEqual(row["llm_rerank"]["status"], "suspect_mismatch")
                self.assertTrue(row["llm_rerank"].get("provisional"))
                self.assertIsNone(row["llm_rerank"].get("llm_score"))
                self.assertEqual(row["final_score"],
                                 rp.stage1_normalized(row["score"]))
            self.assertEqual(json.loads(cache.read_text(encoding="utf-8"))["entries"], {})

    def test_stale_cache_entry_can_be_replaced_by_corrected_fresh_response(self):
        items = self._quote_only_items()[:1]  # 金额十倍错误样例
        items_by_id = {item["id"]: item for item in items}
        rows = make_rows(items)
        llm0 = rp.LlmReranker(model="mock", api_key="k", transport=FakeTransport(), retry_delay=0)
        digest = rp.canonical(llm0.item_digest(items[0], rows[0]))
        cache_key = llm0.cache_key(rows[0]["id"], digest)
        old_entry = {
            "verifiability_score": 35, "impact_score": 40, "specificity_score": 25,
            "llm_score": 100, "evidence_quote": "应当支付15万元罚款",
            "one_line_reason": "旧缓存错误", "focus_question": "旧缓存焦点",
        }
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            cache.write_text(json.dumps({
                "prompt_version": rp.PROMPT_VERSION,
                "entries": {cache_key: {"status": "ok", "entry": old_entry}},
            }, ensure_ascii=False), encoding="utf-8")

            def reply(batch):
                return json.dumps({"items": [
                    make_entry(row, verifiability_score=10, impact_score=10,
                               specificity_score=5,
                               evidence_quote="应当支付1.5万元罚款")
                    for row in batch]}, ensure_ascii=False)

            transport = FakeTransport(reply=reply)
            prioritizer, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows2, items_by_id)["llm"]
            row = rows2[0]
            self.assertEqual(len(transport.calls), 1)  # stale cache not a hit
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 1)
            self.assertEqual(meta["fallback_items"], 0)
            self.assertEqual(meta["provisional_items"], 0)
            self.assertEqual(row["llm_rerank"]["status"], "ok")
            self.assertEqual(row["llm_rerank"]["llm_score"], 25)
            self.assertAlmostEqual(
                row["final_score"],
                rp.LLM_WEIGHT * 25
                + rp.STAGE1_WEIGHT * rp.stage1_normalized(row["score"]),
                places=9)


class CompositeScoreTests(unittest.TestCase):
    def _pair(self):
        low = ledger_item("low", topic="conflicting_definition", priority="standard")
        high = ledger_item("high", counterexample="临界点反例", proof=True, articles=[92],
                           channels=("c1", "c2", "c3", "c4"))
        return [low, high]

    def _run(self, low_scores, high_scores):
        items = self._pair()
        scores = {"low": low_scores, "high": high_scores}

        def reply(batch):
            entries = []
            for row in batch:
                key = row["item_id"].split(":")[-1]
                v, i, s = scores[key]
                entries.append(make_entry(row, verifiability_score=v, impact_score=i,
                                          specificity_score=s))
            return json.dumps({"items": entries}, ensure_ascii=False)

        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertFalse(meta["degraded"])
        ordered = sorted(rows, key=prioritizer.row_sort_key)
        return rows, ordered

    def test_final_score_is_continuous_and_removes_hard_bucket_inversion(self):
        """2 分线索不再靠硬档位反超 11 分线索，但综合分仍保留原始浮点。"""
        rows, ordered = self._run(low_scores=(20, 15, 5), high_scores=(15, 15, 5))
        by_id = {row["id"].split(":")[-1]: row for row in rows}
        self.assertEqual(by_id["low"]["score"], 2)
        self.assertEqual(by_id["high"]["score"], 11)
        self.assertEqual([row["id"].split(":")[-1] for row in ordered], ["high", "low"])
        low_final = by_id["low"]["final_score"]
        high_final = by_id["high"]["final_score"]
        self.assertAlmostEqual(low_final, 0.6 * 40 + 0.4 * (2 / 14 * 100), places=9)
        self.assertAlmostEqual(high_final, 0.6 * 35 + 0.4 * (11 / 14 * 100), places=9)
        # 排序用的是未取整的原始浮点，展示时才四舍五入到 1 位
        self.assertNotEqual(round(low_final, 1), low_final)
        self.assertNotEqual(round(high_final, 1), high_final)

    def test_llm_can_still_lift_a_genuinely_high_value_low_stage1_lead(self):
        rows, ordered = self._run(low_scores=(35, 40, 15), high_scores=(15, 15, 5))
        self.assertEqual([row["id"].split(":")[-1] for row in ordered], ["low", "high"])

    def test_same_final_score_ties_break_by_impact_then_verifiability_then_source_tier_then_id(self):
        items = [
            ledger_item("ccc"),
            ledger_item("aaa"),
            ledger_item("aab"),
            ledger_item("zzz", channels=("admin_regs_z3",)),
            ledger_item("bbb"),
        ]
        scores = {
            "aaa": (20, 30, 10),  # 60
            "bbb": (20, 30, 10),  # 60
            "zzz": (20, 30, 10),  # 60
            "aab": (25, 30, 5),   # 60
            "ccc": (30, 20, 10),  # 60，但影响面最低
        }

        def reply(batch):
            entries = []
            for row in batch:
                v, i, s = scores[row["item_id"].split(":")[-1]]
                entries.append(make_entry(row, verifiability_score=v, impact_score=i,
                                          specificity_score=s))
            return json.dumps({"items": entries}, ensure_ascii=False)

        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, transport=transport, retry_delay=0))
        prioritizer.rerank(rows, {i["id"]: i for i in items})
        self.assertEqual(len({row["final_score"] for row in rows}), 1)  # 综合分确实同分
        ordered = [row["id"].split(":")[-1]
                   for row in sorted(rows, key=prioritizer.row_sort_key)]
        self.assertEqual(ordered, ["aab", "aaa", "bbb", "zzz", "ccc"])

    def test_pure_stage1_order_matches_the_legacy_deterministic_key(self):
        items = [ledger_item("b"), ledger_item("a", counterexample="反例", articles=[1]),
                 ledger_item("c", law="合同法"), ledger_item("d", channels=("admin_regs_z3",))]
        prioritizer = rp.ReviewPrioritizer(registry=registry_with())
        annotations = prioritizer.annotate(items)
        rows = make_rows(items)
        for row, item in zip(rows, items):
            prioritizer.attach_row(row, annotations[item["id"]])
        legacy = sorted(rows, key=lambda r: (1 if r["noise"] else 0, -r["score"],
                                             r["source_tier"], r["id"]))
        self.assertEqual([r["id"] for r in sorted(rows, key=prioritizer.row_sort_key)],
                         [r["id"] for r in legacy])
        for row in rows:
            self.assertAlmostEqual(row["final_score"], rp.stage1_normalized(row["score"]), places=12)


class RedLineIsolationTests(unittest.TestCase):
    def test_allowlist_excludes_human_adjudication_fields(self):
        self.assertFalse(rp.ALLOWED_ROW_KEYS & rp.HUMAN_ADJUDICATION_FIELDS)
        self.assertIn("final_score", rp.ALLOWED_ROW_KEYS)
        self.assertIn("llm_rerank", rp.ALLOWED_ROW_KEYS)

    def test_attach_row_drops_non_allowlisted_keys(self):
        row = {"id": "x", "decision": "human-verdict"}
        rp.ReviewPrioritizer.attach_row(row, {
            "score": 1, "rank_reason": "r", "noise": False, "noise_reason": None,
            "decision": "llm-verdict", "review_bucket": "confirmed"})
        self.assertEqual(row["decision"], "human-verdict")
        self.assertNotIn("review_bucket", row)
        self.assertEqual(row["score"], 1)

    def test_rerank_never_touches_decision_fields(self):
        items = [ledger_item("a"), ledger_item("b")]
        transport = FakeTransport()
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=1, transport=transport, retry_delay=0))
        for row in rows:
            row["decision"] = "人工裁断"
        prioritizer.rerank(rows, {i["id"]: i for i in items})
        self.assertTrue(all(row["decision"] == "人工裁断" for row in rows))
        written = {key for row in rows for key in row if key not in {
            "id", "department", "queue", "title", "citation", "topic", "reference_check",
            "priority", "proof", "proof_files", "theorems", "question_url", "practice",
            "practice_alert", "score", "rank_reason", "noise", "noise_reason",
            "source_tier", "decision"}}
        self.assertEqual(written, {"llm_rerank", "final_score"})

    def test_fallback_provisional_never_touches_decision_fields(self):
        items = [ledger_item("a"), ledger_item("b")]

        def reply(batch):
            return json.dumps({"items": [make_entry(batch[0])]}, ensure_ascii=False)

        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        for row in rows:
            row["decision"] = "人工裁断"
        prioritizer.rerank(rows, {i["id"]: i for i in items})
        self.assertTrue(all(row["decision"] == "人工裁断" for row in rows))
        self.assertEqual(
            {key for row in rows for key in row if key not in {
                "id", "department", "queue", "title", "citation", "topic", "reference_check",
                "priority", "proof", "proof_files", "theorems", "question_url", "practice",
                "practice_alert", "score", "rank_reason", "noise", "noise_reason",
                "source_tier", "decision"}},
            {"llm_rerank", "final_score"})


class ExpertBriefIntegrationTests(unittest.TestCase):
    def _fixture(self):
        items = [ledger_item("noise1", law="合同法"),
                 ledger_item("mid", counterexample="c"),
                 ledger_item("top", counterexample="c", proof=True, articles=[7],
                             channels=("c1", "c2", "c3")),
                 ledger_item("plain", topic="stale_agency_name", priority="standard")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))
        return ledger, portal, items

    def test_default_behavior_unchanged_without_prioritizer(self):
        ledger, portal, items = self._fixture()
        original = json.dumps(brief_mod.brief(ledger, portal, {}), ensure_ascii=False, sort_keys=True)
        report = brief_mod.brief(ledger, portal, {})
        self.assertNotIn("prioritization", report)
        for row in report["items"]:
            for key in ("score", "rank_reason", "noise", "noise_reason", "source_tier",
                        "final_score", "llm_rerank"):
                self.assertNotIn(key, row)
        # replicate the legacy rank: (queue, not practice_alert, priority!=high, no proof, id)
        expected = sorted(report["items"], key=brief_mod.rank)
        self.assertEqual([r["id"] for r in report["items"]], [r["id"] for r in expected])
        self.assertEqual(original, json.dumps(brief_mod.brief(ledger, portal, {}), ensure_ascii=False, sort_keys=True))

    def test_prioritize_annotates_and_reorders_rows(self):
        ledger, portal, items = self._fixture()
        prioritizer = rp.ReviewPrioritizer(registry=registry_with())
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        self.assertTrue(report["prioritization"]["enabled"])
        self.assertEqual(report["prioritization"]["mode"], "deterministic")
        self.assertFalse(report["prioritization"]["degraded"])
        self.assertEqual(report["prioritization"]["noise_folded"], 1)
        rows = report["items"]
        self.assertTrue(rows[-1]["noise"])
        self.assertIn("民法典", rows[-1]["noise_reason"])
        self.assertEqual(rows[0]["id"], "national_semantic_300:top")
        for row in rows[:-1]:
            self.assertFalse(row["noise"])
        self.assertEqual(report["available"], report["matched"])
        self.assertEqual(report["counts"], brief_mod.brief(ledger, portal, {})["counts"])

    def test_queue_filter_limits_stage2_scope(self):
        """[P1] --queue 过滤必须发生在 LLM 调用之前：只发送选中队列的条目。"""
        items = [ledger_item("r1", counterexample="c"),
                 ledger_item("r2", counterexample="c"),
                 ledger_item("f1", topic="stale_agency_name", priority="standard")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))
        transport = FakeTransport()
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, transport=transport, retry_delay=0))
        report = brief_mod.brief(ledger, portal, {}, queue="review", prioritizer=prioritizer)
        sent_ids = set()
        for call in transport.calls:
            batch = json.loads(call["messages"][1]["content"].split("：\n", 1)[1])
            sent_ids.update(row["item_id"] for row in batch)
        self.assertEqual(sent_ids, {i["id"] for i in items[:2]})
        self.assertEqual(report["prioritization"]["llm"]["requested"], 2)
        self.assertEqual(report["prioritization"]["noise_folded"], 0)
        self.assertEqual(report["available"], 3)
        self.assertEqual(report["matched"], 2)

    def test_render_includes_new_lines_only_when_prioritized(self):
        ledger, portal, items = self._fixture()
        plain = "\n".join(brief_mod.render(brief_mod.brief(ledger, portal, {})))
        self.assertNotIn("排序分", plain)
        self.assertNotIn("降噪标注", plain)
        self.assertNotIn("优先级排序", plain)
        prioritizer = rp.ReviewPrioritizer(registry=registry_with())
        rendered = "\n".join(brief_mod.render(brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)))
        self.assertIn("优先级排序", rendered)
        self.assertIn("排序分", rendered)
        self.assertIn("综合分", rendered)
        self.assertIn("降噪标注", rendered)
        self.assertIn("仅折叠沉底，不删除线索", rendered)

    def test_render_shows_final_score_subscores_and_suspect_mismatch(self):
        items = [ledger_item("a", counterexample="临界点反例文本", citation="《示例法》第1条"),
                 ledger_item("b", counterexample="另一条完全不同的反例", citation="《示例法》第2条")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))

        def reply(batch):
            return json.dumps({"items": [
                make_entry(row, evidence_quote="另一条完全不同的反例", impact_score=30)
                for row in batch]}, ensure_ascii=False)

        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, retry_delay=0,
            transport=FakeTransport(reply=reply)))
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        rendered = "\n".join(brief_mod.render(report))
        self.assertIn("综合分", rendered)
        self.assertIn("LLM 评分", rendered)
        self.assertIn("可验证", rendered)
        self.assertIn("suspect_mismatch", rendered)
        self.assertIn("已回退阶段1", rendered)
        self.assertTrue(report["prioritization"]["degraded"])
        by_id = {row["id"].split(":")[-1]: row for row in report["items"]}
        self.assertEqual(by_id["a"]["llm_rerank"]["status"], "suspect_mismatch")
        self.assertEqual(by_id["b"]["llm_rerank"]["status"], "ok")
        # 顶层 JSON 里同样带 final_score（1 位小数展示由文本渲染负责）
        payload = json.loads(json.dumps(report, ensure_ascii=False))
        for row in payload["items"]:
            self.assertIn("final_score", row)

    @patch.dict(os.environ, OPENAI_API_KEY="", OPENAI_MODEL="")
    def test_render_flags_degradation_when_llm_disabled(self):
        """[P2] 缺 Key 降级时纯文本头部必须明确提示降级并回退阶段1。"""
        ledger, portal, items = self._fixture()
        prioritizer = rp.ReviewPrioritizer(
            registry=rp.NoiseRegistry(),
            llm=rp.LlmReranker(model="mock", api_key="", transport=FakeTransport()))
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        self.assertTrue(report["prioritization"]["degraded"])
        rendered = "\n".join(brief_mod.render(report))
        self.assertIn("优先级排序", rendered)
        self.assertIn("已降级回退确定性排序", rendered)
        self.assertIn("API Key", rendered)

    def test_parser_defaults_keep_legacy_flags_only(self):
        parser = brief_mod.build_parser()
        args = parser.parse_args([])
        self.assertFalse(args.prioritize)
        self.assertFalse(args.llm_rerank)
        self.assertEqual(args.limit, 100)
        args = parser.parse_args(["--prioritize", "--limit", "5"])
        self.assertTrue(args.prioritize)
        self.assertEqual(args.limit, 5)
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-batch-size", "0"])

    def test_default_output_has_no_provisional_or_v3_fields(self):
        ledger, portal, items = self._fixture()
        report = brief_mod.brief(ledger, portal, {})
        rendered = "\n".join(brief_mod.render(report))
        payload = json.dumps(report, ensure_ascii=False, sort_keys=True)
        self.assertNotIn("暂定名次", rendered)
        self.assertNotIn("provisional", payload)
        self.assertNotIn("provisional_items", payload)
        deterministic = brief_mod.brief(
            ledger, portal, {}, prioritizer=rp.ReviewPrioritizer(registry=registry_with()))
        det_payload = json.dumps(deterministic, ensure_ascii=False, sort_keys=True)
        self.assertIsNone(deterministic["prioritization"]["llm"])
        self.assertNotIn("provisional", det_payload)
        self.assertNotIn("暂定名次", "\n".join(brief_mod.render(deterministic)))

    def test_render_marks_provisional_rank_and_json_counts_fallbacks(self):
        items = [ledger_item("a", counterexample="反例甲文本", citation="《示例法》第1条"),
                 ledger_item("b", counterexample="反例乙文本", citation="《示例法》第2条")]
        ledger = dict(items=items)
        portal = data(*(dict(id=i["primary_id"]) for i in items))

        def reply(batch):
            return json.dumps({"items": [
                make_entry(batch[0], impact_score=30)]}, ensure_ascii=False)

        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry(), llm=rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, retry_delay=0,
            transport=FakeTransport(reply=reply)))
        report = brief_mod.brief(ledger, portal, {}, prioritizer=prioritizer)
        llm = report["prioritization"]["llm"]
        self.assertEqual(llm["provisional_items"], 1)
        self.assertEqual(llm["fallback_items"], 1)
        rendered = "\n".join(brief_mod.render(report))
        self.assertEqual(rendered.count("暂定名次，待补评后确认全榜"), 1)
        payload = json.loads(json.dumps(report, ensure_ascii=False))
        by_key = {row["id"].split(":")[-1]: row for row in payload["items"]}
        self.assertTrue(by_key["b"]["llm_rerank"]["provisional"])
        self.assertNotIn("provisional", by_key["a"]["llm_rerank"])
        self.assertEqual(payload["prioritization"]["llm"]["provisional_items"], 1)


class StandaloneModuleTests(unittest.TestCase):
    def test_cache_cannot_replace_input_ledger_via_alias(self):
        with tempfile.TemporaryDirectory() as td:
            ledger = Path(td) / "ledger.json"
            text = json.dumps({"items": [ledger_item("a")]})
            ledger.write_text(text, encoding="utf-8")
            alias = Path(td) / "alias.json"
            alias.hardlink_to(ledger)
            for dest in (ledger, alias):
                with self.subTest(dest=dest), contextlib.redirect_stderr(io.StringIO()) as err:
                    with self.assertRaises(SystemExit) as stop:
                        rp.main(["--ledger", str(ledger), "--llm-rerank", "--llm-cache", str(dest)])
                    self.assertEqual(stop.exception.code, 2)
                    self.assertIn("--llm-cache", err.getvalue())
                    self.assertEqual(ledger.read_text(encoding="utf-8"), text)

    def test_prioritize_items_over_ledger_file(self):
        items = [ledger_item("a", counterexample="c", articles=[1]),
                 ledger_item("b", law="合同法"),
                 ledger_item("c", topic="punctuation_error", priority="standard")]
        with tempfile.TemporaryDirectory() as td:
            ledger_path = Path(td) / "ledger.json"
            ledger_path.write_text(json.dumps({"items": items}, ensure_ascii=False), encoding="utf-8")
            args = rp.build_parser().parse_args(["--ledger", str(ledger_path), "--top", "0", "--json"])
            rows, meta = rp.prioritize_items(items, args)
            self.assertEqual(meta["mode"], "deterministic")
            self.assertEqual([row["noise"] for row in rows], [False, False, True])
            self.assertEqual(rows[0]["id"], "national_semantic_300:a")

    def test_standalone_llm_rerank_is_wired_and_cached(self):
        items = [ledger_item("a", counterexample="c", articles=[1]),
                 ledger_item("b", counterexample="c")]
        with tempfile.TemporaryDirectory() as td:
            ledger_path = Path(td) / "ledger.json"
            ledger_path.write_text(json.dumps({"items": items}, ensure_ascii=False), encoding="utf-8")
            cache_path = Path(td) / "cache.json"
            transport = FakeTransport()
            original = rp.LlmReranker._default_transport
            rp.LlmReranker._default_transport = staticmethod(transport)
            try:
                argv = ["--ledger", str(ledger_path), "--top", "0", "--llm-rerank",
                        "--llm-model", "mock", "--llm-api-key", "test-key",
                        "--llm-cache", str(cache_path),
                        "--llm-batch-size", "1", "--json"]
                with contextlib.redirect_stdout(io.StringIO()):
                    out = rp.main(argv)
            finally:
                rp.LlmReranker._default_transport = original
            self.assertEqual(out, 0)
            self.assertEqual(len(transport.calls), 2)
            self.assertTrue(cache_path.is_file())

    def test_parser_validates_bounds(self):
        parser = rp.build_parser()
        args = parser.parse_args(["--llm-batch-size", "5", "--llm-max-items", "1"])
        self.assertEqual((args.llm_batch_size, args.llm_max_items), (5, 1))
        with self.assertRaises(SystemExit):
            parser.parse_args(["--top", "-1"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-max-items", "-2"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-batch-size", "0"])
        with self.assertRaises(SystemExit):
            parser.parse_args(["--llm-timeout", "0"])


class RegistryLoadingTests(unittest.TestCase):
    def test_live_repo_registry_loads_deterministic_sources(self):
        registry = rp.load_noise_registry()
        self.assertTrue(registry.sources)
        self.assertGreaterEqual(len(registry.laws), 60)  # short + full aliases of 31 statutes
        self.assertGreaterEqual(len(registry.interpretations), 100)
        self.assertEqual(registry.unavailable, [])
        repealed = registry.laws.get(rp.normalize_title("合同法"))
        self.assertEqual(repealed["repealed_on"], "2021-01-01")
        unknown = rp.NoiseRegistry()
        self.assertEqual(rp.annotate_item(ledger_item("x"), unknown), [])

    def test_empty_registry_still_ranks(self):
        prioritizer = rp.ReviewPrioritizer(registry=rp.NoiseRegistry())
        annotations = prioritizer.annotate([ledger_item("a")])
        self.assertFalse(annotations["national_semantic_300:a"]["noise"])
        self.assertGreaterEqual(annotations["national_semantic_300:a"]["score"], 0)


class PromptV3AnchorTests(unittest.TestCase):
    def test_prompt_version_is_v3(self):
        self.assertEqual(rp.PROMPT_VERSION, "review-rerank.v3")

    def test_anchor_high_is_self_consistent_without_small_amount_fallback(self):
        anchors = {a["item_id"]: a for a in rp.ANCHOR_EXAMPLES}
        high = anchors["anchor_high"]
        quote = high["verbatim_quote"]
        self.assertNotIn("不足一万元", quote)
        self.assertNotIn("违法所得不足", quote)
        self.assertIn("没有违法所得的", quote)
        self.assertIn("有违法所得的", quote)
        self.assertIn(high["evidence_quote"], quote)
        self.assertIn("违法所得1元", high["claim"])
        self.assertIn("上限仅5元", high["claim"])
        self.assertIn("上限5元", high["counterexample"])
        digest = {field: high.get(field, "") for field in rp.EVIDENCE_MATERIAL_FIELDS}
        self.assertTrue(rp.evidence_quote_matches(high["evidence_quote"], digest))

    def test_anchor_conflict_exists_and_requires_verifying_original(self):
        anchors = {a["item_id"]: a for a in rp.ANCHOR_EXAMPLES}
        self.assertEqual(set(anchors), {
            "anchor_high", "anchor_mid", "anchor_low", "anchor_conflict"})
        conflict = anchors["anchor_conflict"]
        self.assertLess(conflict["verifiability_score"],
                        anchors["anchor_mid"]["verifiability_score"])
        self.assertIn("摘要", conflict["claim"])
        self.assertIn("5万元", conflict["claim"])
        self.assertIn("一万元", conflict["verbatim_quote"])
        self.assertIn("原文", conflict["one_line_reason"])
        self.assertIn("不盲信摘要", conflict["one_line_reason"])
        self.assertIn("核对原文", conflict["focus_question"])
        self.assertIn(conflict["evidence_quote"], conflict["verbatim_quote"])
        llm = rp.LlmReranker(model="mock", api_key="k", transport=FakeTransport(), retry_delay=0)
        system = llm.build_prompt([])[0]["content"]
        for anchor_id in ("anchor_high", "anchor_mid", "anchor_low", "anchor_conflict"):
            self.assertIn(anchor_id, system)

    def test_conflicting_duplicate_id_is_marked_and_does_not_overwrite(self):
        items = [ledger_item("a", counterexample="c-a", articles=[1]),
                 ledger_item("b", counterexample="c-b", articles=[2])]

        def reply(batch):
            return json.dumps({"items": [
                make_entry(batch[0], verifiability_score=10, impact_score=10, specificity_score=5),
                make_entry(batch[1], verifiability_score=25, impact_score=30, specificity_score=15),
                make_entry(batch[0], verifiability_score=30, impact_score=30, specificity_score=20),
            ]}, ensure_ascii=False)

        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            transport = FakeTransport(reply=reply)
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
            by_key = {row["id"].split(":")[-1]: row for row in rows}
            self.assertEqual(by_key["a"]["llm_rerank"]["status"], "duplicate_conflict")
            self.assertTrue(by_key["a"]["llm_rerank"].get("provisional"))
            self.assertEqual(by_key["a"]["final_score"],
                             rp.stage1_normalized(by_key["a"]["score"]))
            self.assertEqual(by_key["b"]["llm_rerank"]["status"], "ok")
            self.assertNotIn("provisional", by_key["b"]["llm_rerank"])
            self.assertAlmostEqual(
                by_key["b"]["final_score"],
                rp.LLM_WEIGHT * 70 + rp.STAGE1_WEIGHT * rp.stage1_normalized(by_key["b"]["score"]),
                places=9)
            self.assertTrue(meta["degraded"])
            self.assertEqual(meta["status"], "degraded_duplicate_conflict")
            self.assertEqual(meta["duplicate_conflict"], 1)
            self.assertEqual(meta["fallback_items"], 1)
            self.assertEqual(meta["provisional_items"], 1)
            self.assertEqual(meta["evaluated_fresh"], 1)
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(len(saved["entries"]), 1)  # conflicted id not cached
            # The conflicted id is confirmed again on a cache-hit rerun.
            transport2 = FakeTransport()
            prioritizer2, rows2 = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=10, cache_path=cache,
                transport=transport2, retry_delay=0))
            meta2 = prioritizer2.rerank(rows2, {i["id"]: i for i in items})["llm"]
            sent = [row["item_id"] for call in transport2.calls
                    for row in json.loads(call["messages"][1]["content"].split("：\n", 1)[1])]
            self.assertEqual(sent, ["national_semantic_300:a"])
            self.assertEqual(meta2["cache_hits"], 1)

    def test_conflicting_duplicate_with_missing_or_blank_focus_isolated_both_orders(self):
        for invalid_kind in ("missing", "blank"):
            for reverse in (False, True):
                with self.subTest(invalid_kind=invalid_kind, reverse=reverse):
                    items = [ledger_item("a", counterexample="c-a", articles=[1]),
                             ledger_item("b", counterexample="c-b", articles=[2])]

                    def reply(batch):
                        a = next(row for row in batch if row["item_id"].endswith(":a"))
                        b = next(row for row in batch if row["item_id"].endswith(":b"))
                        valid_a = make_entry(a, verifiability_score=10, impact_score=10,
                                             specificity_score=5)
                        invalid_a = make_entry(a, verifiability_score=30, impact_score=30,
                                               specificity_score=20)
                        if invalid_kind == "missing":
                            invalid_a.pop("focus_question")
                        else:
                            invalid_a["focus_question"] = "   "
                        b_entry = make_entry(b, verifiability_score=25, impact_score=30,
                                             specificity_score=15)
                        ordered = ([invalid_a, b_entry, valid_a] if reverse
                                   else [valid_a, b_entry, invalid_a])
                        return json.dumps({"items": ordered}, ensure_ascii=False)

                    with tempfile.TemporaryDirectory() as td:
                        cache = Path(td) / "cache.json"
                        transport = FakeTransport(reply=reply)
                        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                            model="mock", api_key="k", batch_size=10, cache_path=cache,
                            transport=transport, retry_delay=0))
                        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
                        by_key = {row["id"].split(":")[-1]: row for row in rows}
                        a_row = by_key["a"]
                        b_row = by_key["b"]
                        self.assertEqual(a_row["llm_rerank"]["status"], "duplicate_conflict")
                        self.assertTrue(a_row["llm_rerank"].get("provisional"))
                        self.assertNotIn("llm_score", a_row["llm_rerank"])
                        self.assertEqual(a_row["final_score"],
                                         rp.stage1_normalized(a_row["score"]))
                        self.assertEqual(b_row["llm_rerank"]["status"], "ok")
                        self.assertNotIn("provisional", b_row["llm_rerank"])
                        self.assertAlmostEqual(
                            b_row["final_score"],
                            rp.LLM_WEIGHT * 70
                            + rp.STAGE1_WEIGHT * rp.stage1_normalized(b_row["score"]),
                            places=9)
                        self.assertTrue(meta["degraded"])
                        self.assertEqual(meta["status"], "degraded_duplicate_conflict")
                        self.assertEqual(meta["duplicate_conflict"], 1)
                        self.assertEqual(meta["fallback_items"], 1)
                        self.assertEqual(meta["provisional_items"], 1)
                        self.assertEqual(meta["evaluated_fresh"], 1)
                        self.assertEqual(meta["batches"], 1)
                        saved = json.loads(cache.read_text(encoding="utf-8"))
                        self.assertEqual(len(saved["entries"]), 1)
                        cached_entry = next(iter(saved["entries"].values()))["entry"]
                        self.assertEqual(cached_entry["impact_score"], 30)  # B only

    def test_identical_duplicate_entries_are_deduplicated(self):
        row = {"item_id": "national_semantic_300:a", "law_articles": "《示例法》第1条"}
        entry = make_entry(row, verifiability_score=21, impact_score=18,
                           specificity_score=13)
        content = json.dumps({"items": [entry, dict(entry)]}, ensure_ascii=False)
        parsed = rp.LlmReranker.parse_response(content, {"national_semantic_300:a"})
        self.assertEqual(set(parsed), {"national_semantic_300:a"})
        self.assertEqual(parsed["national_semantic_300:a"]["llm_score"], 52)
        self.assertNotEqual(parsed["national_semantic_300:a"].get("status"),
                            "duplicate_conflict")

        items = [ledger_item("a", counterexample="c-a", articles=[1])]
        transport = FakeTransport(reply=lambda batch: json.dumps({"items": [
            make_entry(batch[0], verifiability_score=21, impact_score=18,
                       specificity_score=13),
            make_entry(batch[0], verifiability_score=21, impact_score=18,
                       specificity_score=13)]}, ensure_ascii=False))
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=10, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(rows[0]["llm_rerank"]["status"], "ok")
        self.assertNotIn("provisional", rows[0]["llm_rerank"])
        self.assertFalse(meta["degraded"])
        self.assertEqual(meta["evaluated_fresh"], 1)
        self.assertEqual(meta["duplicate_conflict"], 0)
        self.assertEqual(meta["provisional_items"], 0)

    def test_old_prompt_version_cache_is_isolated(self):
        items = self._items(2)
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / "cache.json"
            cache.write_text(json.dumps({
                "prompt_version": "review-rerank.v2",
                "entries": {"stale": {"status": "ok", "entry": {"llm_score": 99}}},
            }, ensure_ascii=False), encoding="utf-8")
            transport = FakeTransport()
            prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
                model="mock", api_key="k", batch_size=2, cache_path=cache,
                transport=transport, retry_delay=0))
            meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
            self.assertEqual(meta["prompt_version"], "review-rerank.v3")
            self.assertEqual(meta["cache_hits"], 0)
            self.assertEqual(meta["evaluated_fresh"], 2)
            self.assertEqual(len(transport.calls), 1)
            saved = json.loads(cache.read_text(encoding="utf-8"))
            self.assertEqual(saved["prompt_version"], "review-rerank.v3")
            self.assertEqual(len(saved["entries"]), 2)

    def _items(self, count):
        return [ledger_item(f"k{index:03d}", counterexample=f"c{index}",
                            articles=[index + 1]) for index in range(count)]

    def test_partial_response_marks_provisional_rank_and_meta_count(self):
        items = self._items(2)

        def reply(batch):
            return json.dumps({"items": [
                make_entry(batch[0], impact_score=30)]}, ensure_ascii=False)

        transport = FakeTransport(reply=reply)
        prioritizer, rows = stage2_prioritizer(items, rp.LlmReranker(
            model="mock", api_key="k", batch_size=2, transport=transport, retry_delay=0))
        meta = prioritizer.rerank(rows, {i["id"]: i for i in items})["llm"]
        self.assertEqual(meta["provisional_items"], 1)
        self.assertEqual(meta["fallback_items"], 1)
        by_key = {row["id"].split(":")[-1]: row for row in rows}
        missing = by_key["k001"]["llm_rerank"]
        ok = by_key["k000"]["llm_rerank"]
        self.assertEqual(missing["status"], "missing_from_response")
        self.assertTrue(missing.get("provisional"))
        self.assertEqual(by_key["k001"]["final_score"],
                         rp.stage1_normalized(by_key["k001"]["score"]))
        self.assertEqual(ok["status"], "ok")
        self.assertNotIn("provisional", ok)
        self.assertIn("暂定名次，待补评后确认全榜", rp.llm_score_line(missing))
        self.assertNotIn("暂定名次", rp.llm_score_line(ok))


if __name__ == "__main__":
    unittest.main()
