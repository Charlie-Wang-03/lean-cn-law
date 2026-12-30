"""Source links, distinct-law coverage and public reporting across topic PRs."""

import contextlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import build_site
import semantic_coverage as sc
import sync_registry


class CoverageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.first = {
            "law_id": "cn_05_001", "article": "17_1",
            "module": "CnLaw.Semantics.Economic.Proof", "theorem": "Rules.double",
        }
        self.second = {**self.first, "article": "17", "theorem": "Rules.extra"}
        self.shard = self.root / "data/semantic_coverage/first.json"
        self.shard.parent.mkdir(parents=True)
        self.write_records(self.first)
        index = self.root / "reports/national_300_skeleton_index.json"
        index.parent.mkdir()
        statutes = []
        for i, (dept, zh) in enumerate([("Economic", "经济法"), ("Social", "社会法")], 5):
            law = f"cn_0{i}_001"
            statutes.append({
                "law_id": law, "short_title": zh, "department": zh, "department_en": dept,
                "article_count": 2, "module": f"CnLawNational.S.{dept}.S001",
            })
            directory = self.root / "CnLawNational/S" / dept
            (directory / "S001").mkdir(parents=True)
            (directory / "S001.lean").write_text(f"import CnLawNational.S.{dept}.S001.Part001\n")
            (directory / "S001/Part001.lean").write_text(
                f'def s_17 : Sec := ⟨"{law}#art17", "{law}", 17, .inForce, []⟩\n'
                f'def s_17_1 : Sec := ⟨"{law}#art17_1", "{law}", 17, .inForce, []⟩\n'
                f'def s_18 : Sec := ⟨"{law}#art18", "{law}", 18, .repealed, []⟩\n',
                encoding="utf-8",
            )
        index.write_text(json.dumps({"statutes": statutes, "totals": {"live_statutes": 2}}))
        # No AxiomAudit.lean or CnLaw.lean yet. A topic must work before post-merge sync.
        proof = self.root / "CnLaw/Semantics/Economic/Proof.lean"
        proof.parent.mkdir(parents=True)
        proof.write_text(
            "namespace Rules\n"
            "theorem double (x : Nat) : x + x = 2 * x := by omega\n"
            "theorem extra (x : Nat) : x + 1 > x := by omega\n"
            "private theorem hidden : True := True.intro\n"
            "-- theorem fake : False := by contradiction\n"
            "end Rules\n",
            encoding="utf-8",
        )

    def write_records(self, *rows):
        self.shard.write_text(json.dumps(rows), encoding="utf-8")

    def test_article_evidence_requires_active_import_and_declaration(self):
        module = self.root / "CnLawNational/S/Economic/S001.lean"
        folder = module.with_suffix("")
        part = folder / "Part001.lean"
        source = part.read_text(encoding="utf-8")
        active = module.read_text(encoding="utf-8")
        for filename, imports, content in (
            ("Part001.lean", active, "def marker : Char := '\"'\n" + f'def note := r#"\n{source}"#\n'),
            ("Part001.lean", active, 'def note := s!"{r#"\n' + source + '"#}"\n'),
            ("PartBackup.lean", active.replace("Part001", "PartBackup"), source),
            ("Part000.lean", active.replace("Part001", "Part000"), source),
            ("Part001.lean", active, '-- ' + source.replace("\n", "\n-- ")),
            ("Part001.lean", f'def note := "\n{active}"\n', source),
            ("Part001.lean", f'r#"\n{active}"#\n', source),
            ("PartBackup.lean", active, source),
            ("Part002.lean", active, source),
            ("Part001.lean", f"/-\n{active}-/\n", source),
            ("Part001.lean", active, f"/- /- nested -/\n{source}-/\n"),
            ("Part001.lean", active, f'r#"\n{source}"#\n'),
        ):
            with self.subTest(filename=filename, imports=imports, content=content):
                module.write_text(imports, encoding="utf-8")
                part.write_text("", encoding="utf-8")
                candidate = folder / filename
                candidate.write_text(content, encoding="utf-8")
                try:
                    with self.assertRaisesRegex(ValueError, "unknown live article"):
                        sc.collect_coverage(self.root)
                finally:
                    candidate.unlink()

    def test_distinct_laws_and_article_insertions(self):
        self.write_records(self.first, self.second)
        result = sc.collect_coverage(self.root)
        self.assertEqual((result["covered"], result["uncovered"], result["total"]), (1, 1, 2))
        self.assertEqual(result["by_department"], {"经济法": 1, "社会法": 0})
        self.assertEqual(result["law_ids"], ["cn_05_001"])
        self.write_records(self.first, {**self.second, "law_id": "cn_06_001"})
        self.assertEqual(sc.collect_coverage(self.root)["covered"], 2)

    def test_invalid_references(self):
        for change in (
            {"law_id": "cn_05_999"}, {"article": "17_2"}, {"article": "18"},
            {"article": 17}, {"article": ""}, {"article": " 17"}, {"extra": "value"},
            {"module": "CnLaw.Generated.Audit"}, {"module": "CnLaw.Semantics.Wrong"},
            {"theorem": "Rules.hidden"}, {"theorem": "Rules.fake"}, {"theorem": "double"},
        ):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "first.json row 1"):
                self.write_records({**self.first, **change})
                sc.collect_coverage(self.root)

    def test_missing_theorem_hint_distinguishes_namespace_from_module(self):
        for wrong_module, expected_file_hint in (
            ("CnLaw.Semantics.Economic.Rules", "CnLaw/Semantics/Economic/Rules.lean"),
            ("Rules", "Rules.lean"),
        ):
            with self.subTest(wrong_module=wrong_module):
                self.write_records({**self.first, "module": wrong_module, "theorem": "Rules.double"})
                with self.assertRaises(ValueError) as ctx:
                    sc.collect_coverage(self.root)
                msg = str(ctx.exception)
                self.assertIn(
                    f"first.json row 1: missing public semantic or findings theorem Rules.double in {wrong_module}",
                    msg,
                )
                self.assertIn("CnLaw.Semantics.Economic.Proof", msg)
                self.assertIn(expected_file_hint, msg)
                self.assertIn("文件模块路径", msg)
                full_theorems = sc._load_sync_registry_helpers()[0](self.root)
                with self.assertRaises(ValueError) as ctx_full:
                    sc.collect_coverage(self.root, theorems=full_theorems)
                self.assertIn("CnLaw.Semantics.Economic.Proof", str(ctx_full.exception))

    def test_missing_theorem_hint_for_unknown_module_and_unknown_name(self):
        self.write_records({
            **self.first,
            "module": "CnLaw.Semantics.Economic.MissingModule",
            "theorem": "Rules.never_declared",
        })
        with self.assertRaises(ValueError) as ctx:
            sc.collect_coverage(self.root)
        msg = str(ctx.exception)
        self.assertIn("missing public semantic or findings theorem Rules.never_declared", msg)
        self.assertIn("CnLaw/Semantics/Economic/MissingModule.lean", msg)
        self.assertNotIn("实际声明于模块", msg)

    def test_missing_theorem_on_existing_module_gives_namespace_hint(self):
        self.write_records({**self.first, "theorem": "Proof.double"})
        with self.assertRaises(ValueError) as ctx:
            sc.collect_coverage(self.root)
        msg = str(ctx.exception)
        self.assertIn("missing public semantic or findings theorem Proof.double in CnLaw.Semantics.Economic.Proof", msg)
        self.assertIn("命名空间前缀", msg)
        self.assertIn("非 private 的 theorem", msg)

    def test_missing_theorem_out_of_scope_existing_module_not_reported_missing_file(self):
        kernel_file = self.root / "CnLaw/Kernel/LegalModel.lean"
        kernel_file.parent.mkdir(parents=True)
        kernel_file.write_text(
            "namespace CnLaw\n"
            "namespace LegalModel\n"
            "theorem supportedEdition_hasRule : True := True.intro\n"
            "end LegalModel\n"
            "end CnLaw\n",
            encoding="utf-8",
        )
        theorem = "CnLaw.LegalModel.supportedEdition_hasRule"
        self.write_records({
            **self.first, "module": "CnLaw.Kernel.LegalModel", "theorem": theorem,
        })
        full_theorems = sc._load_sync_registry_helpers()[0](self.root)
        self.assertIn(theorem, full_theorems.get("CnLaw.Kernel.LegalModel", []))
        for label, kwargs in (("partial", {}), ("explicit", {"theorems": full_theorems})):
            with self.subTest(mode=label), self.assertRaises(ValueError) as ctx:
                sc.collect_coverage(self.root, **kwargs)
            msg = str(ctx.exception)
            self.assertIn(
                f"first.json row 1: missing public semantic or findings theorem {theorem} in CnLaw.Kernel.LegalModel",
                msg,
            )
            self.assertIn("不在允许登记范围内", msg)
            self.assertIn("不能用来登记覆盖", msg)
            self.assertNotIn("不存在", msg)
            self.assertNotIn("命名空间前缀", msg)

    def test_missing_theorem_out_of_scope_owner_hint_says_not_registrable(self):
        kernel_file = self.root / "CnLaw/Kernel/LegalModel.lean"
        kernel_file.parent.mkdir(parents=True)
        kernel_file.write_text(
            "namespace CnLaw\n"
            "namespace LegalModel\n"
            "theorem supportedEdition_hasRule : True := True.intro\n"
            "end LegalModel\n"
            "end CnLaw\n",
            encoding="utf-8",
        )
        theorem = "CnLaw.LegalModel.supportedEdition_hasRule"
        self.write_records({
            **self.first, "module": "CnLaw.Semantics.Economic.MissingModule", "theorem": theorem,
        })
        full_theorems = sc._load_sync_registry_helpers()[0](self.root)
        self.assertIn(theorem, full_theorems.get("CnLaw.Kernel.LegalModel", []))
        for label, kwargs in (("partial", {}), ("explicit", {"theorems": full_theorems})):
            with self.subTest(mode=label), self.assertRaises(ValueError) as ctx:
                sc.collect_coverage(self.root, **kwargs)
            msg = str(ctx.exception)
            self.assertIn("实际声明于模块 CnLaw.Kernel.LegalModel", msg)
            self.assertIn("不在允许登记范围内", msg)
            self.assertIn("不能用来登记覆盖", msg)
            self.assertIn("CnLaw/Semantics/Economic/MissingModule.lean", msg)

    def test_missing_theorem_owner_hint_keeps_listed_out_of_scope_owner_visible(self):
        theorem = "CnLaw.LegalModel.supportedEdition_hasRule"
        body = (
            "namespace CnLaw\n"
            "namespace LegalModel\n"
            "theorem supportedEdition_hasRule : True := True.intro\n"
            "end LegalModel\n"
            "end CnLaw\n"
        )
        in_scope = [f"CnLaw.Semantics.Economic.Owner{i}" for i in range(1, 6)]
        outside = "CnLaw.Zeta.Kernel"
        for mod in in_scope + [outside]:
            path = self.root.joinpath(*mod.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body, encoding="utf-8")
        self.write_records({
            **self.first, "module": "CnLaw.Semantics.Economic.MissingModule", "theorem": theorem,
        })
        with self.assertRaises(ValueError) as ctx:
            sc.collect_coverage(self.root)
        msg = str(ctx.exception)
        self.assertIn("实际声明于模块 ", msg)
        shown = [m.strip() for m in msg.split("实际声明于模块 ", 1)[1].split("；", 1)[0].split(",")]
        self.assertIn(outside, shown)
        marked = msg.split("其中 ", 1)[1].split(" 不在允许登记范围内", 1)[0]
        marked_owners = [m.strip() for m in marked.split(",")]
        self.assertEqual(marked_owners, [outside])
        for name in marked_owners:
            self.assertIn(name, shown)

    def test_missing_theorem_invalid_module_segment_keeps_original_error(self):
        self.write_records({**self.first, "module": "."})
        expected_prefix = (
            "first.json row 1: missing public semantic or findings theorem Rules.double in ."
        )
        for label, kwargs in (
            ("partial", {}),
            ("explicit", {"theorems": {"CnLaw.Semantics.Economic.Proof": ["Rules.double"]}}),
        ):
            with self.subTest(mode=label), self.assertRaises(ValueError) as ctx:
                sc.collect_coverage(self.root, **kwargs)
            self.assertNotIsInstance(ctx.exception, UnicodeError)
            msg = str(ctx.exception)
            self.assertTrue(msg.startswith(expected_prefix), msg)
            self.assertNotIn("empty name", msg)

    def test_missing_theorem_hint_survives_unrelated_invalid_utf8(self):
        bad_file = self.root / "CnLaw/Semantics/Economic/UnreferencedBadUtf8.lean"
        bad_file.parent.mkdir(parents=True, exist_ok=True)
        bad_file.write_bytes(b"\xff")
        self.write_records({
            **self.first, "module": "CnLaw.Semantics.Economic.Rules", "theorem": "Rules.double",
        })
        expected_prefix = (
            "first.json row 1: missing public semantic or findings theorem Rules.double "
            "in CnLaw.Semantics.Economic.Rules"
        )
        for label, kwargs in (
            ("partial", {}),
            ("explicit", {"theorems": {"CnLaw.Semantics.Economic.Proof": ["Rules.other"]}}),
        ):
            with self.subTest(mode=label), self.assertRaises(ValueError) as ctx:
                sc.collect_coverage(self.root, **kwargs)
            self.assertNotIsInstance(ctx.exception, UnicodeError)
            self.assertTrue(str(ctx.exception).startswith(expected_prefix), str(ctx.exception))

    def test_no_reusing_one_witness_across_shards(self):
        other = self.shard.with_name("second.json")
        for law in ("cn_05_001", "cn_06_001"):
            other.write_text(json.dumps([{**self.first, "law_id": law}]))
            with self.subTest(law=law), self.assertRaisesRegex(ValueError, "duplicate theorem"):
                sc.collect_coverage(self.root)

    def test_missing_and_empty_data(self):
        self.write_records()
        with self.assertRaisesRegex(ValueError, "non-empty JSON array"):
            sc.collect_coverage(self.root)
        self.shard.unlink()
        with self.assertRaisesRegex(ValueError, "No evidence"):
            sc.collect_coverage(self.root)

    def test_cli_filters_keep_national_totals(self):
        result = sc.collect_coverage(self.root)
        out = io.StringIO()
        with patch.object(sc, "collect_coverage", return_value=result), \
                patch.object(sys, "argv", ["cli", "--json", "--uncovered", "--department", "Social"]), \
                contextlib.redirect_stdout(out):
            sc.main()
        data = json.loads(out.getvalue())
        self.assertEqual(data["total"], 2)
        self.assertEqual([r["law_id"] for r in data["statutes"]], ["cn_06_001"])

    def test_article_report_counts_keys_not_witnesses(self):
        self.write_records(self.first, {**self.second, "article": "17_1"})
        report = sc.article_report("cn_05_001", ["17", "17_1"], root=self.root)
        self.assertEqual(report["national_registered_articles"], 1)
        self.assertEqual(report["registered_in_selection"], 1)
        plain, inserted = report["articles"]
        self.assertEqual(plain, {"article": "17", "witnesses": []})
        self.assertEqual(inserted["article"], "17_1")
        self.assertEqual([w["theorem"] for w in inserted["witnesses"]], ["Rules.double", "Rules.extra"])
        self.assertEqual(inserted["witnesses"][0]["path"], "CnLaw/Semantics/Economic/Proof.lean")
        self.write_records(self.first, self.second)
        single = sc.article_report("cn_05_001", ["17", "17"], root=self.root)
        self.assertEqual((single["national_registered_laws"], single["national_registered_articles"]), (1, 2))
        self.assertEqual([r["article"] for r in single["articles"]], ["17"])
        self.write_records(self.first, {**self.second, "law_id": "cn_06_001", "article": "17_1"})
        other = sc.article_report("cn_06_001", root=self.root)
        self.assertEqual(other["national_registered_articles"], 2)
        self.assertEqual(other["articles"][1]["witnesses"][0]["theorem"], "Rules.extra")

    def test_unregistered_law_preserves_real_keys_without_implying_availability(self):
        path = self.root / "CnLawNational/S/Social/S001/Part001.lean"
        with path.open("a", encoding="utf-8") as handle:
            for key in ("art100", "art17_10", "art17_2", "art9"):
                handle.write(f'def s_{key} : Sec := ⟨"cn_06_001#{key}", "cn_06_001", 0, .inForce, []⟩\n')
        report = sc.article_report("cn_06_001", root=self.root)
        self.assertEqual([r["article"] for r in report["articles"]], ["9", "17", "17_1", "17_2", "17_10", "100"])
        self.assertEqual(report["registered_in_selection"], 0)
        self.assertIn("Claim status unknown", report["note"])
        path.write_text('def s_body : Sec := ⟨"cn_06_001#body", "cn_06_001", 0, .inForce, []⟩\n', encoding="utf-8")
        self.assertEqual(sc.article_report("cn_06_001", root=self.root)["articles"],
                         [{"article": "body", "witnesses": []}])

    def test_article_report_rejects_unknown_repealed_and_reversed_endpoints(self):
        for law, bounds in (("cn_00_000", None), ("cn_05_001", ["17", "18"]),
                            ("cn_05_001", ["17_1", "17"]), ("cn_05_001", ["17_2", "17_2"])):
            with self.subTest(law=law, bounds=bounds), self.assertRaises(ValueError):
                sc.article_report(law, bounds, root=self.root)

    def test_article_cli_lists_the_whole_property_services_chapter(self):
        args = ["cli", "--law-id", "cn_03_001", "--articles", "937", "950"]
        out = io.StringIO()
        with patch.object(sys, "argv", args + ["--json"]), contextlib.redirect_stdout(out):
            sc.main()
        report = json.loads(out.getvalue())
        self.assertEqual([r["article"] for r in report["articles"]], list(map(str, range(937, 951))))
        registered = {r["article"] for r in report["articles"] if r["witnesses"]}
        self.assertTrue({"944", "946", "949"} <= registered)
        self.assertEqual(report["registered_in_selection"], len(registered))
        for options in (["--articles", "937", "950"], args[1:] + ["--uncovered"],
                        args[1:] + ["--department", "Social"]):
            with patch.object(sys, "argv", ["cli", *options]), contextlib.redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit):
                sc.main()

    def test_dashboard_totals_and_source_links(self):
        data = build_site._load_dashboard_data(ROOT)
        metrics = data["metrics"]
        coverage = metrics["semantic_coverage"]
        registered = coverage["covered"]
        # Changing only corpus size or theorem inventory cannot move the coverage bar.
        changed = dict(metrics, distinct_national_laws=1, numbered_articles=1, audited_theorems=1)
        self.assertEqual(sync_registry._public_ledger_metrics(changed)["deep_laws"], registered)
        for lang in ("zh", "en"):
            page = build_site.render_dashboard_page(lang, data=data)
            self.assertIn(f"{registered} / {coverage['total']}", page)
            self.assertIn(f"{registered / coverage['total']:.1%}", page)
            self.assertIn(sync_registry.semantic_detail(data["pub"], lang=lang), page)
            layers = page.split('<section id="two-layers">')[1].split("</table>")[0]
            for key in ("corpora_count", "resolved_refs", "audited_theorems"):
                self.assertIn(f"{metrics[key]:,}", layers)
            drawer = page.split('<details class="evidence-drawer">')[1].split("</details>")[0]
            self.assertEqual(drawer.count(".lean#L"), registered)
            self.assertEqual(drawer.count('target="_blank" rel="noopener"'), registered)
            self.assertEqual(drawer.count('<span lang="zh">'), registered)
            if lang == "en":
                self.assertIn("Chinese short titles", drawer)
            self.assertIn('/reports/national_300_skeleton_index.json" target="_blank" rel="noopener"', page)
            src = "CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankFines.lean"
            number = next(i for i, line in enumerate((ROOT / src).read_text(encoding="utf-8").splitlines(), 1)
                          if "theorem ceiling_drop_iff " in line)
            self.assertIn(f"/{src}#L{number}", page)


class WitnessArticleTests(unittest.TestCase):
    module = "CnLaw.Semantics.Administrative.Delivery"
    law = "cn_04_057"

    def source(self, article, suffix=0, law=None, registration="registered"):
        return dict(registration=registration, law=law or self.law, article=article, suffix=suffix)

    def examine(self, rows, emitted):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "delivery.json"
            path.write_text(json.dumps(rows), encoding="utf-8")
            with patch.object(sc, "_witness_discovery", return_value=emitted) as query:
                result = sc.witness_article_advisories(Path(tmp), [path.name])
            query.assert_called_once_with(Path(tmp), [self.module])
            return result

    def witness(self, name, article="18"):
        return dict(module=self.module, theorem="Case." + name, law_id=self.law, article=article)

    def conclusion(self, name, *refs):
        return dict(kind="conclusion", module=self.module, theorem="Case." + name, refs=list(refs))

    def model(self, predicate, article, **kwargs):
        return dict(self.source(article), kind="value", declaration=predicate + "Model",
                    module=self.module, models=[predicate], supporting=kwargs.get("supporting", []))

    def test_premise_alone_does_not_silence_other_article_warning(self):
        # A premise mentions Art. 18. The conclusion only mentions Art. 24.
        rows = [self.witness("deadlock"), self.witness("literal", "24")]
        emitted = [self.model("Case.absence", 18), self.model("Case.delivery", 24),
                   self.conclusion("deadlock", "Case.delivery"),
                   self.conclusion("literal", "Case.deliveryModel")]
        checked, unresolved, warnings = self.examine(rows, emitted)
        self.assertEqual((checked, unresolved, len(warnings)), (2, 0, 1))
        for token in ("delivery.json", "Case.deadlock", "cn_04_057#18", "Case.delivery", "24"):
            self.assertIn(token, warnings[0])
        self.assertEqual(self.examine(rows, list(reversed(emitted))), (checked, unresolved, warnings))

    def test_multiple_models_support_and_conjuncts_are_not_conflicts(self):
        rows = [self.witness("joint"), self.witness("systematic"), self.witness("shared")]
        emitted = [
            self.model("Case.absence", 18), self.model("Case.delivery", 24),
            self.model("Case.reading", 24, supporting=[self.source(18)]),
            self.model("Case.p", 24), dict(self.model("Case.p", 18), declaration="Case.second"),
            self.conclusion("joint", "Case.absence", "Case.delivery"),
            self.conclusion("systematic", "Case.reading"),
            self.conclusion("shared", "Case.p"),
        ]
        self.assertEqual(self.examine(rows, emitted), (3, 0, []))

    def test_unlinked_results_and_other_laws_are_not_inferred_from_names(self):
        rows = [self.witness("art18_absent_witness"), self.witness("unresolved")]
        emitted = [
            self.model("Case.delivery", 24),
            dict(self.model("Case.witness", 24), law="cn_05_001"),
            self.conclusion("art18_absent_witness", "Scene.witnessPresent", "Case.witness"),
        ]
        self.assertEqual(self.examine(rows, emitted), (0, 2, []))

    def test_preserve_suffix_body_registration_law_and_module_identity(self):
        rows = [self.witness("inserted", "18_1"), self.witness("plain"), self.witness("body", "body")]
        emitted = [
            dict(self.model("Case.delivery", 18), suffix=1,
                 supporting=[self.source(18, registration="pending"), self.source(18, law="cn_02_011")]),
            dict(self.model("Case.delivery", 18), module="CnLaw.Semantics.Other"),
            self.model("Case.entire", 0),
            self.conclusion("inserted", "Case.delivery"), self.conclusion("plain", "Case.delivery"),
            self.conclusion("body", "Case.entire"),
        ]
        checked, unresolved, warnings = self.examine(rows, emitted)
        self.assertEqual((checked, unresolved, len(warnings)), (3, 0, 1))
        self.assertIn("Case.plain", warnings[0])
        self.assertIn("18_1", warnings[0])

    @unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
    def test_let_at_the_head_cannot_hide_a_premise(self):
        source = sc._WITNESS_REFS + """
def absence : Prop := True
def delivery : Prop := True
theorem sample : let p := absence; p → delivery := fun _ => True.intro
#eval show MetaM Unit from do
  let refs ← witnessConclusionRefs (← getConstInfo ``sample).type
  IO.println (toJson refs).compress
"""
        result = subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source,
            text=True, encoding="utf-8", capture_output=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout), ["delivery"])

    @unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
    def test_compiled_cross_article_implication(self):
        # A legitimate cross-article theorem. Art. 95 is in the premise.
        # The conclusion uses Art. 96, supported by Art. 94. This is a review cue only.
        entry = dict(law_id="cn_09_002",
                     module="CnLaw.Semantics.Procedural.AdministrativeLitigation.RetrialExecution",
                     theorem="CnLaw.Semantics.AdministrativeLitigation.RetrialExecution.refusal_routes_exclusive")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "cross.json"
            rows = [dict(entry, article=article) for article in ("94", "95", "96")]
            path.write_text(json.dumps(rows), encoding="utf-8")
            checked, other, warnings = sc.witness_article_advisories(ROOT, [str(path.resolve())])
        self.assertEqual((checked, other, len(warnings)), (3, 0, 1))
        self.assertIn("cn_09_002#95", warnings[0])
        self.assertIn("agencyRefusal (94, 96)", warnings[0])

    def test_driver_never_interpolates_shard_declarations_or_invalid_module_text(self):
        with patch("subprocess.run") as execute:
            with self.assertRaises(ValueError):
                list(sc._witness_discovery(ROOT, [self.module + "\n#eval false"]))
            execute.assert_not_called()

    def test_compiled_driver_uses_only_the_target_module_and_no_user_theorem_text(self):
        row = self.witness("never_put_this_in_Lean_code")
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run") as execute:
            path = Path(tmp) / "case.json"
            path.write_text(json.dumps([row]), encoding="utf-8")
            execute.return_value.stdout = "\n".join(map(json.dumps, [
                self.conclusion("never_put_this_in_Lean_code", "Case.delivery"),
                self.model("Case.delivery", 24),
            ]))
            self.assertEqual(sc.witness_article_advisories(Path(tmp), [path.name])[:2], (1, 0))
            build, query = execute.call_args_list
            self.assertEqual(build.args[0], ["lake", "build", "CnLawNormVerify.Discovery", self.module])
            self.assertEqual(query.args[0], ["lake", "env", "lean", "--stdin"])
            self.assertIn("import " + self.module + "\n", query.kwargs["input"])
            self.assertNotIn(row["theorem"], query.kwargs["input"])
            execute.return_value.stdout = "unexpected diagnostic"
            with self.assertRaises(ValueError):
                sc.witness_article_advisories(Path(tmp), [path.name])

    def load_real_fixture(self):
        fixture_path = Path(__file__).resolve().parent / "fixtures" / "witness_article_discovery.json"
        return json.loads(fixture_path.read_text(encoding="utf-8"))

    def run_pure_fixture(self, rows, discovery):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "contract.json"
            path.write_text(json.dumps(rows), encoding="utf-8")
            with patch.object(sc, "_witness_discovery", return_value=discovery) as query, \
                    patch("subprocess.run", side_effect=AssertionError("fixture test must not spawn subprocess")) as run_mock:
                result = sc.witness_article_advisories(Path(tmp), ["contract.json"])
            query.assert_called_once_with(Path(tmp), sorted({r["module"] for r in rows if r["module"].startswith("CnLaw.Semantics.")}))
            run_mock.assert_not_called()
            return result

    def test_real_discovery_fixture_matches_recorded_live_result_without_lake(self):
        fixture = self.load_real_fixture()
        discovery = fixture["discovery"]
        scope_rows = [it for it in discovery if it["kind"] in ("scope", "value")]
        self.assertTrue(any(isinstance(it["article"], int) for it in scope_rows))
        self.assertTrue(any(isinstance(it.get("suffix"), int) and it["suffix"] != 0 for it in scope_rows))
        for it in scope_rows:
            self.assertIsInstance(it["article"], (int, str))
            self.assertIsInstance(it["suffix"], int)
            self.assertIn(".", it["declaration"])
            for name in it["models"]:
                self.assertIn(".", name)
        expected = fixture["expected"]
        result = self.run_pure_fixture(fixture["rows"], discovery)
        self.assertEqual((result[0], result[1], result[2]), (expected["checked"], expected["unresolved"], expected["warnings"]))
        self.assertGreater(result[0], 0)
        self.assertGreaterEqual(result[1], 1)
        self.assertTrue(any("37_1" in w for w in result[2]))

    def test_real_fixture_detects_short_name_format_mismatch(self):
        fixture = self.load_real_fixture()
        baseline = self.run_pure_fixture(fixture["rows"], fixture["discovery"])
        self.assertGreater(baseline[0], 0)

        short_models = []
        for item in fixture["discovery"]:
            copied = json.loads(json.dumps(item, ensure_ascii=False))
            if copied.get("kind") in ("scope", "value"):
                copied["declaration"] = copied["declaration"].split(".")[-1]
                copied["models"] = [name.split(".")[-1] for name in copied.get("models", [])]
            short_models.append(copied)
        self.assertEqual(self.run_pure_fixture(fixture["rows"], short_models), (0, len(fixture["rows"]), []))

    def test_real_fixture_numeric_suffix_composition_is_required(self):
        fixture = self.load_real_fixture()
        suffix_clean_rows = [r for r in fixture["rows"] if "_" in r["article"] and self.run_pure_fixture([r], fixture["discovery"]) == (1, 0, [])]
        self.assertTrue(suffix_clean_rows)
        for row in suffix_clean_rows:
            stripped = dict(row, article=row["article"].split("_")[0])
            checked, unresolved, warnings = self.run_pure_fixture([stripped], fixture["discovery"])
            self.assertEqual((checked, unresolved, len(warnings)), (1, 0, 1))


if __name__ == "__main__":
    unittest.main()
