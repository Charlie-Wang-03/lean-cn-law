"""Offline unit tests for incremental theorem-map mapping-binding checks (`theorem_map_build.py --check-topic`)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import theorem_map_build as tmb  # noqa: E402


def _setup_sandbox(root: Path) -> None:
    (root / "CnLaw" / "Semantics" / "Administrative" / "OtherLaw").mkdir(parents=True, exist_ok=True)
    (root / "CnLaw" / "Semantics" / "Ecology" / "DemoLaw").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "mapping" / "ecology").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "en" / "mapping" / "ecology").mkdir(parents=True, exist_ok=True)
    (root / "data" / "semantic_coverage").mkdir(parents=True, exist_ok=True)

    # Pre-existing law on main with a generic short theorem name `cooperation_iff`
    (root / "CnLaw" / "Semantics" / "Administrative" / "OtherLaw" / "Basic.lean").write_text(
        "namespace CnLaw.Semantics.OtherLaw\n"
        "theorem cooperation_iff : True := trivial\n"
        "end CnLaw.Semantics.OtherLaw\n",
        encoding="utf-8",
        newline="\n",
    )
    # New topic PR Lean module whose namespace intentionally differs from its file path (like PR #2559)
    (root / "CnLaw" / "Semantics" / "Ecology" / "DemoLaw" / "Rules.lean").write_text(
        "namespace CnLaw.Semantics.DemoLaw\n"
        "theorem rule_iff : True := trivial\n"
        "theorem boundary_negated_iff : True := trivial\n"
        "end CnLaw.Semantics.DemoLaw\n",
        encoding="utf-8",
        newline="\n",
    )
    (root / "data" / "semantic_coverage" / "demo-law.json").write_text(
        json.dumps(
            [
                {
                    "law_id": "cn_07_017",
                    "article": "7",
                    "module": "CnLaw.Semantics.Ecology.DemoLaw.Rules",
                    "theorem": "CnLaw.Semantics.DemoLaw.rule_iff",
                },
                {
                    "law_id": "cn_07_017",
                    "article": "8",
                    "module": "CnLaw.Semantics.Ecology.DemoLaw.Rules",
                    "theorem": "CnLaw.Semantics.DemoLaw.boundary_negated_iff",
                },
            ],
            ensure_ascii=False,
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )


class TopicMappingBindingTests(unittest.TestCase):
    def test_valid_explicit_module_and_namespace_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_sandbox(root)
            (root / "docs" / "mapping" / "ecology" / "demo-law.md").write_text(
                "# 示例法映射\n\n"
                "模块 `CnLaw.Semantics.Ecology.DemoLaw.Rules`，命名空间 `CnLaw.Semantics.DemoLaw`。\n\n"
                "| 条款 | 定理 | 说明 |\n"
                "|---|---|---|\n"
                "| 第7条 | `rule_iff` | 核验第七条全部核心要件与成立条件 |\n"
                "| 第8条 | `boundary_negated_iff` | 核验第八条否定与未定边界情形 |\n\n"
                "复验：`python scripts/verify_all.py --stage topic --base origin/main`\n",
                encoding="utf-8",
                newline="\n",
            )
            (root / "docs" / "en" / "mapping" / "ecology" / "demo-law.md").write_text(
                "# Demo Law Mapping\n\n"
                "Module `CnLaw.Semantics.Ecology.DemoLaw.Rules`, Namespace `CnLaw.Semantics.DemoLaw`.\n",
                encoding="utf-8",
                newline="\n",
            )
            errors, summary = tmb.check_topic_mapping_bindings(
                root,
                "HEAD",
                changed_paths=[
                    "CnLaw/Semantics/Ecology/DemoLaw/Rules.lean",
                    "docs/mapping/ecology/demo-law.md",
                    "docs/en/mapping/ecology/demo-law.md",
                    "data/semantic_coverage/demo-law.json",
                ],
            )
            self.assertEqual(errors, [])
            self.assertEqual(summary["bound_by_doc"]["docs/mapping/ecology/demo-law.md"], 2)

    def test_missing_scope_lead_and_cross_law_theft_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_sandbox(root)
            # Mimics PR #2566: bare backticks without `模块`/`命名空间` lead keyword
            (root / "docs" / "mapping" / "ecology" / "demo-law.md").write_text(
                "# 示例法映射\n\n"
                "`CnLaw.Semantics.Ecology.DemoLaw.Rules` / `CnLaw.Semantics.DemoLaw`\n\n"
                "| 条款 | 定理 | 说明 |\n"
                "|---|---|---|\n"
                "| 第7条 | `cooperation_iff` | 跨法短名碰撞并错误覆盖了其他法律的定理 |\n",
                encoding="utf-8",
                newline="\n",
            )
            errors, _ = tmb.check_topic_mapping_bindings(
                root,
                "HEAD",
                changed_paths=[
                    "CnLaw/Semantics/Ecology/DemoLaw/Rules.lean",
                    "docs/mapping/ecology/demo-law.md",
                    "data/semantic_coverage/demo-law.json",
                ],
            )
            self.assertTrue(any("missing explicit scope declaration" in e for e in errors), errors)
            self.assertTrue(any("not bound by any Chinese mapping doc" in e for e in errors), errors)

    def test_module_path_without_actual_namespace_catches_zero_bindings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_sandbox(root)
            # Mimics PR #2559: declares file module path, omits shorter Lean namespace -> 0 bindings
            (root / "docs" / "mapping" / "ecology" / "demo-law.md").write_text(
                "# 示例法映射\n\n"
                "模块 `CnLaw.Semantics.Ecology.DemoLaw.Rules`。\n\n"
                "| 条款 | 定理 | 说明 |\n"
                "|---|---|---|\n"
                "| 第7条 | `rule_iff` | 核验第七条全部核心要件与成立条件 |\n"
                "| 第8条 | `boundary_negated_iff` | 核验第八条否定与未定边界情形 |\n",
                encoding="utf-8",
                newline="\n",
            )
            errors, summary = tmb.check_topic_mapping_bindings(
                root,
                "HEAD",
                changed_paths=[
                    "CnLaw/Semantics/Ecology/DemoLaw/Rules.lean",
                    "docs/mapping/ecology/demo-law.md",
                    "data/semantic_coverage/demo-law.json",
                ],
            )
            self.assertEqual(summary["bound_by_doc"]["docs/mapping/ecology/demo-law.md"], 0)
            self.assertTrue(any("bound 0 theorems" in e and "CnLaw.Semantics.DemoLaw" in e for e in errors), errors)

    def test_missing_base_flag_and_raw_defect_enum_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_sandbox(root)
            (root / "docs" / "mapping" / "ecology" / "demo-law.md").write_text(
                "# 示例法映射\n\n"
                "模块 `CnLaw.Semantics.Ecology.DemoLaw.Rules`，命名空间 `CnLaw.Semantics.DemoLaw`。\n\n"
                "| 条款 | 定理 | 说明 |\n"
                "|---|---|---|\n"
                "| 第7条 | `rule_iff` | 属于 interpretiveGap 待补规范空白情形 |\n"
                "| 第8条 | `boundary_negated_iff` | 核验第八条否定与未定边界情形 |\n\n"
                "复验：`python scripts/verify_all.py --stage topic`\n",
                encoding="utf-8",
                newline="\n",
            )
            errors, _ = tmb.check_topic_mapping_bindings(
                root,
                "HEAD",
                changed_paths=[
                    "CnLaw/Semantics/Ecology/DemoLaw/Rules.lean",
                    "docs/mapping/ecology/demo-law.md",
                    "data/semantic_coverage/demo-law.json",
                ],
            )
            self.assertTrue(any("missing `--base origin/main`" in e for e in errors), errors)
            self.assertTrue(any("interpretiveGap" in e for e in errors), errors)


class TopicMappingFenceHygieneTests(unittest.TestCase):
    """Raw-English-enum hygiene must follow CommonMark 4.5 fenced code block boundaries."""

    _PREAMBLE = (
        "# 示例法映射\n\n"
        "模块 `CnLaw.Semantics.Ecology.DemoLaw.Rules`，命名空间 `CnLaw.Semantics.DemoLaw`。\n\n"
        "| 条款 | 定理 | 说明 |\n"
        "|---|---|---|\n"
        "| 第7条 | `rule_iff` | 核验第七条核心要件 |\n"
        "| 第8条 | `boundary_negated_iff` | 核验第八条否定情形 |\n\n"
    )

    def _raw_enum_errors(self, body: str) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_sandbox(root)
            (root / "docs" / "mapping" / "ecology" / "demo-law.md").write_text(
                self._PREAMBLE + body, encoding="utf-8", newline="\n",
            )
            errors, _ = tmb.check_topic_mapping_bindings(
                root,
                "HEAD",
                changed_paths=[
                    "CnLaw/Semantics/Ecology/DemoLaw/Rules.lean",
                    "docs/mapping/ecology/demo-law.md",
                    "data/semantic_coverage/demo-law.json",
                ],
            )
            return [e for e in errors if "raw English defect enum" in e]

    def test_nested_backtick_and_tilde_fences_do_not_flag_enums(self) -> None:
        body = (
            "````markdown\n"
            "```\n"
            "围栏示例提及 legislativeDefect\n"
            "```\n"
            "````\n\n"
            "~~~~text\n"
            "```\n"
            "围栏示例提及 interpretiveGap\n"
            "```\n"
            "~~~~\n"
        )
        self.assertEqual(self._raw_enum_errors(body), [])

    def test_short_closing_fence_does_not_end_a_longer_fence(self) -> None:
        body = (
            "````\n"
            "四反引号围栏内 constructiveLeave\n"
            "```\n"
            "短闭合符之后仍属围栏 interpretiveGap\n"
            "````\n"
            "围栏外的 legislativeDefect 仍须报告\n"
        )
        errors = self._raw_enum_errors(body)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("legislativeDefect", errors[0])

    def test_four_space_indented_marker_does_not_open_a_fence(self) -> None:
        body = "    ```\n围栏外的 legislativeDefect 仍须报告\n"
        errors = self._raw_enum_errors(body)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("legislativeDefect", errors[0])


class TopicMappingRelativeLinkTests(unittest.TestCase):
    def _git(self, root: Path, *args: str) -> str:
        return subprocess.check_output(
            [
                "git", "-C", str(root), "-c", "user.name=Fixture", "-c",
                "user.email=t@example.org", "-c", "commit.gpgSign=false", *args,
            ],
            text=True,
        ).strip()

    def _commit(self, root: Path, rel_paths: list[str], message: str) -> str:
        if rel_paths:
            self._git(root, "add", "--", *rel_paths)
        self._git(root, "commit", "-qm", message)
        return self._git(root, "rev-parse", "HEAD")

    def test_pr3778_broken_json_link_caught_by_both_entry_points(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/en/mapping/civil-commercial").mkdir(parents=True)
            (root / "data/semantic_coverage").mkdir(parents=True)
            (root / "data/semantic_coverage/consumer-rights-chapter2.json").write_text("[]\n", encoding="utf-8")
            self._git(root, "init", "-q")
            base = self._commit(root, ["data/semantic_coverage/consumer-rights-chapter2.json"], "base")

            rel = "docs/en/mapping/civil-commercial/consumer-rights-chapter2.md"
            bad_doc = "# 映射\n\n见 [覆盖分片](../../../data/semantic_coverage/consumer-rights-chapter2.json)。\n"
            (root / rel).write_text(bad_doc, encoding="utf-8", newline="\n")

            link_errors = tmb.mapping_relative_link_errors(root, base)
            self.assertEqual(len(link_errors), 1, link_errors)
            self.assertIn("broken relative Markdown link", link_errors[0])
            self.assertIn("../../../data/semantic_coverage/consumer-rights-chapter2.json", link_errors[0])

            tmb_errors, _ = tmb.check_topic_mapping_bindings(root, base, changed_paths=[rel])
            self.assertEqual(len(tmb_errors), 1, tmb_errors)
            self.assertIn("broken relative Markdown link", tmb_errors[0])

            good_doc = bad_doc.replace("../../../data/", "../../../../data/")
            (root / rel).write_text(good_doc, encoding="utf-8", newline="\n")
            self.assertEqual(tmb.mapping_relative_link_errors(root, base), [])
            tmb_errors_after, _ = tmb.check_topic_mapping_bindings(root, base, changed_paths=[rel])
            self.assertEqual(tmb_errors_after, [])

    def test_ratchet_allows_legacy_debt_but_rejects_new_and_outside_links(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/mapping/ecology").mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/mapping/ecology/demo.md"
            (root / rel).write_text("- [历史旧链](../../../legacy-missing.md)\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel], "base with legacy broken link")

            (root / rel).write_text(
                "- [历史旧链](../../../legacy-missing.md)\n\n补一段不含链接的说明。\n",
                encoding="utf-8", newline="\n",
            )
            self.assertEqual(tmb.mapping_relative_link_errors(root, base), [])

            (root / rel).write_text(
                (root / rel).read_text(encoding="utf-8") + "- [新增死链](../../../brand-new.json)\n",
                encoding="utf-8", newline="\n",
            )
            errors = tmb.mapping_relative_link_errors(root, base)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("brand-new.json", errors[0])
            self.assertNotIn("legacy-missing.md", errors[0])

            (root / rel).write_text(
                (root / rel).read_text(encoding="utf-8") + "- [越界](../../../../../../outside-repo.md)\n",
                encoding="utf-8", newline="\n",
            )
            errors_two = tmb.mapping_relative_link_errors(root, base)
            self.assertEqual(len(errors_two), 2, errors_two)
            self.assertTrue(any("outside repository root" in e for e in errors_two), errors_two)

            (root / rel).write_text("全部修复，无死链。\n", encoding="utf-8", newline="\n")
            self.assertEqual(tmb.mapping_relative_link_errors(root, base), [])

    def test_urls_anchors_code_and_comments_ignored_while_valid_links_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc_dir = root / "docs/mapping/ecology"
            doc_dir.mkdir(parents=True)
            rel = "docs/mapping/ecology/links.md"
            (doc_dir / "target.md").write_text("ok\n", encoding="utf-8")
            (doc_dir / "same dir.md").write_text("ok\n", encoding="utf-8")
            (doc_dir / "target x.md").write_text("ok\n", encoding="utf-8")
            (doc_dir / "file(1).md").write_text("ok\n", encoding="utf-8")
            body = "\n".join([
                "[https](https://example.com/missing.md) [HTTPS](HTTPS://example.com/a)",
                "[mailto](mailto:a@example.org) [tel](tel:123) [ftp](ftp://example.com/a)",
                "[锚点](#本地锚点) [协议相对](//cdn.example.com/a) [站点根](/docs/index.html)",
                "[带片段](target.md#第一节) [带查询](target.md?x=1#f)",
                "[带标题](target.md \"标题文字\") [尖括号带标题](<same dir.md> '标题')",
                "[尖括号空格](<same dir.md>) [百分号](target%20x.md) [括号](file(1).md)",
                "",
                "```markdown",
                "[围栏内死链](fenced-missing.md)",
                "```",
                "~~~~",
                "[波浪围栏死链](tilde-missing.md)",
                "~~~~",
                "`[行内代码死链](inline-code-missing.md)`",
                "`` ` `` `[双反引号死链](double-code-missing.md)`",
                "[有效引用式][ref-ok]",
                "[ref-ok]: target.md",
                "[ref-ext]: https://example.com/doc",
                "[^脚注]: 这是一段脚注说明而非链接目标",
                "[失效引用式][ref-bad]",
                "<!-- [单行注释死链](comment-missing.md) -->",
                "<!--",
                "[多行注释死链](multi-comment-missing.md)",
                "-->",
                "    [缩进代码死链](indent-missing.md)",
                "\t[Tab 死链](tab-missing.md)",
                "",
            ])
            (root / rel).write_text(body, encoding="utf-8", newline="\n")
            self.assertGreater(len(tmb.extract_mapping_link_targets(body)), 5)
            self.assertEqual(tmb.mapping_relative_link_errors(root, None, [rel]), [])
            (root / rel).write_text(body + "\n[ref-bad]: missing-ref-def.md\n", encoding="utf-8", newline="\n")
            ref_errors = tmb.mapping_relative_link_errors(root, None, [rel])
            self.assertEqual(len(ref_errors), 1, ref_errors)
            self.assertIn("missing-ref-def.md", ref_errors[0])

    def test_build_site_check_mapping_relative_links_modes_and_ratchet(self) -> None:
        import build_site

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/mapping/ecology").mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/mapping/ecology/a.md"
            (root / rel).write_text("[死链](missing.md)\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel], "base")

            self.assertEqual(build_site.check_mapping_relative_links(root, base), [])
            full_errors = build_site.check_mapping_relative_links(root, None)
            self.assertEqual(len(full_errors), 1, full_errors)

            (root / rel).write_text("[修复后](ok.md)\n", encoding="utf-8", newline="\n")
            (root / "docs/mapping/ecology/ok.md").write_text("ok\n", encoding="utf-8")
            self.assertEqual(build_site.check_mapping_relative_links(root, None), [])

    def _assert_both_entry_counts(
        self, root: Path, base: str, expected_inc: int, expected_full: int
    ) -> None:
        import build_site

        tmb_errors, _ = tmb.check_topic_mapping_bindings(root, base)
        self.assertEqual(len(tmb_errors), expected_inc, tmb_errors)
        bs_inc = build_site.check_mapping_relative_links(root, base)
        self.assertEqual(len(bs_inc), expected_inc, bs_inc)
        bs_full = build_site.check_mapping_relative_links(root, None)
        self.assertEqual(len(bs_full), expected_full, bs_full)
        tmb_full = tmb.mapping_relative_link_errors(root, None)
        self.assertEqual(len(tmb_full), expected_full, tmb_full)

    def test_only_matching_backtick_runs_hide_links(self) -> None:
        body = "\n\n".join([
            "Lone ` [a](one.md) ``[code](hidden.md)`` [b](two.md)",
            "Long `` [c](three.md) `[code](hidden.md)`",
            "`One `` [code](hidden.md) `` close` [d](four.md)",
            r"\` [e](five.md) `[code](hidden.md)`",
            r"\\`[code](hidden.md)` [f](six.md)",
            "`[code](hidden.md)\nnext line` [g](seven.md)",
            "    ` [code](hidden.md)\n[h](eight.md) `",
            "<!-- ` -->\n[i](nine.md) `",
        ])
        self.assertEqual(tmb.extract_mapping_link_targets(body), [
            (1, "one.md"), (1, "two.md"), (3, "three.md"), (5, "four.md"),
            (7, "five.md"), (9, "six.md"), (12, "seven.md"), (15, "eight.md"), (18, "nine.md"),
        ])

    def test_continued_definitions_preserve_titles_and_following_targets(self) -> None:
        body = "\n".join([
            r"[one]: data\(1\).md '`label`'",
            "[two]:",
            "    <long path.md>",
            '    "`title`"',
            "[three]: last.md",
            "[four]:",
            "  leaf.md (title)",
            '"[prose](visible.md)"',
        ])
        self.assertEqual(tmb.extract_mapping_link_targets(body), [
            (1, "data(1).md"), (3, "long path.md"), (5, "last.md"), (7, "leaf.md"), (8, "visible.md"),
        ])

    def test_reference_destination_must_immediately_follow_a_definition(self) -> None:
        body = "\n\n".join([
            "[blank]:\n\nnot-a-target.md",
            "[^note]:\nfootnote.md",
            "    [code]:\nindented.md",
            "    --> [code](indented.md)",
            "```\n[fenced]:\ninside.md\n```",
            "<!--\n[comment]:\ninside.md\n-->",
            "[end]:\n<!-- break -->\nnot-a-target.md",
            "[span]:\n`code.md`",
            "[paragraph]:\nordinary prose continues",
            "paragraph\n[interruption]:\nnot-a-target.md",
            "[unbalanced]:\nnot(a-path.md",
            "[bad title]:\n<not a path.md> extra text",
            "[inline]:\n[real](visible.md)",
        ])
        self.assertEqual(tmb.extract_mapping_link_targets(body), [(len(body.splitlines()), "visible.md")])

    def test_reference_definitions_after_thematic_breaks_and_footnotes(self) -> None:
        body = "\n".join([
            "Intro paragraph.",
            "",
            "---",
            "[dash]: dash.md",
            "***",
            "[star]: star.md",
            "___",
            "[under]: under.md",
            "  - - -",
            "[spaced]: spaced.md",
            "Heading",
            "---",
            "[after-setext]: setext.md",
            "note[^1]",
            "",
            "[^1]: footnote body",
            "[after-footnote]: foot.md",
            "--",
            "[not-a-def]: mid.md",
        ])
        self.assertEqual(tmb.extract_mapping_link_targets(body), [
            (4, "dash.md"),
            (6, "star.md"),
            (8, "under.md"),
            (10, "spaced.md"),
            (13, "setext.md"),
            (17, "foot.md"),
        ])

    def test_unclosed_ticks_and_continued_destinations_in_both_checks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = "docs/mapping/economic/doc.md"
            doc = root / rel
            doc.parent.mkdir(parents=True)
            self._git(root, "init", "-q")
            old = "[old]:\n  legacy.md\n\n"
            doc.write_text(old, encoding="utf-8")
            base = self._commit(root, [rel], "legacy reference")
            body = old + (
                "Literal ` [inline](one.md)\n\n"
                "  [two]: \t\n    <two docs.md> \"Title\"\n"
                "[three]:\n\tthree(1).md 'Title'\n"
            )
            doc.write_text(body, encoding="utf-8")
            self.assertEqual(tmb.extract_mapping_link_targets(body), [
                (2, "legacy.md"), (4, "one.md"), (7, "two docs.md"), (9, "three(1).md"),
            ])
            self._assert_both_entry_counts(root, base, expected_inc=3, expected_full=4)
            for name in ("one.md", "two docs.md", "three(1).md"):
                (doc.parent / name).touch()
            self._assert_both_entry_counts(root, base, expected_inc=0, expected_full=1)

    def test_deleted_directory_and_literal_child_are_both_new_breaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = "docs/en/mapping/economic/doc.md"
            doc = root / rel
            folder = doc.parent / "sources"
            folder.mkdir(parents=True)
            self._git(root, "init", "-q")
            doc.write_text("[folder](sources/)\n[file](sources/law%5B1%5D.json)\n", encoding="utf-8")
            (folder / "law[1].json").touch()
            (folder / "law1.json").touch()
            base = self._commit(root, [rel, "docs/en/mapping/economic/sources"], "directory with siblings")
            requested = {"docs/en/mapping/economic/sources", "docs/en/mapping/economic/sources/law[1].json"}
            self.assertEqual(tmb._base_tree_existing_paths(root, base, requested), requested)
            doc.write_text(doc.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            (folder / "law[1].json").unlink()
            self._assert_both_entry_counts(root, base, expected_inc=1, expected_full=1)
            (folder / "law1.json").unlink()
            folder.rmdir()
            self._assert_both_entry_counts(root, base, expected_inc=2, expected_full=2)

    def test_b1_same_line_broken_links_consumed_by_occurrence_count(self) -> None:
        import build_site  # noqa: F401

        for label, new_line in (
            ("different targets on one line", "[新](b.md) [旧](a.md)\n"),
            ("duplicate target twice on one line", "[新](a.md) [旧](a.md)\n"),
        ):
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "docs/en/mapping/economic").mkdir(parents=True)
                self._git(root, "init", "-q")
                rel = "docs/en/mapping/economic/links.md"
                (root / rel).write_text("[旧](a.md)\n", encoding="utf-8", newline="\n")
                base = self._commit(root, [rel], "base with one legacy broken link")

                (root / rel).write_text(new_line, encoding="utf-8", newline="\n")
                self._commit(root, [rel], "second commit")

                self._assert_both_entry_counts(root, base, expected_inc=1, expected_full=2)

    def test_b2_base_existence_checked_against_base_git_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc_dir = root / "docs/en/mapping/economic"
            doc_dir.mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/en/mapping/economic/doc.md"
            target_rel = "docs/en/mapping/economic/file.json"
            (doc_dir / "file.json").write_text("{}\n", encoding="utf-8")
            (root / rel).write_text("[ok](file.json)\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel, target_rel], "base with existing target")

            (doc_dir / "file.json").unlink()
            (root / rel).write_text("[still](file.json)\n", encoding="utf-8", newline="\n")
            self._git(root, "add", "-u", "--", rel, target_rel)
            self._commit(root, [], "remove target and reword link")

            self._assert_both_entry_counts(root, base, expected_inc=1, expected_full=1)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/en/mapping/economic").mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/en/mapping/economic/doc.md"
            (root / rel).write_text("[旧](file.json)\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel], "base already missing target")

            (root / rel).write_text("[新文字](file.json)\n", encoding="utf-8", newline="\n")
            self._commit(root, [rel], "reword legacy broken link")

            self._assert_both_entry_counts(root, base, expected_inc=0, expected_full=1)

    def test_b3_cross_directory_rename_destination_checked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            eco = root / "docs/en/mapping/economic"
            tax = root / "docs/en/mapping/tax"
            eco.mkdir(parents=True)
            tax.mkdir(parents=True)
            self._git(root, "init", "-q")
            src_rel = "docs/en/mapping/economic/probe.md"
            dst_rel = "docs/en/mapping/tax/probe.md"
            target_rel = "docs/en/mapping/economic/file.json"
            (eco / "file.json").write_text("{}\n", encoding="utf-8")
            (eco / "probe.md").write_text("# Probe\n\nSee [data](file.json).\n", encoding="utf-8")
            base = self._commit(root, [src_rel, target_rel], "base")

            self._git(root, "mv", src_rel, dst_rel)
            self._commit(root, [], "rename doc only")

            self.assertIn(dst_rel, tmb._topic_changed_paths(root, base))
            self._assert_both_entry_counts(root, base, expected_inc=1, expected_full=1)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            eco = root / "docs/en/mapping/economic"
            tax = root / "docs/en/mapping/tax"
            eco.mkdir(parents=True)
            tax.mkdir(parents=True)
            self._git(root, "init", "-q")
            src_rel = "docs/en/mapping/economic/probe.md"
            dst_rel = "docs/en/mapping/tax/probe.md"
            src_target = "docs/en/mapping/economic/file.json"
            dst_target = "docs/en/mapping/tax/file.json"
            (eco / "file.json").write_text("{}\n", encoding="utf-8")
            (eco / "probe.md").write_text("# Probe\n\nSee [data](file.json).\n", encoding="utf-8")
            base = self._commit(root, [src_rel, src_target], "base")

            self._git(root, "mv", src_rel, dst_rel)
            self._git(root, "mv", src_target, dst_target)
            self._commit(root, [], "rename doc together with target")

            self._assert_both_entry_counts(root, base, expected_inc=0, expected_full=0)

    def test_b4_indented_comment_close_and_escaped_open_bracket(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/en/mapping/economic").mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/en/mapping/economic/comment.md"
            (root / rel).write_text("placeholder\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel], "base")

            body = "<!-- note\n    -->\n[新](c.md)\n"
            (root / rel).write_text(body, encoding="utf-8", newline="\n")
            self._commit(root, [rel], "comment closed on indented line")

            self.assertEqual(tmb.extract_mapping_link_targets(body), [(3, "c.md")])
            import build_site

            tmb_errors, _ = tmb.check_topic_mapping_bindings(root, base)
            self.assertEqual(len(tmb_errors), 1, tmb_errors)
            self.assertIn(f"{rel}:3:", tmb_errors[0])
            bs_errors = build_site.check_mapping_relative_links(root, base)
            self.assertEqual(len(bs_errors), 1, bs_errors)
            self.assertIn(f"{rel}:3:", bs_errors[0])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "docs/en/mapping/economic").mkdir(parents=True)
            self._git(root, "init", "-q")
            rel = "docs/en/mapping/economic/escaped.md"
            (root / rel).write_text("placeholder\n", encoding="utf-8", newline="\n")
            base = self._commit(root, [rel], "base")

            (root / rel).write_text("\\[text](missing.md)\n", encoding="utf-8", newline="\n")
            self._commit(root, [rel], "escaped opening bracket")

            self._assert_both_entry_counts(root, base, expected_inc=0, expected_full=0)
            (root / rel).write_text("\\\\[text](even.md)\n", encoding="utf-8", newline="\n")
            self.assertEqual(len(tmb.mapping_relative_link_errors(root, None, [rel])), 1)


if __name__ == "__main__":
    unittest.main()
