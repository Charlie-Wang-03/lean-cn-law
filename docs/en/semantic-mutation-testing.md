# Semantic Proof Mutation Testing for Lean 4 Legal Models

[Mutation engine](../../scripts/semantic_mutation_check.py) · [8-department benchmark report](../../reports/semantic_mutation_benchmark.md) · [Benchmark JSON](../../results/semantic_mutation/benchmark.json) · [Unit tests](../../scripts/tests/test_semantic_mutation_check.py) · [中文](../semantic-mutation-testing.md)

In [Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739), community contributor `@zaenzhang` raised a foundational question for legal formalization: **if a key statutory condition in a Lean 4 legal model is altered—even enough to change the final legal calculation—will the existing Lean proofs catch it?**

Using Article 19 of the *Labor Contract Law* (`maxProbationMonths`) as a concrete witness, flipping a single operator from `if m < 3 then 0` to `if m ≤ 3 then 0` shifts the statutory probation cap for an exact three-month fixed-term contract from 1 month to 0 months and raises downstream Article 83 overrun compensation from RMB 0 to RMB 8,000, yet every theorem in both the upstream and downstream modules still compiles cleanly. Existing upstream theorems anchored the 35/36-month cliff without pinning the 3-month floor, while downstream theorems reused `maxProbationMonths` directly so the altered intermediate value propagated silently.

To turn that insight into a repeatable engineering safeguard, the repository provides a deterministic **Lean 4 semantic proof mutation-testing framework** ([`scripts/semantic_mutation_check.py`](../../scripts/semantic_mutation_check.py)) alongside an authentic Lean 4.36.0 benchmark spanning all **8 PRC legal departments**.

## 1. Design Principles: Model-Only, Zero-Residue Isolation, Honest Classification

1. **Strict `def`-vs-`theorem` scope isolation**: A balanced Lean 4 lexer masks line comments (`--`), nested block comments (`/- ... -/`), docstrings (`/-- ... -/`), string literals, and character literals (while preserving prime identifiers such as `x'` and `sv'`). Top-level declarations are segmented cleanly so mutations apply **exclusively inside `def` and `abbrev` bodies** (strictly after top-level `:=` or the first pattern-match `|`), never inside `theorem`, `lemma`, `example`, `structure`, `inductive`, type signatures, or display-only `IO`/`String` helpers.
2. **Four structured legal-domain mutation operator families**:
   - `comparison_flip`: flips `<`↔`≤` and `>`↔`≥` to test whether statutory inclusive/exclusive endpoints ("以上 / 以下 / 不满 / 超过") are truly constrained by theorems.
   - `threshold_perturb`: perturbs statutory counts, durations, and monetary thresholds by `+1` / `-1`, shifts percentage/rate multipliers (such as `80%` or `3%`), and tests `0 → 1` on zero-value statutory guards (`gainFen = 0`).
   - `guard_branch_swap`: swaps boolean/propositional connectives (`&&`↔`||`, `∧`↔`∨`) and inverts balanced `if ... then ... else ...` branches.
   - `option_branch_omit`: degrades `some <expr>` returns to `none`, drops individual constructors from multi-branch or-patterns when a wildcard fallback exists (such as dropping one statutory applicant from an Article 110 list), and collapses pattern-match arms onto a closed fallback return value.
3. **Zero in-place repository mutation & isolated downstream `.olean` checks**: The engine never edits files inside the repository. Every mutant compiles inside an ephemeral temporary directory via `lake env lean`. When `--check-downstream` is enabled, surviving mutants are compiled into a temporary `.olean` placed inside a read-only symlink mirror of `.lake/build/lib/lean` and passed via `LEAN_PATH` inside `lake env sh`, verifying all direct downstream importers without touching `.lake/build`.
4. **Honest 3-way classification (no inflated kill rates)**:
   - `KILLED`: the mutated `def` elaborates cleanly as a valid alternative legal rule, and existing theorems (locally or in direct downstream importers) reject it. Exact rejecting theorem names are recorded.
   - `SURVIVED`: the mutated model compiles cleanly alongside all checked local and downstream theorems—raising an explicit **weak theorem-coverage alert**.
   - `INVALID`: the mutation triggers a syntax, type, elaboration, or termination error inside a definition, times out, or hits an environment artifact error. `INVALID` mutants are excluded from the valid denominator (`valid_total = KILLED + SURVIVED`) so broken code never inflates the kill rate.

## 2. Empirical Findings Across All 8 PRC Legal Departments

Running [`scripts/semantic_mutation_check.py`](../../scripts/semantic_mutation_check.py) under Lean 4.36.0 (baseline commit `3c7ceb62ab78`) with deterministic stratified selection (up to 24 mutants per module; 167 selected from 708 candidates across 8 flagship modules, with `--check-downstream` enabled) produced the following real measurements (see the full [benchmark report](../../reports/semantic_mutation_benchmark.md)):

- **Overall valid kill rate**: **`135 / 167` (`80.8%`)**, with **`32` `SURVIVED`** alerts and **`0` `INVALID`** mutants (every single generated mutant elaborated as a well-typed alternative legal rule).
- **A clear empirical divide**:
  - All 4 flagship modules written under the repository's explicit **anti-vacuity concrete anchor + bidirectional `iff` boundary** discipline achieved a **`100.0%` kill rate (`71 / 71`)**: Civil & Commercial [`Bankruptcy/Basic.lean`](../../CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean) (`24/24`), Administrative [`LateSurcharge.lean`](../../CnLaw/Semantics/Administrative/AdministrativePenalty/LateSurcharge.lean) (`11/11`), Criminal [`SentenceMerge.lean`](../../CnLaw/Semantics/Criminal/Sentencing/SentenceMerge.lean) (`21/21`), and Procedural [`AppealPeriods.lean`](../../CnLaw/Semantics/Procedural/CivilProcedure/AppealPeriods.lean) (`15/15`).
  - The remaining 4 modules exposed **32 actionable coverage gaps**: Constitutional [`RecordReview.lean`](../../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean) (`17/24`, `70.8%`), Economic [`IncomeTax.lean`](../../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean) (`13/24`, `54.2%`), Social [`LaborContract/Basic.lean`](../../CnLaw/Semantics/Social/LaborContract/Basic.lean) (`19/24`, `79.2%`), and Ecology [`Ecological.lean`](../../CnLaw/Findings/NationalAudit/Ecological.lean) (`15/24`, `62.5%`).
- **Notable surviving mutants automatically surfaced**:
  1. **Exact reproduction of Discussion `#1739` (`social-03`)**: flipping `<` → `≤` in `maxProbationMonths` ([`LaborContract/Basic.lean#L43`](../../CnLaw/Semantics/Social/LaborContract/Basic.lean#L43)) survived both local compilation and all 3 direct downstream importers (including `ProbationOverrun.lean`).
  2. **Omitted statutory actors and contract classes (`social-05`, `constitutional-01`, `constitutional-03`)**: collapsing the open-ended 6-month probation branch (`.openEnded => 6 → 0`), dropping `.admin` regulations from Article 110 `ordinaryReviewTarget`, or dropping `.stateCouncil` from Article 110 `requestBody` all went undetected.
  3. **Unanchored boundaries, rates, and multipliers (`social-11`, `economic-01..05, 16`, `ecology-05, 09–12`)**: flipping Art. 47(1)'s 6-month severance rounding guard (`rem ≥ 6 → rem > 6`), shifting the 80% labor-service income factor (`80 → 85`), collapsing all three rent-deduction tiers to zero, shifting the RMB 60,000 standard deduction (`6_000_000 → 6_000_001`), and perturbing ecological penalty multipliers whose proofs checked only monotonicity or zero-base collapse.

## 3. Role Within Defense-in-Depth: What Mutation Testing Catches and Cannot Catch

As `@zaenzhang` highlighted in Section 3 of Discussion `#1739`, mutation testing directly measures whether **existing proofs actually constrain the legal conditions present in a model**. It cannot by itself detect **shared omission**, where both the model definition and every theorem omit a statutory prerequisite from the outset (such as omitting the "minor dispute" condition from Article 165 of the *Civil Procedure Law*).

Semantic mutation testing therefore pairs with the repository's complementary safeguards:

| Verification Layer | Primary Question Answered | Repository Mechanism |
|---|---|---|
| **Semantic mutation testing (this guide)** | Do existing Lean proofs truly pin every modeled boundary, threshold, guard, actor, and return branch? | [`scripts/semantic_mutation_check.py`](../../scripts/semantic_mutation_check.py) |
| **Anti-vacuity anchor theorems** | Are critical intermediate rules pinned against independent statutory values rather than tautologically reused downstream? | Concrete `decide` boundary anchors + bidirectional `iff` specs |
| **Cross-representation & blind checks** | Did both definition and theorems jointly omit a statutory prerequisite or diverge across provisions? | [`NormVerify`](../norm-verify-pilot.md), [element blind evaluation](element-evaluation.md), [`RulePair`](rule-pairs.md) |
| **Independent doctrinal legal review** | Do formal premises match authoritative official text, interpretive splits, and legislative discretion boundaries? | [3-track audit & legal review](../../CONTRIBUTING_EN.md) |

## 4. Quick Start & Extending Operators

To compare how local models and bisection use proved counterexamples to revise thresholds, replay the three runs in [Semantic agent runtime and held-out evaluation](semantic-agent-runtime.md).

Run the following commands from the repository root:

```sh
# 1. Offline byte-exact verification of benchmark.json vs. the Markdown report (no Lean needed)
python3 scripts/semantic_mutation_check.py --check

# 2. Preview deterministic mutants for any Lean module without invoking Lean
python3 scripts/semantic_mutation_check.py \
  --file CnLaw/Semantics/Social/LaborContract/Basic.lean --dry-run

# 3. Run real Lean 4.36.0 mutation testing on one module (including isolated downstream checks)
python3 scripts/semantic_mutation_check.py \
  --file CnLaw/Semantics/Social/LaborContract/Basic.lean \
  --max-mutants-per-module 24 --jobs 4 --check-downstream

# 4. Re-run the full 8-department benchmark and refresh committed outputs
python3 scripts/semantic_mutation_check.py \
  --benchmark --max-mutants-per-module 24 --jobs 4 --check-downstream --write

# 5. Run the offline unit test suite
python3 -m unittest discover -s scripts/tests -p test_semantic_mutation_check.py -v
```

Contributors are warmly invited to extend [`scripts/semantic_mutation_check.py`](../../scripts/semantic_mutation_check.py) with additional legal-domain mutation operators (such as `min`↔`max` floor/cap swaps, rounding-direction flips, calendar-day `±1` start-point shifts, and automated boundary-anchor suggestions for surviving mutants).
