# Voluntary Management: Claims, Performance Duties and Subsequent Ratification (Articles 979–984 of the Civil Code)

Module `CnLaw.Semantics.CivilCommercial.Contracts.VoluntaryManagement`, namespace `CnLaw.Semantics.VoluntaryManagement`

## 1. Source and Version

- Chapter 28 ("Voluntary Management") of the quasi-contract part of the Contract Book of the Civil Code of the People's Republic of China, Articles 979–984; adopted on 28 May 2020 and effective from 1 January 2021, with repository edition key `2020-05-28`.
- Official text: https://www.court.gov.cn/zixun/xiangqing/233181.html
- Pinned repository text: `corpus/civil_code_contracts.md` (all source quotations in this module are checked verbatim against the corresponding paragraphs).

## 2. Scope and Conventions

This topic models the complete chapter (Articles 979 to 984) with three conventions:

1. Facts use the strong Kleene three-valued status (`established`, `negated`, `undetermined`): a definite negation dominates uncertainty, and `undetermined` is never silently treated as negated.
2. Amounts in Article 980 are integer fen (`Nat`). The liability cap is the smaller of the obligation base and the benefit received; missing amounts or non-established triggers yield `none`, never zero standing in for an unverified figure.
3. "May request" expresses the creation of a claim once its specific factual premise holds, not a guaranteed full award: expense repayment additionally requires necessary expenses incurred through management (`incursNecessaryExpense`), and loss compensation independently requires loss suffered through management (`incursLoss`). These two factual premises are independent and do not imply each other, while amounts are determined externally. "Duty triggered" means the statutory duty applies, not that it has already been performed or breached.

## 3. Rule-by-Rule Mapping and Boundaries

| Article | Model functions | Rule conditions and consequences | Checked boundaries and exclusions |
| --- | --- | --- | --- |
| Article 979(1)–(2) | `art979ClaimRights`, `art979CommonPremise`, `art979RightBarred` | Common premise `art979CommonPremise` combines no legal or contractual duty (`noDuty`), management to avoid loss to another (`avoidLossMgmt`), and absence of the paragraph-2 bar (`art979RightBarred` negated; paragraph 2 bars when management conflicts with true will that is neither illegal nor immoral, with the proviso preventing the bar). Component 1 is the necessary-expense repayment claim when the common premise holds and necessary expenses were incurred through management (`incursNecessaryExpense`); component 2 is the loss compensation claim when the common premise holds and loss was suffered (`incursLoss`). The two factual premises are independent and do not imply each other | Established and negated equivalences: `art979_expense_established_iff`, `art979_expense_negated_iff`, `art979_compensation_established_iff`, `art979_compensation_negated_iff`; proviso priority: `art979_proviso_dominates_pending_will`. Boundary witnesses: loss without expense yields only compensation (`art979_loss_without_expense_only_compensation`), pending expense with established loss yields pending repayment and established compensation (`art979_expense_pending_loss_established`), and non-implication in both directions (`art979_claims_not_implied_by_each_other`). Amounts and true will are externally determined |
| Article 980 | `art980Assess`, `art980DutyTrigger`, `art980AmountCapFen` | When management falls outside Article 979 (`outsideArt979`) yet the beneficiary enjoys management benefit (`enjoysBenefit`), the beneficiary assumes the Article 979(1) obligation within the benefit obtained; the cap is the minimum of base and benefit, or `none` if untriggered or amounts are missing | Bounds and equivalence: `art980_amount_cap_iff`, `art980_amount_within_bounds`; zero benefit yields a zero cap (`art980_zero_benefit_zero_cap`). Which specific obligation applies and the settlement procedure are determined externally |
| Article 981 | `art981Rules` | First output: duty to use a method favorable to the beneficiary, triggered by managing another's affairs; second output: the rule against interruption without just cause, triggered when management exists and interruption is detrimental to the beneficiary | Independent equivalence and separation witness: `art981_rules_established_iff`, `art981_duties_separable`. Whether just cause exists is an external defense and is not folded into the rule trigger; this model checks applicability, not breach |
| Article 982 | `art982Duties` | First output: timely-notification duty, triggered when managing another's affairs and notification is possible (`canNotify`); second output: awaiting-instructions duty, triggered when management exists and the matter is not urgent (`nonUrgent`) | Independent equivalence and non-copy witness: `art982_rules_established_iff`, `art982_two_duties_not_copied`. Timeliness is a performance-time requirement checked via the projection timing field, not an extra trigger premise; the omitted subject of sentence 2 is declared in assumptions as the manager |
| Article 983 | `art983Duties` | Reporting duty is triggered by the end of management (`managementEnded`); property-transfer duty is triggered by property acquired through management (`acquiredProperty`) | Sentence 2 does not say "after management ends", so that time limit is not imposed; `art983_time_scope_not_shared` witnesses that reporting is not triggered while transfer applies when management continues. Equivalence: `art983_rules_established_iff`. Timeliness is a performance-time requirement |
| Article 984 | `art984MandateEffect` | When ratified afterwards (`ratified`) and the manager made no separate expression of intent (`managerSeparateIntent` negated), mandate contract rules apply, retroactively from the start of management | Equivalence and blocking theorems: `art984_established_iff`, `art984_separate_intent_blocks_pending_ratification` — a proven separate intent blocks the effect even while ratification is pending. Specific mandate rules and the scope of separate intent are externally determined |

## 4. Registered Coverage and Theorem Bindings

The following six theorems are registered in `data/semantic_coverage/civil-code-voluntary-management.json`:

| Article | Registered theorem | Proved content |
| --- | --- | --- |
| 979 | `art979_claims_established_iff` | Conjunction of the independent establishment equivalences for necessary-expense repayment and loss compensation (each including its own expense-incurrence or loss premise and the shared management premise) |
| 980 | `art980_amount_cap_iff` | Necessary and sufficient condition for the Article 980 liability amount to equal a given integer-fen value |
| 981 | `art981_rules_established_iff` | Separate equivalence conditions for the favorable-method duty and the no-arbitrary-interruption rule |
| 982 | `art982_rules_established_iff` | Separate equivalence conditions for the timely-notification and awaiting-instructions duties |
| 983 | `art983_rules_established_iff` | Separate equivalence conditions for the reporting and property-transfer duties (preserving their time-scope difference) |
| 984 | `art984_established_iff` | Necessary and sufficient condition for applying mandate contract rules upon ratification |

Additional logic and position theorems such as `art979_expense_negated_iff` and `art984_separate_intent_blocks_pending_ratification` together with boundary examples lock the negative branches; all proofs use pure kernel logic and `decide` computation without extra axioms.

## 5. Verification Status and Honest Boundaries

- Type-level term mappings and comparison projections are declared for all 11 upstream extracted records and written by the official generator into the departmental leaf `CnLaw.Generated.CivilCommercial.NormVerify`; the top-level aggregate is not hand-edited in this topic PR.
- The upstream extractor notes a phrase (`他人事务`) absent from structured fields on Article 982; this module's mapping includes that phrase among its terms, and both term coverage and record fields are checked by compile-time regression guards.
- Registration records that the listed Lean theorems prove the stated rule structure for each article; it does not claim final resolution of doctrinal controversies by legal experts.
