# Boundaries of medical and scientific research on human genes and embryos (Article 1009)

Module `CnLaw.Semantics.CivilCommercial.PersonalityRights.HumanGeneticResearch`, namespace `CnLaw.Semantics.HumanGeneticResearch`.

[Civil Code Article 1009](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) took effect on 1 January 2021. It requires medical and scientific research activities involving human genes or human embryos to comply with laws, administrative regulations and relevant state provisions and prohibits harm to human health, violation of ethics and morality, and harm to public interests. This module unfolds these four requirements into a three-valued check and treats the scope itself (`related`) as a three-valued fact: a confirmed out-of-scope activity is not covered by this article; a confirmed in-scope activity is checked against the four requirements; an undetermined scope returns `none` for clarification. The module does not replace ethics review, administrative supervision or tort liability.

| Check | Model | Theorems |
|---|---|---|
| Scope: a confirmed activity that is not medical or scientific research involving human genes or human embryos falls outside this article; an undetermined scope returns `none` for clarification | `ActivityFacts`, `check` | `out_of_scope_passes`, `scope_pending_none` |
| Confirmed non-compliance with the compliance duty, or any confirmed breach of the three prohibitions, fails (other undetermined facts do not change this) | `prohibitionBreached`, `check` | `noncompliance_fails`, `prohibition_breach_fails`, `multiple_violations_still_single_fail` |
| Confirmed in scope with confirmed compliance and all three prohibitions confirmed not breached passes | `check` | `compliant_passes`, `prohibitionBreached_negated_iff` |
| Confirmed in scope with no confirmed breach but an undetermined compliance duty or prohibition returns `none` for clarification | `check` | `check_none_iff`, `check_eq_some_false_iff`, `check_eq_some_true_iff` |
| 162-cell regression: with scope confirmed (in or out), the result matches the former two-valued version cell by cell; the 81 cells with undetermined scope all return `none` | `check`, `checkBoolScope` | `check_agrees_with_bool_scope_162` |
| Strong Kleene OR of the three prohibitions: any established breach establishes the composite | `prohibitionBreached` | `prohibitionBreached_established_iff` |
| Boundary cases: compliant, harm to health/ethics/public interest, non-compliance, undetermined facts, out of scope, undetermined scope | `boundary_examples` | `boundary_examples`, `multiple_violations_still_single_fail` |
| Projection of the four structured records of Article 1009: compliance duty, no harm to human health, no violation of ethics and morality, no harm to public interests | `art1009DutyModel`, `art1009NoHarmModel`, `art1009NoViolateEthicsModel`, `art1009NoHarmPublicModel` and full-text `art1009FullTextModel` | `art1009DutyProjection`, `art1009NoHarmProjection`, `art1009NoViolateEthicsProjection`, `art1009NoHarmPublicProjection` |

Compliance and the three prohibitions are externally established facts; the module only checks the compliance structure within the article's scope and does not determine specific regulatory rules, ethics review procedure, administrative liability or civil liability.
