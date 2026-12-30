---

## Renewable Energy Law · General provisions, resource surveys, and development planning (Articles 1–9)

[Renewable Energy Law of the PRC](https://www.nea.gov.cn/2011-11/21/c_131260380.htm) (`cn_07_014`), amended on 2009-12-26, [amendment effective](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml) on 2010-04-01. Module [`CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning`](../../../../CnLaw/Semantics/Ecology/RenewableEnergy/GeneralAndPlanning.lean), namespace `CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning`.

| Article | Rule and public theorems | Effect of changing the facts |
| --- | --- | --- |
| 1 | `art1PurposeRule` · `art1_purpose_iff` | Checks alignment with all statutory purposes: promoting renewable energy use, expanding supply and optimizing energy structure, safeguarding energy security and the environment, and achieving sustainable development. |
| 2 | `evaluateApplicability` · `art2_applies_iff`, `art2_stove_exemption_dominates`, `art2_hydropower_without_approval_negated` | Requires non-fossil energy; hydropower applicability requires rules formulated by the State Council energy authority and approved by the State Council; direct burning of straw, firewood, or manure in low-efficiency stoves is strictly excluded. |
| 3 | `art3TerritorialRule` · `art3_territorial_iff` | Applies within the territory of the PRC or other sea areas under PRC jurisdiction; disproving both excludes spatial applicability. |
| 4 | `art4MarketRule` · `art4_rights_protected_iff` | Protects lawful rights and interests of renewable energy developers and users across all forms of ownership while advancing market development through total-volume targets and measures. |
| 5 | `art5JurisdictionRule` · `art5_below_county_excluded`, `art5_central_local_disjoint` | Separates national unified administration by the State Council energy authority from county-and-above local administration; below-county bodies are excluded from paragraph 2 competence and central/local tracks are disjoint. |
| 6 | `art6SurveyRule` · `art6_publish_iff`, `art6_secret_excludes_publication` | Resource survey results must be published unless classified as state secrets under national regulations; ministerial survey results are reported to the State Council energy authority for aggregation. |
| 7 | `art7TargetRule` · `art7_national_requires_state_council_approval`, `art7_regional_requires_national_and_joint_determination` | National medium- and long-term total targets require State Council approval before execution and publication; provincial targets require joint determination with provincial governments based on the national target. |
| 8 | `art8PlanLifecycleRule` · `art8_provincial_requires_dual_filing`, `art8_modification_requires_original_approval`, `art8_secret_excludes_plan_publication` | Provincial plans require same-level government approval plus dual filing with both the State Council energy authority and the state power regulator; approved plans must be published except state secrets; modifications require approval from the original approving authority. |
| 9 | `art9PlanDraftingRule` · `art9_drafting_complete_iff` | Plan drafting requires adherence to the four statutory principles, mandatory plan contents, consultation with relevant units, experts, and the public, and scientific demonstration. |

All nine articles carry verified NormVerify projections. Note that upstream extraction assigns authority modality (`.power`) to Article 6(1)'s duty-bearing coordination phrase, reflecting unified statutory administrative competence.
