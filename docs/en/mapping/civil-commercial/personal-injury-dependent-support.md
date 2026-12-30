# Dependent support inclusion and annual limit (partial model)

Module `CnLaw.Semantics.CivilCommercial.Tort.PersonalInjuryDependentSupport`, namespace `CnLaw.Semantics.Tort.PersonalInjuryDependentSupport`.

The source is the [Supreme People's Court's 2022 revised text](https://www.court.gov.cn/zixun/xiangqing/357071.html), using the registered source key `personal_injury_interp`, edition key `2022-02-15`, effective 1 May 2022. Article 16 includes dependent support in disability or death compensation. Article 17(1) specifies the calculation basis and duration; paragraph 2 defines eligible dependents and sets the victim's share when there are other supporters and an annual aggregate limit for multiple dependents. Articles 18(2), 22 and 24 bear on standard selection, statistical year and temporal application.

`calculationBasis` checks whether the degree and standard are known. `annualRule` separately reports readiness for an individual annual calculation and the status of the multiple-dependent limit check: a known single dependent yields established (the cap is inapplicable); known multiple dependents above the limit yield negated; unknown headcount with an excessive total yields undetermined; a known total within the limit yields established. `annualCap` checks a known annual total; `multiple_cap` proves that passing with at least two dependents implies the total is at most the standard. `includeOnce` adds support to a base assumed to exclude it. Facts, amounts, headcount and the base must be determined externally. A single dependent does not trigger the multiple-dependent cap; that alone does not establish that an amount is lawful.

This draft does not yet connect cross-year active sets and complete totals, calculate numerical shares and degrees, validate list completeness, year and the applicable standard at the real entry point, deduplicate actual accounts across years, or prove independent complete three-state specifications for every combined entry point. It cannot independently determine compensation. Different durations, choice of statistical standards, ordering of shares and limits, allocation and discretion require legal review; the ceiling does not by itself prescribe taking a minimum. Earlier and transitional cases require separate analysis.

| Provision | Verified boundary | Theorems |
|---|---|---|
| Article 17(1) | Birthday intervals to age 18 and age bands for qualifying adults; neither exact remaining time nor eligibility is inferred. | `minor_intervals_spec`, `adult_years_spec` |
| Article 17(2) | For multiple dependents, a passing annual cap check implies that the total does not exceed the standard. | `cap_spec`, `multiple_cap` |
| Article 16 | Support is added once to a base assumed to exclude it; inclusion status is established only when both inputs are established. | `inclusion_spec`, `inclusion_status` |

Age calculations reuse functions from `PersonalInjuryDamages`; the other calculations for these provisions in that module still need joint review with this topic.

`yearlyAssessment` checks duplicate identities and sums known amounts for a list assigned to one year externally. With multiple dependents, a known subtotal exceeding the standard yields negated even if another amount remains unknown. Otherwise an incomplete total remains undetermined. For one dependent, established means only that the multiple-dependent cap does not apply; it does not establish legality. Completeness of the list, year boundaries, eligibility, shares and amounts remain external. `yearly_assessment_spec` characterizes all three states; it does not deduplicate accounts across years or determine an allocation.

| Provision | Additional check | Theorem |
|---|---|---|
| Article 17(2) | Three-state annual check and list bridge; other factual assumptions remain external. | `yearly_assessment_spec`, `annual_rule_complete`, `list_abstract_bridge`, `list_multiple_complete`, `list_within_complete`, `list_status_sources` |

`source_positions` and `yearly_assessment_source` fix the source key, revision date, article and paragraph for each entry point, including inherited readings. `calculation_basis_status` and `inclusion_all_status` characterize the actual result for all nine pairs of input statuses; an undetermined fact is not automatically negated. These are model contracts and do not establish the underlying facts.

`annual_rule_complete` characterizes established, negated, and undetermined for both results of the combined entry. `list_abstract_bridge` connects the abstract statuses derived from the list and known subtotal to the numeric assessment when identities are distinct. Its legal interpretation additionally assumes externally that the list is complete, belongs to one determined year, and uses a known applicable standard; the theorem checks only distinct identities. A complete real entry that validates those assumptions remains outstanding.

`listMultiple` and `listWithin` directly bind the list's count and amount statuses to Article 17(2); `list_status_sources` fixes their source positions. `list_multiple_complete` characterizes every list: duplicate identities yield undetermined; distinct identities with fewer than two rows yield negated; distinct identities with at least two rows yield established. `list_within_complete` characterizes every list and standard: an excessive known subtotal yields negated; a complete total within the standard yields established; an incomplete total with a subtotal within the standard yields undetermined. Neither theorem verifies the list or standard as factual; `yearly_assessment_spec` specifies the three states of the actual annual assessment.
