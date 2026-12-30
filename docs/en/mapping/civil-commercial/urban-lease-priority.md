# Competing leases of one house: priority and remedies

Module `CnLaw.Semantics.CivilCommercial.Contracts.UrbanLeasePriority`, namespace `CnLaw.Semantics.CivilCommercial.UrbanLeasePriority`.

The source is Article 5, paragraph 1 and items 1–3, and paragraph 2 of the Supreme People's Court interpretation on urban housing lease disputes, revised in 2020, with edition key `2021-01-01`. The existing key `urban_house_lease_interp` is pending registration, not a national-law identifier. The source text and positions are attached to `rule`; see the [court publication of the revised text](https://www.sdcourt.gov.cn/wfzy/442541/442474/23635222/index.html).

`rule` returns, in order, a sufficient basis for A's strict priority over B, one for B over A, referral of a termination claim, and referral of a damages claim. The pairwise comparison takes applicability, competing performance, validity of all contracts and all claims as separate inputs. Lawful possession outranks absence of possession; where neither possesses, registration outranks absence of registration; where neither possesses or registered, earlier formation prevails. The model leaves same-tier distinctions open: two negative priority outputs mean only that this model did not establish a strict priority. These conservative choices require legal review.

Facts have established, negated and undetermined states. `priority_exact` and `relief_exact` independently specify established and negated outcomes for all four outputs; `pending_spec` characterizes the remaining state. The remedy outputs cover only the first-paragraph scenario in this model: the same landlord and house, competing valid contracts, and all tenants claiming performance. Within that slice referral means assessment under relevant Civil Code provisions, not automatic termination, liability or a calculated award. A negated scenario input excludes only this modeled referral, not remedies under other rules; an undetermined input leaves the output undetermined when the other conditions hold. Applying all first-paragraph inputs to paragraph 2 is a limited modeling choice, not an exclusive interpretation; its legal boundary and the competition input require review. Inability to obtain the house is an independent input, not inferred from losing priority.

This draft compares only two people and does not aggregate a multi-party winner. The two earlier-formation inputs require external consistency checks and contradictory inputs are not rejected. Applicability, temporal effect, lawful possession, disputed facts and remedy requirements require external determination; lack of registration does not itself invalidate a contract. Source registration, independent text verification, same-tier rules and temporal application remain open.

| Provision | Modeled scope | Theorem |
| --- | --- | --- |
| Article 5(1), items 1–3 | Strict priority between two tenants and exclusion conditions | `priority_exact` |
| Article 5(2) | Conditions for referral of termination and damages claims within the first-paragraph scenario | `relief_exact`, `relief_no_competition` |

`source_texts_exact` separately fixes the full source identity, edition, position and quotation of the opening, three items and second paragraph; this internal consistency proof does not replace official text and legal-effect verification.
