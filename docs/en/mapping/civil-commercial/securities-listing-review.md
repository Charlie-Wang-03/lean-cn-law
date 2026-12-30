## Securities listing, review of delisting and trading reports

Module `CnLaw.Semantics.CivilCommercial.Securities.ListingReview`, namespace `CnLaw.Semantics.CivilCommercial.Securities.ListingReview`.

[Securities Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`), revised 2019-12-28, effective 2020-03-01.

| Article | Test and boundary | Theorems |
| --- | --- | --- |
| 45 | In actual trading, automatic generation or submission of orders by computer program suffices. When orders are generated and submitted manually, all three Article 45 breaches are ruled out regardless of the other four facts. A report to the exchange leaves compliance with regulatory rules and effects on system security or orderly trading to be checked separately. | `program_report_trigger`, `program_independent_breaches`, `program_trigger_pending`, `program_manual_no_breaches` |
| 46(1), 47(1) | An ordinary application requires submission to the exchange, its lawful approval and a listing agreement signed by both parties. Even with all three steps complete, the joint test remains open if eligibility under exchange rules is unknown. | `exchange_listing_steps`, `exchange_listing_joint_test` |
| 46(2) | For government bonds, check State Council authorization and the authorized department’s decision. Without authorization this basis fails and performance under it remains unresolved. | `exchange_bond_authority` |
| 47(2) | Exchange rules must address operating history, finances, minimum public offering ratio, governance and integrity record. Omitting the last fails the test. Further topics remain possible. | `exchange_criteria_complete`, `exchange_criteria_missing` |
| 48(1)–(2) | A listed security meeting an exchange ground for delisting must be delisted under exchange business rules. Even if the ground remains uncertain, an actual delisting decision triggers timely announcement and filing with the securities regulator under the State Council. | `exchange_delist_basis`, `exchange_delist_notices`, `exchange_decision_without_confirmed_ground` |
| 49 | A person contesting an exchange refusal to list or a delisting decision may seek review. The objection must match the decision. Choosing a body other than one set up by that exchange fails the destination test without removing the right. | `exchange_review_routes` |
| 61 | Trading venues, securities companies, registration and clearing institutions, securities service institutions and their practitioners must promptly report prohibited conduct discovered in securities trading to the securities regulator. For an unknown, out-of-scope or contradictory identity (both institution and individual practitioner), the discovery test remains available while duty and reporting failure stay unresolved. | `securities_reporter_status`, `securities_discovery_in_scope`, `securities_reporter_unconfirmed` |

For example, a program trader reported to the exchange but affected system security. If a securities service practitioner discovered that prohibited conduct in trading and failed to report promptly to the regulator, the Article 45 report was made while the Article 61 report was missed. Both the reporting parties and recipients differ.

Each fact is established, negated or unresolved. Conflicting evidence for one fact is supplied as unresolved. Compliance with business rules, prohibited status and timeliness of reporting or announcement require external findings. The model sets no fixed day count and does not decide when listing takes effect, the outcome of review or sanctions.
