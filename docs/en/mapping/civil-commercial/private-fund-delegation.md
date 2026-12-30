## Delegation and information duties for related-party transactions by private fund managers

Module `CnLaw.Semantics.CivilCommercial.PrivateFunds.DelegationAndConflicts`, namespace `CnLaw.Semantics.PrivateFunds.DelegationAndConflicts`.

Articles 27, 28, 53 and 54 of the [Regulation on the Supervision and Administration of Private Investment Funds](https://yn.mof.gov.cn/tongzhitonggao/202308/t20230801_3899647.htm), State Council Order No. 762, promulgated on 3 July 2023 and effective from 1 September 2023.

| Provision | Scope and boundary | Theorems |
| --- | --- | --- |
| 27 | Investment management responsibilities may not be delegated. A securities adviser must meet the statutory qualification, which does not authorise delegation of management. | `delegation_iff` |
| 28(2) | In a covered transaction using fund assets, follow the contractual decision procedure and inform investors and the custodian promptly. Informing one alone is insufficient. | `procedure_iff`, `recipients_separate` |
| 53 | An Article 27 breach yields a manager fine range of CNY 100,000–1,000,000. The CNY 30,000–300,000 personal range requires an established finding of direct responsibility. | `fine_ranges`, `delegated_iff` |
| 54 | The same ranges by subject require an actual related-party transaction in breach of Article 28. A deficient management system alone cannot establish a transaction; full manager and personal range/none equivalences are locked across all inputs. | `conflict_fines_eq`, `conflict_fines_iff`, `conflict_iff`, `conflict_fines_person_edges`, `no_transaction` |
| Sources | Check the conduct and penalty provisions paragraph by paragraph. | `provision_locations` |

Amounts use fen. Adviser qualifications, counterparties, connection to a paragraph 1 breach, direct responsibility and temporal applicability are external. Both information duties are assumed applicable. Individual fine amounts, other sanctions and concurrence remain open.

