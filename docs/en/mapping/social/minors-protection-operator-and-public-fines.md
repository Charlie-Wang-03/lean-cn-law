## Which penalties apply to operators and to smoking or drinking in public places?

[Law of the People's Republic of China on the Protection of Minors](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_54358c05e57642ab895176413f7cd4d7.html) (`cn_06_005`). The 2020 revision took effect on 2021-06-01. This model uses the [second amendment effective 2024-04-26](https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml). Module and namespace `CnLaw.Semantics.Social.MinorsProtectionLaw.OperatorAndPublicFines`.

| Article | Test | Theorems |
| --- | --- | --- |
| 58 | Siting near schools or kindergartens and admission are separate. The national statutory holiday exception concerns electronic games at amusement venues only. Signage and requests for ID remain independent. | `venue_exception`, `site_and_sign`, `identity_checks` |
| 59(1)–(2) | Selling tobacco, alcohol or lottery tickets and paying out lottery prizes to minors fall under paragraph 1. Smoking or drinking in a covered place falls under paragraph 2 even if the person is an operator. | `sale_and_public_use`, `route_partition` |
| 60 | Provision and sale are alternatives. The risk of serious injury from other items, purchaser status and difficulty assessing age are separate facts. | `dangerous_transfer`, `transfer_and_check`, `linked_pending_facts` |
| 123 | For a relevant operator violating Article 58, 59(1) or 60, the competent authorities order correction by a deadline, issue a warning and confiscate unlawful gains. Refusal to correct or serious circumstances trigger suspension for rectification or licence revocation. Optional fines reach CNY 50,000 in the ordinary tier and range from CNY 50,000 to 500,000 in the aggravated tier. | `operator_amounts`, `aggravated_amount`, `operator_band_agreement`, `measures_partition`, `common_measures_survive` |
| 123, overlap | When aggravation is unresolved, both tiers permit declining the fine or imposing exactly CNY 50,000. A one-fen change in either direction requires more evidence. Both tiers exclude amounts above CNY 500,000. | `pending_tier`, `unresolved_amount`, `both_discretionary`, `joint_endpoint_controls` |
| 124 | The person faces correction, a warning and an optional fine up to CNY 500. A manager who fails to intervene promptly faces a warning and a mandatory fine up to CNY 10,000. Uncertainty about intervention leaves the person's established liability intact. | `public_amounts`, `public_mixed_amounts`, `public_band_agreement`, `public_controls` |

Each incident tests one issue within the relevant business and actor scope. Proximity, venue and item classification, and factual grounds for enforcement require external assessment. The model follows `LegalLiability` on measures common to both tiers. It does not select an authority, choose between suspension and revocation, or aggregate fines.

`operatorChoice` and `publicChoices` test whether a route applies and the proposed fine choice fits. `none` means no additional fine. `some n` represents an actual fine in fen and excludes zero. Check `measures` to distinguish an inapplicable route from an inadmissible proposal.
