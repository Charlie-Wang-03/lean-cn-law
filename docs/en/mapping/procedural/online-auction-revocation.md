## Revoking an online judicial auction and seeking relief afterwards

Module `CnLaw.Semantics.Procedural.CivilProcedure.OnlineAuctionRevocation`, namespace `CnLaw.Semantics.CivilProcedure.OnlineAuctionRevocation`.

Articles 31 and 32 of the [Supreme People’s Court provisions on online judicial auctions](https://www.court.gov.cn/zixun/xiangqing/24391.html), Judicial Interpretation No. 18 of 2016, adopted on 30 May 2016, promulgated on 2 August 2016 and effective from 1 January 2017.

| Provision | Scope and boundary | Theorems |
| --- | --- | --- |
| 31(1) | The serious misdescription must cause material misunderstanding and defeat the purchase purpose. Technical inability to detect the defect, or disclosure of both the defect and responsibility, excludes this ground. Disclosure of the defect alone is insufficient. | `description_iff`, `incomplete_disclosure` |
| 31 | An objection seeking revocation by a party or interested person needs one of six grounds. A result error needs serious harm, collusion needs harm and other serious procedural breaches need harm. Buyer ineligibility suffices independently of item 1. | `grounds_iff`, `support_iff`, `independent_ground` |
| 32 | After actual revocation by the court, even a nonparty may apply for state compensation for alleged injury from unlawful auction conduct by the court, or sue separately over another actor’s alleged wrongdoing. Grounds for revocation do not prove it occurred. | `routes_iff`, `support_before_revocation` |
| 31 and 32 | Check three capacities separately for one person. The joint inquiry traces each of the three outcomes to the facts underlying all six grounds and the remaining inputs, distinguishing established, ruled out and unresolved. | `joint_inquiry_conditions`, `shared_standing_iff` |
| 31 and 32 | Which outcomes change if a nonparty also qualifies as an interested person, the court has revoked the auction, or the person sought revocation? | `outsider_interest_and_claims`, `party_awaits_revocation`, `remedies_without_own_request` |
| Sources | The joint inquiry uses the opening clause and six items of Article 31 and the text of Article 32. | `provision_locations`, `joint_inquiry_sources` |

### How does the same person qualify under each article?

`jointInquiry.expected q` returns the last three columns below in order. For one person and one auction, record party, interested person and nonparty status separately. Each requires an external finding. Nonparty status alone leaves open whether the person also qualifies as an interested person. Both original queries remain available.

Suppose a nonparty has objected and sought revocation. Party status is ruled out and the buyer lacked statutory bidding qualifications. The court has revoked the auction. The person alleges that the court’s unlawful auction conduct harmed their lawful rights and interests and makes no such allegation against anyone else.

| Interested person? | Court must support this request under Art. 31 | May apply for state compensation under Art. 32 | May sue separately under Art. 32 |
| --- | --- | --- | --- |
| Yes | Yes | Yes | No |
| Unresolved | Unresolved | Yes | No |
| No | No | Yes | No |

In the last two rows, no single standing value works for both articles. In general, try counting nonparties under Article 31 and, separately, omitting them under Article 32. A single value reproduces all three results exactly when the first trial leaves the first result unchanged or the second trial leaves both remedies unchanged. These trials test the impact of applying the wrong standing requirement.

Even someone who never sought revocation can seek relief once the court revokes the auction. Allegations against both the court and another actor can open both routes. Until the court revokes the auction, neither route follows from Article 32, even if the court must support the request. A negative finding is limited to the provision tested. A separate suit against the online auction service provider also calls for examining Article 33. Temporal applicability, causation, technical feasibility and harm require external findings. Access to a remedy does not establish entitlement to damages.
