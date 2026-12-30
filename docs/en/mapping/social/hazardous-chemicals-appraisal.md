---

## Hazardous Chemicals Safety Law · Appraisal and liability when hazardous properties remain undetermined

Module `CnLaw.Semantics.Social.HazardousChemicals.Appraisal`, namespace `CnLaw.Semantics.Social.HazardousChemicals.Appraisal`.

The [PRC Hazardous Chemicals Safety Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_4e160e51cc134696a183a5f531f097e5.html) (cn_06_030) was adopted on 2025-12-27 and took effect on 2026-05-01 under Article 127. Check timing, scope and special rules under Articles 2, 121, 122 and 126 first. If applicability remains uncertain, the results below are conditional on the law applying.

| Provision | Test and limits | Theorems |
|---|---|---|
| Article 124(1), first sentence | Pair the State Council departments for emergency management, ecology and environment, and health with physical hazards, environmental hazards and toxicological properties respectively. The common trigger is that hazardous properties remain undetermined. Reassess that premise after partial appraisal. Assignment alone establishes neither personal performance nor completion. | `art124_assignment` |
| Article 124(1), second sentence and Article 3(2) | Confirmed absence of a result leaves referral inactive. Missing evidence leaves it open. If a relevant result calls for adjustment, refer to the standards-based procedure involving the emergency management department and other departments. Referral does not establish listing. | `art124_referral` |
| Article 124(2) | The ban applies to all organizations and individuals. Production, storage, use, business operations and transport are explicit. Assess other activities separately. Check unresolved properties at the time of conduct and lack of authorization independently. Non-occurrence rules out a completed breach only. | `art124_prohibition`, `art124_no_act`, `art124_event` |
| Article 120 | Any breach of this law can supply the common premise. A public security penalty and criminal liability each require separate findings about the same conduct. The model does not decide those elements or cumulative sanctions. | `art120_branches`, `art120_conditions`, `art124_external` |
| Article 124(2) leading to Article 120 | Group by actor and chemical. One act meeting all requirements suffices. Exclusion requires an exhaustive list with at least one refuted requirement per act. Otherwise the result remains open. | `art124_witness`, `art124_exclusion`, `art124_pending`, `art124_no_splicing` |

Suppose one firm produced and transported a chemical while its hazardous properties remained undetermined. Production was unauthorized, with the public security elements refuted and criminal elements unresolved. Transport meets the public security elements and fails the criminal test. With an exhaustive list, a breach exists, the public security route depends on whether transport was unauthorized, and the criminal route remains open. If transport was authorized but the list is incomplete, the public security route remains open too.

The caller must verify identity of actor, substance, time and act, and whether composite conduct can be separated. Later findings cannot substitute for facts at the time of the act. The list tests only the Article 124(2) route. A breach can persist when both external tests fail. Other sanctions and implementing rules require separate review.
