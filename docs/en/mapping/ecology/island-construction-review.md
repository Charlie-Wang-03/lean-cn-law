## Which restrictions still apply after construction approval on an uninhabited island?

[Island Protection Law of the People's Republic of China](https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml), Articles 32, 34 and 35. The pinned edition of cn_07_016 was adopted on 2009-12-26 and took effect on 2010-03-01 under Article 58. Part III of the [2026-11-06 amendment decision](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3959294.html) changed Articles 11, 13 and 46, leaving these provisions intact. The decision took effect upon promulgation.

Module and namespace are both `CnLaw.Semantics.Ecology.IslandProtection.ConstructionReview`.

Assess one site on an uninhabited island or in its surrounding waters. Article 35 can apply even if the evidence does not distinguish between those locations. Assess sites separately for projects spanning both. Island status and temporary use under Article 57(2) and (5), lawful tourism designation, permanence and the productive character of aquaculture require external findings.

| Provision and record | Test | Theorems |
| --- | --- | --- |
| Art. 32(1), i_58[0] | Approved construction on a usable island must meet plan limits on total construction volume, height and distance from the coastline and harmonize with surrounding vegetation and landscape. One proven failure suffices. | `controls_breach_iff`, `controls_clear_iff`, `distance_pending` |
| Art. 32(1) | Use a common exact integer unit for each measurement and its one-sided plan limit. Upper and lower bounds may include or exclude equality. Missing evidence remains unresolved. | `limit_iff`, `limit_unknown`, `limit_original_equiv` |
| Art. 34(1), i_61[0] | A temporary user building a permanent structure or facility on the island in use triggers the ban even if the plan limits are met. | `permanent_overrides` |
| Art. 35(1), i_62[0] | Either building residential settlements or conducting productive aquaculture triggers the ban on a usable island lawfully designated for tourism or in its surrounding waters. | `tourism_components_status`, `tourism_audit_status`, `sea_breach_iff`, `breach_iff` |
| Art. 35(1), i_62[1] | Existing productive aquaculture requires pollution controls in the protection and utilization plan. It neither identifies the present operator nor creates an exemption. | `planning_status`, `continuing_farm` |
| Arts. 32, 34 and 35 | All four conduct issues must be ruled out for a negative result. If none is established and any remains open, the result stays unresolved. | `clear_iff`, `pending_iff` |

For example, a hypothetical height limit below 12 excludes 12 while a minimum coastal distance of 30 includes 30. The statute supplies neither figure. The review uses `art32Model` for the substantive criteria, checks applicability separately and reuses `art34PermanentStructureBan`. A negative finding does not establish permission. A planning duty does not prove misconduct. Penalties under Articles 47 and 50 and the disputed treatment of offshore aquaculture remain outside this review.

The national audit (item 5) checks which acts Article 35 prohibits in each zone. `tourism_audit_status` checks all four combinations against `islandArt35Prohibited`. A covered act with confirmed tourism designation and unresolved conduct remains unresolved. The planning duty follows the same geographical scope on this reading, subject to legal review.

`tourism_components_status` fixes each prohibition separately for all three location states and all evidence states: a negated necessary fact excludes that issue, both established facts establish it, and the remaining combinations stay unresolved.

`limit_original_equiv` proves equality with the original equality-first implementation for every input, including missing evidence and open or closed upper and lower bounds. The actual plan determines its endpoints.
