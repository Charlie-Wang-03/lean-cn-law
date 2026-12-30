## 违反宵禁就能立即拘留吗

模块 `CnLaw.Semantics.Constitutional.MartialLaw.CustodyReview`，命名空间 `CnLaw.Semantics.Constitutional.MartialLaw.CustodyReview`。

[《中华人民共和国戒严法》](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html)（`cn_02_028`）于[1996年3月1日通过、公布并施行](https://www.cznd.gov.cn/html/cznd/2008/KCDLKPAB_0902/7334.html)。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列1996年通过。本专题采用固定版 `1996-03-01`。

例如，已确认执勤人员按规定扣留了违反宵禁的人，距清晨宵禁结束还有一秒。若第24条各项均已排除，该条不支持立即拘留。若抗拒宵禁尚待核实且其余事由均已排除，拘留依据仍待定。即使有权拘留，也要另查是否实际依法拘留。

| 条款 | 规则与边界 | 定理 |
| --- | --- | --- |
| 第23条 | 事发后按同一时轴的整数秒比较。结束前可同时具备扣留和拘留依据，两者分别核对实施机关规定。结束当秒起扣留依据失效，独立成立的拘留依据不随之消失。 | `martial_concurrent_iff`、`concurrent_other_states`、`expiry_separates` |
| 第24条引句及第1至4项 | 须为戒严执勤人员并依实施机关规定。分别核本项犯罪正在实施或有重大嫌疑、阻挠或抗拒执行戒严任务、抗拒交通管制或宵禁规定、其他抗拒戒严令的活动。任一成立即可满足事由条件，不要求其余查清。 | `statutory_items`、`martial_detention_iff`、`detention_excluded_iff`、`detention_pending_iff` |
| 第27条第1款 | 对依本法拘留的人，执勤人员须及时登记和讯问，发现无需继续拘留即应立即释放。登记讯问不构成释放前提。仅有第23条扣留不能触发本款。 | `detention_duties`、`hold_alone`、`release_and_registration` |
| 第27条第2款 | 戒严期间仅拘留、逮捕的程序和期限可不受刑事诉讼法有关规定的限制。逮捕仍须人民检察院批准或决定，任一路径成立即可。 | `exception_by_kind`、`arrest_proviso`、`procedure_for_all` |
| 第27条两款 | 对同一次实际措施列全候选性质。各输出分别在非空且一致肯定或一致否定时确定，空表、分歧或未核定时保留未定。 | `procedural_review_components`、`single_measure`、`candidates_established_iff`、`candidates_negated_iff`、`candidates_pending_iff`、`mixed_review` |

第23条整句（含人身搜查、携带物品检查）沿用 `Measures.art23Projection`。第24条引句、四项及第27条两款沿用 `EnforcementAndSupplementary` 的 `art24IntroProjection`、`art24Item1Projection` 至 `art24Item4Projection`、`art27p1Projection` 和 `art27p2Projection`。第23条搜查检查另见 `martial_curfew_inspection_iff`，须核实际扣留等事实。

本专题在各条适用情境内比较依据，不从一般违规推定抗拒，不判断重大嫌疑或继续拘留的必要性。结束时点未知用 `none`。先拘留后逮捕应分别核对两次措施。否定结果只排除所问条款的依据，不裁断其他救济、程序或具体期限。

`basisTerms` 按四项原文分别对应七个备选事实。`measureTerms` 中拘留的三态表示是否依照本法拘留。第27条第2款按措施种类和戒严期间另核，不由第1款的依本法拘留事实决定。仅在确认三种措施均已排除时使用 `outside`。证据不足应保留可能的性质。第31条非戒严现场管制不在本专题范围内。
