## 合作社成员大会只报附加票总数，能否核清谁有几票？

模块与命名空间均为 `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit`。

[《中华人民共和国农民专业合作社法》第22、30条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html)（`cn_03_021`，2017-12-27 修订，依第74条自 2018-07-01 施行）。

每次召开时，告知对象是出席的全体成员，告知内容还包括缺席权利人的姓名或标识及各自票数。仅报合计两票无法核对归属。若证据只有合计数，不能据此断定现场没有逐人告知。

第22条第1款的一人一基本票对应 `basicProjection`。第2款依次以 `grantProjection`、`limitProjection`、`noticeProjection` 核对许可、全社基本票20%的上限和会时告知。第30条第1款 `quorumProjection` 按全社人数至少三分之二核出席。第2款 `decisionProjection` 按全社表决权总数核选举和一般决议严格过半，修改章程、合并、分立、解散、设立或加入联合社至少三分之二，章程较高要求优先。

| 条文 | 同一名册上的核对 | 定理 |
| --- | --- | --- |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L333) | 已获附加票者须有章程授权，并满足出资额或交易量（额）较大之一。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.grant_scope` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L341) | 获票资格核对为否，当且仅当至少一位获票人已确认不获章程授权，或至少一位获票人的出资额与交易量（额）均已证不属较大。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.grants_negated_iff` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L216) | 清单中有某编号和票数，当且仅当原名册有该编号的成员实际持有该正数的附加票，出席与否不限。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.register_mem_iff` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L242) | 有附加票时，每位出席者都须获知全体权利人及其各自票数。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.disclosure_iff` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L263) | 从名册逐行列出正票者，每行列一次。核对成立当且仅当无人持附加票，或每位出席者都收到与该清单一致的内容（顺序不限）。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.disclosure_from_roster` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L257) | 没有附加票时，待核对的人票对为空。该结果不处理零票声明。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.no_pairs` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L283) | 告知核对为否当且仅当存在附加票，且至少一名出席者的已核清单与实际分配不符。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.disclosure_negated_iff` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L299) | 一名出席者的完整清单已证不符，其他人待核也不能确认全员告知。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.mismatch_dominates` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L449) | 换序无影响，错配或漏报缺席者均不符，缺证待核。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.notice_contrasts` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L456) | 两张附加票都归缺席的10号。七名出席者都获告知10号两票时成立，改报一票时为否。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.absent_holder_notice` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L380) | 个人赞成票超限或缺席者投赞成票即暂停，其他人的余票不能补足。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.individual_excess` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L482) | 1号改投3票，2号改投0票，汇总不变，合并从达标变为暂停。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.hidden_excess` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L313) | 逐行累计全体人数、出席人数、全社附加票、出席者附加票和所录赞成票。缺席者的附加票只进入全社附加票数。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.tally_rows` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L368) | 逐人核赞成票和获票资格，核编号唯一，再对六类特别决议与其余两类分别调用全社门槛。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.agenda_threshold` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L390) | 出席者持票总量不足全社权数三分之二时，修改章程无法达标。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.absent_weight` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L465) | 加入联合社得8票，章程要求8票达标，9票不足，要求待核则暂停。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.charter_contrasts` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L472) | 附加票全归缺席者，7票选举过关，修改章程不足。再减一票，一般事项恰半不足。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.absent_holder_shift` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L414) | 对任意第二人收悉证据，示例中恰为1至7号出席。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.meeting_attendees` |
| [第22条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L418) | 公开告知模型主引第22条第2款，投影固定每次大会召开时。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.disclosure_source` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L424) | 公开计票模型主引及五项附引逐一对应条款，区分授票与上限原句。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.threshold_sources` |
| [第30条](../../../CnLaw/Semantics/CivilCommercial/RuralCollectiveAndCooperatives/CooperativeBallotAudit.lean#L435) | 对任意名册、议题及章程门槛，公开计票结果直接绑定逐人核验与五项逐行汇总。 | `CnLaw.Semantics.CivilCommercial.RuralCollectiveAndCooperatives.CooperativeBallotAudit.threshold_from_rows` |

`agendaMap` 将第30条第2款的“选举”“作出决议”和六类特别事项对应到八个议题。一般决议排除后文明列的六类，设立和加入的对象均为联合社。第15条第十一项要求章程载明附加表决权的设立、行使方式和行使范围，计票前须核实本项议题的适用范围。

### 复现两票的去向

用本模块 `meeting` 的十人名册复现表中定理。1至7号出席，1和10号各有一张附加票，均依章程且交易量较大。1号投两票，2至7号各投一票。全社12票，赞成8票。仅改变2号会时收到的信息，`disclosed.expected` 对完整清单、仅列1号两票、证据待核分别返回成立、否定、未定。`received` 只录核实完整并去重的人票对，清单只表示告知内容，不限定告知方式。已证未告知或已证仅报总数、未提供任何人票对填 `some []`，证据不全填 `none`。没有附加票时只表示无须核对人票对，是否应声明零票另核。

`threshold.expected` 复用[既有门槛](cooperative-voting.md)。以完整唯一名册、本人投票和第15条第11项章程范围已核且全部附加票均可用于本项为前提。事项类别、较大程度、分配和有效票须外核。无更高门槛填 `some 0`，最低票数未知填 `none`。重复编号、获票资格未确认或超限暂停。前述核查通过后，已知法定门槛不足时无需等章程最低票数。告知与计票独立，不推定决议效力、撤销救济或代表大会规则。第60条联合社自身的成员大会实行一社一票，不适用本表。
