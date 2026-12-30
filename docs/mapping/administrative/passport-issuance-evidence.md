## 护照换补、宣布作废和两类限期拒发的证据边界

[《中华人民共和国护照法》](https://www.nia.gov.cn/n741440/n741547/c1014017/content.html)（2007-01-01 起施行的版本，`cn_04_048`）

模块与命名空间均为 `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence`。

已知护照遗失，是否就能认定签发机关已经宣布作废？有遣返记录，但本次拒发期间的末日未查明，如何区别仍在期内、期限待核与已经届满？

把申请换补、依法应当宣布作废、已经发生无效事由分开核对。限期拒发则分别核刑罚执行完毕和被遣返回国两项起算事实，另查当前拒发事由。

| 条文 | 场景 | 核验边界 | Lean 定理 |
| --- | --- | --- | --- |
| [第11条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L16) | 排除换补申请事由 | 临期、签证页将尽、遗失、被盗和其他正当需要均须排除，损毁与不能使用则只须排除一项。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.no_replacement_ground_iff` |
| [第11条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L24) | 已损毁但可用 | 排除全部其他事由后，已损毁时仍须查明是否不能使用。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.damage_requires_unusability` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L29) | 应当宣布作废 | 排除遗失、被盗、丧失国籍和另有依据的其他情形，才能否定宣布事由。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.no_declaration_ground_iff` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L34) | 无效事由 | 伪造、变造、骗取和已经宣布作废全部排除，才能排除第2款列举的无效事由。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.invalidity_excluded_iff` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L39) | 遗失或被盗后 | 一旦确认遗失或被盗，换补申请与宣布事由均成立。排除前三类无效事由后，仍取决于实际宣布。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.missing_does_not_replace_declaration` |
| [第14条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L46) | 未确定个案末日 | 日期与先后已核，逾六个月末日但未过三年末日，才因个案末日未知而待定。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.unresolved_without_end_iff` |
| [第14条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L54) | 已知个案末日 | 末日有效且在六个月至三年范围内，核查日超过该末日，才能据此排除期内限制。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.expired_with_end_iff` |
| [第14条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L62) | 排除两类限期拒发 | 对应事件不成立或相应期间已过才能排除一条路径，两条都排除才否定限期拒发。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.temporary_excluded_iff` |
| [第14条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L69) | 仅有刑罚事件 | 查明因妨害国（边）境管理受刑事处罚且三类遣返均排除，拒发期间只看刑罚执行完毕的记录。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.completion_clock_alone` |
| [第14条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L75) | 因非法就业被遣返 | 排除刑罚事由，确认因非法就业被遣返回国后，只看遣返记录，其他遣返原因可待查。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.employment_return_clock` |
| [第13条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L81) | 当前与历史事由均待排查 | 两条拒发路径均未成立且至少一条待查，合并判断才为待定。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.combined_pending_iff` |

第11条只核申请事由，第16条仅核列明的无效事由。第14条沿用起日计入、公历月计算和末日计入的模型口径，同一类只核一次事件。个案期限由外部确定。排除两条拒发依据不直接推出应签发。

### 拒交护照就会导致护照无效吗？

按[《中华人民共和国护照法》](https://www.nia.gov.cn/n794014/n1050181/n1050479/c1014017/content.html)（2006-04-29 通过并公布，2007-01-01 施行），法院因办案需要扣押案件当事人的护照，当事人拒交，法院可以提请宣布作废。排除伪造、变造、骗取后，若实际宣布尚待查，无效事由也待查。若查明是骗取的护照，即使尚未收缴，证件也已无效。

`reviewPassport` 始终核同一本护照。第15条第1款核五类机关、办案需要及当事人归属，第2款沿用办案需要并加核拒交。第16条第1款核丧失国籍、遗失、被盗及另有依据的其他情形，第2款核实际宣布及三个独立事由。第17条第1款区分签发机关收缴或宣布与公安机关罚款，2000 至 5000 元内不代定金额。保留原机关名称，不判机构承继、扣押手续、逾期或跨法竞合。

| 条文 | 场景 | 核验边界 | Lean 定理 |
| --- | --- | --- | --- |
| [第15条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L143) | 第1、2款的提请权限 | 核对本证可扣押后，还须当事人拒交。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.request_for_this_passport_iff` |
| [第15条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L150) | 第1、2款的对象 | 已排除属于案件当事人的证件，两项授权均不成立。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.third_party_excluded` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L155) | 第2款与提请的区别 | 可以提请时，伪造、变造、骗取、实际宣布四项仍可全部排除。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.request_without_invalidity_iff` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L164) | 第1、2款与收缴 | 骗取后已收缴，仍须独立检查另有宣布事由且尚未宣布的情形。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.collection_leaves_declaration` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L177) | 第1款的处置与责任 | 收缴与宣布都未实施才肯定尚待处置。拟罚款含两端，刑事责任另核。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fraud_measures_iff` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L190) | 第1款的拟罚金额 | 金额在档内而骗取未明，适用该档仍待定。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.uncertain_fraud_inside_band` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L196) | 第1款与第16条第2款 | 确认骗取而宣布待核，证件无效已成立，收缴证据决定处置是否仍待核。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.pending_declaration_after_fraud` |
| [第15条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L255) | 三态完整刻画 | 五类机关、办案需要、归属和拒交分别决定两项权限的全部三态。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.same_passport_powers` |
| [第16条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L269) | 三态完整刻画 | 伪造、变造、骗取和实际宣布四项共同决定无效判断的全部三态。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.same_passport_invalidity` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L292) | 三态完整刻画 | 骗取、收缴和宣布分别决定尚待处置的全部三态。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fraud_remedy_status` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L277) | 金额范围等价 | 两种刑事认定下范围相同，原先合取、析取与单次判断等价。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fine_band_equivalence` |
| [第17条](../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L286) | 罚款范围三态 | 对所有金额，骗取三态与含端点金额范围共同决定结果。 | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fine_status` |

在仓库根目录运行 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_048 --articles 15 16 17` 检查五款原文，再用 `lake env lean CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean` 复现证件归属、宣布、收缴及 199999、200000、500000、500001 分对照例。逐款投影沿用 `PassportAdministration`（第15、17条）和 `Issuance`（第16条）。
