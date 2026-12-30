## 校园周边经营、未成年人交易和公共场所烟酒如何分流处罚

[《中华人民共和国未成年人保护法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_54358c05e57642ab895176413f7cd4d7.html)（`cn_06_005`），2020 年修订自 2021-06-01 施行，采用 [2024-04-26 第二次修正并施行版](https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml)。模块及命名空间 `CnLaw.Semantics.Social.MinorsProtectionLaw.OperatorAndPublicFines`。

| 法条 | 核验问题 | 定理 |
| --- | --- | --- |
| 第58条 | 学校、幼儿园周边禁设与禁入分别审查。国家法定节假日仅排除游艺场所电子游戏设备提供禁令，不能免除标志或要求出示身份证件的义务。 | `venue_exception`、`site_and_sign`、`identity_checks` |
| 第59条第1、2款 | 销售烟酒彩票与兑付彩票奖金任一即可进入第1款的未成年人交易审查。集中活动公共场所吸烟或饮酒适用第2款，即使行为人是经营者。 | `sale_and_public_use`、`route_partition` |
| 第60条 | 提供与销售独立。其他物品的严重伤害风险、是否为购买者、年龄是否难判分别输入。 | `dangerous_transfer`、`transfer_and_check`、`linked_pending_facts` |
| 第123条 | 相关经营者违反第58条、第59条第1款或第60条，主管部门按职责限期改正、警告、没收违法所得。拒不改正或情节严重触发停业整顿或吊销证照。普通档可并处五万元以下罚款，重档可并处五万元至五十万元罚款。 | `operator_amounts`、`aggravated_amount`、`operator_band_agreement`、`measures_partition`、`common_measures_survive` |
| 第123条两档交点 | 加重事实待定时，不并罚与恰好五万元在两档均可选。相差一分就需进一步查明档位。超过五十万元两档均排除。 | `pending_tier`、`unresolved_amount`、`both_discretionary`、`joint_endpoint_controls` |
| 第124条 | 行为人改正、警告，可并罚至五百元。场所管理者未及时制止，警告并罚至一万元。是否及时制止待定不影响已确定的行为人责任。 | `public_amounts`、`public_mixed_amounts`、`public_band_agreement`、`public_controls` |

一次输入一个审查场景，专属义务在相应主体及业务范围内核验。周边范围、场所和物品类别、执法所据事实等由外部认定。模型沿用 `LegalLiability` 的共有措施口径，不选择主管部门、具体停业或吊证措施，也不合并多个事件的罚款。

`operatorChoice` 和 `publicChoices` 判断该路径是否触发且拟议并罚方案在范围内。`none` 表示不并罚，`some n` 表示实罚 n 分，零分不编码为实际罚款。否定可能源于路径未触发或方案超界，须结合 `measures` 区分。
