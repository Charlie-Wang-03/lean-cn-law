## 私募基金的募集、份额转让与登记备案

[募集模型](../../../CnLaw/Semantics/CivilCommercial/PrivateFunds/Fundraising.lean)与[登记备案模型](../../../CnLaw/Semantics/CivilCommercial/PrivateFunds/RegistrationFiling.lean)以[《私募投资基金监督管理条例》](https://flk.npc.gov.cn/detail?id=ff80818188c8b06b01898afbf07b6a96)（国务院令第 762 号，2023 年 9 月 1 日施行，见[条例语料](../../../corpus/private_fund_regulation.md)）的仓库语料骨架为依据，募集模型并以版本化法源引用《证券投资基金法》（2015 年修正，全国目录 cn_03_018）第 87 条第 1 款作为二百人上限的依据。判定型事实一般以 FactStatus 输入（未核定的事实标为未定，结论还取决于其他事实），人数与经过的工作日数、月数以 Nat 输入，第 22 条第 1 款备案情形的募集是否完毕与是否已备案两个状态以 Bool 输入。两个模型的 sources_live 分别检查条例生效日和相关条文的现行有效状态。关联赛道见 [#2112](https://github.com/lean-cn-law/lean-cn-law/issues/2112)。

份额转让、募集与登记备案核对使用[语料清单](../../../corpus/manifest.json)中的条例编号 `private_fund_regulation`。版本日期为 2023 年 7 月 3 日，施行日期为 2023 年 9 月 1 日。条例第 18 条第 1 款的引文保留全款，募集条件只检查首句。法源登记和原文完整性分别核对。

募集模块 `CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising`，命名空间 `CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising`。

[份额转让](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/PrivateTransferEligibility.lean)的模块 `CnLaw.Semantics.CivilCommercial.SecuritiesFunds.PrivateTransferEligibility`，命名空间 `CnLaw.Semantics.CivilCommercial.SecuritiesFunds.PrivateTransferEligibility`。

登记备案模块 `CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling`，命名空间 `CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling`。

合格投资者身份、是否为他人代持、是否向不特定对象宣传推介、是否已经登记、是否使用相关名称、是否进行投资活动、是否属于名称使用的除外情形、是否全部清算完毕、12 个月内是否已备案首只或新基金，以及经过的工作日数和月数，均由调用方提供。累计投资者人数按条例第 18 条第 1 款的“累计”口径输入，穿透核查和合并计算由外部完成。模型不处理合格投资者的具体标准（第 18 条第 3 款），不处理第 19 条适当性匹配，也不计算工作日和日历期间。

| 条文 | 核验规则 | Lean 证明 |
|---|---|---|
| 条例第 18 条第 1 款首句 | 第一项只查累计人数是否超限。第二项还查是否只向合格投资者募集或转让。人数未超限时，若资格待核，只有第二项待核。超限则两项均为否。 | `art18_iff`、`art18_binding_results`、`cap_inclusive`、`cap_exceeded`、`nonQualified_fails` |
| 基金法第 87 条第 1 款 | 对适用本款的非公开募集基金，须向合格投资者募集，合格投资者累计不得超过二百人。全部合格时，二百人符合人数要求，二百零一人超限。 | `statutory_cap_applied`、`statutory_cap_boundary` |
| 条例第 20 条 | 向不合格者或代持者募集或转让、向不特定对象宣传推介、虚假片面夸大宣传推介、以托管人名义宣传推介、承诺保本或最低收益，六项中任一项成立即违反。全部排除才可否定违反，其余情形待核。 | `art20_iff`、`art20_negated_iff`、`art20_binding_result`、`guarantee_violates`、`guarantee_witness`、`non_qualified_witness`、`nominee_unknown_witness` |
| 条例第 18 条第 1 款首句与第 20 条 | 人数未超限且六项禁止情形均已排除，才满足合并条件。超限或已查实任一禁止情形，合并条件不成立。其余情形待核。 | `compliant_iff`、`compliant_negated_iff`、`compliant_binding_result`、`compliant_witness` |
| 仅投资者资格影响结论时 | 人数恰好达到上限且其余五项禁止情形均已排除。即使参与者资格待核，人数条件仍成立，另三项判断待核。 | `eligibility_at_limit` |
| 基金法第 92 条第 2 款转引第 87、91 条 | 实际转让须满足对象和人数要求，还须排除第 91 条所列禁止情形。超限、存在不合格者参与或查实任一禁止情形，均可否定转让条件。人数未超限、没有查实阻却条件但仍有事实待核时，转让判断待核。 | `transfer_established_iff`、`transfer_negated_iff`、`transfer_undetermined_iff` |
| 基金法第 92 条两款的不同作用 | 合同判断只查签约和合同条款。转让判断另查转让事实及两条转引条件。未发生转让时，条件式为真仅表示本款未触发。 | `contract_result`、`transfer_result` |
| 条例第 10 条第 4 款 | 任何单位或个人未经登记，使用“基金”或“基金管理”字样或近似名称进行投资活动，且无适用的除外规定时，本款禁止该行为。已登记、适用例外、未使用相关名称或未进行该投资活动，任一项即可排除本款禁止。其余情形待核。 | `name_use_prohibited_iff`、`name_use_negated_iff`、`name_use_undetermined_iff`、`name_use_binding_result`、`registered_name_allowed`、`non_investment_name_allowed`、`name_without_investment_not_prohibited`、`exception_name_allowed` |
| 条例第 14 条第 1 款第（四）项 | 自管理人登记之日起，超过 12 个月且期内未备案首只私募基金，事由成立。仍在期内或已按期备案，事由不成立。只有超期且期内备案事实待核时，结果才待核。 | `noFirstFundWithinYear_iff`、`first_fund_negated_iff`、`first_fund_undetermined_iff`、`twelve_month_boundary`、`first_fund_unknown` |
| 条例第 14 条第 1 款第（五）项 | 所管理的私募基金尚未全部清算，事由不成立。是否全部清算待核，结果待核。确认全部清算后，自清算完毕之日起另算 12 个月。超期且期内未备案新基金，事由成立。仍在期内或已按期备案，事由不成立。超期且期内备案事实待核，结果待核。 | `noNewFundAfterLiquidation_iff`、`new_fund_negated_iff`、`new_fund_undetermined_iff`、`liquidation_twelve_month_boundary`、`liquidation_requires_all`、`liquidation_unknown_preserved`、`new_fund_unknown_after_liquidation` |
| 条例第 14 条第 1 款的两项注销事由 | 第（四）项或第（五）项任一成立，登记备案机构应当及时注销管理人登记并予以公示。两项均排除时仍须另查其他事由。模型分别返回两项结果，不判断第二款的注销前程序。 | `deregistration_binding_results`、`registration_sources` |
| 条例第 22 条第 1 款 | 私募基金管理人应自募集完毕之日起 20 个工作日内向登记备案机构报送材料，办理备案。第 20 个工作日仍在期内，第 21 个工作日起逾期。期内和逾期都区分已备案与未备案。募集未完毕且尚未备案、经过工作日数为零，期限尚未起算。募集未完毕时，若已备案或经过的工作日数为正，输入矛盾，返回 `none`。 | `filing_binding_result`、`filing_boundary`、`filing_none_iff`、`not_started_iff`、`filed_in_time_iff`、`within_period_iff`、`overdue_filed_iff`、`overdue_unfiled_iff`、`contradictory_not_completed_filed` |

### 登记与备案事实如何核对

登记备案模块的五处引文按[国务院令第 762 号公布文本](https://www.mee.gov.cn/zcwj/gwywj/202307/t20230710_1035724.shtml)核对。第 10 条第 4 款引全款，第 14 条第 1 款引用引领句和第（四）、（五）项，第 22 条第 1 款只引用引领句。[国家行政法规库](https://xzfg.moj.gov.cn/front/law/detail?LawID=1673)第 14 条两项序号用半角括号，此处按固定语料保留全角括号。

- 第 10 条只核同一主体是否在该投资活动中使用相关名称。名称是否近似，以及法律、行政法规和国家另有规定的例外是否适用于该行为，均由外部核定。已确认未经登记并用该名称投资时，例外待核会使结论待核。若查明没有进行该投资活动，即使例外待核也能排除本款禁止。排除本款禁止不能证明投资活动全面合法。
- 第 14 条由外部分别核定登记和全部清算完毕两个起点、各自是否超期及期内备案事实。12 表示期间末，13 是已超期的示例。超过期间末即按大于 12 输入，无须等满 13 个月。不能截去不足整月的部分来推算是否超期。
- 第 22 条须查明募集和备案状态，工作日数由外部核定。已备案的计至办理时，未备案的计至核查时。例如第 20 个工作日已备案，第 21 个工作日核查仍属按期办理。模型不计算节假日顺延，也不判断登记或备案材料是否齐备。

罚则对应关系：第 44 条针对未依第 10 条登记而使用相关名称进行投资活动的情形；第 48 条针对违反第 17、18、20 条关于合格投资者管理和募集方式等规定的情形；第 50 条针对违反第 22 条第 1 款未对募集完毕的私募基金办理备案的情形。模型只刻画上述规则条件，不计算罚款数额，也不判断个案责任。第 50 条的“未……办理备案”是否包括逾期办理，条文没有直接写明，模型不作这一认定，因此在输出中分开保留逾期已备案与逾期未备案。

**私募基金专题 · [#2112](https://github.com/lean-cn-law/lean-cn-law/issues/2112)**

- 调用方先核定适用的人数上限 `cap`。仅在适用[《证券投资基金法》第 87 条第 1 款](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html)时，按该款传入二百人。公司、合伙企业等组织形式另须核对相应法律的人数限制。
- 条例输入是已核定的单只基金累计投资者总数。基金法本款另问合格投资者累计人数。两项人数按同一范围统计，只有排除不合格者参与时，才在证明中将两者等同。资格待核或有不合格者参与时，不能从总人数推出合格投资者人数。
- `compliant` 只检查条例第 18 条第 1 款首句和第 20 条。未覆盖为单一融资项目设立多只基金、拆分转让等规避行为，不能据此认定募集全面合规。
- 第 20 条再次规定“不得向合格投资者以外的单位和个人募集或者转让”，与第 18 条第 1 款重叠；模型中 nonQualified 同时进入第 18 条合规判断和第 20 条违反判断，见 non_qualified_witness。
- 第 32 条第（三）项也禁止提供、报送信息时承诺保本保收益，并由第 56 条规定罚则，与第 20 条、第 48 条的适用范围不同。本模型只处理第 20 条。

### 份额转让的两项判断

[基金法第 92 条第 2 款](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html)要求份额转让符合第 87 条和第 91 条。`transferReview` 沿用第 92 条的合同事实和是否发生转让的认定，重新计算两项转引条件，覆盖输入中的原有判断。

- 先核定受让资格和转让后的累计人数。第 87 条第 2 款所涉资格条件由外部核定。
- 另查第 91 条所列募集对象、公众媒体及讲座等推介事实。该条的模型输出为是表示存在禁止行为，因此须取反后再交给转让判断。两组事实由外部核定，涉及同一事实时口径须一致。
- 条例第 20 条还涉及代持、承诺保本等情形。仅查实保本承诺可以认定违反该条，不能据此直接推定违反基金法第 91 条。合同条款齐备也不能补正违规推介。
