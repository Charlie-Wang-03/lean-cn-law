## 个人所得税征管协作：纳税人识别、扣缴缴库与跨部门信息协助

模块 CnLaw.Semantics.Economic.Taxation.IndividualTaxAdministration，命名空间 CnLaw.Semantics.Economic.Taxation.IndividualTaxAdministration。

[《中华人民共和国个人所得税法》](https://www.gov.cn/xinwen/2018-09/01/content_5318219.htm)（`cn_05_002`）1980-09-10 通过，2018-08-31 第七次修正，2019-01-01 起施行。本专题核对第9、14、15条；第10条与第13条由既有模块 `IndividualFiling` 处理，本模块复用其结果与时间计算基础，不重复第13条已有模型。

| 条文 | 判断与边界 | 证明 |
| --- | --- | --- |
| 第9条第1款 | 所得人为纳税人；支付所得的单位或者个人为扣缴义务人，单位与个人均可成为扣缴义务人。 | `art9_taxpayer_iff`、`art9_taxpayer_negated_iff`、`art9_agent_iff`、`art9_agent_negated_iff` |
| 第9条第2款前两句 | 有中国公民身份号码的，以该号码为纳税人识别号；没有的，由税务机关赋予纳税人识别号；身份号码情况待核时不预先选定来源。 | `art9_id_designation_iff`、`art9_id_authority_iff`、`art9_id_pending_iff` |
| 第9条第2款第三句 | 扣缴义务人扣缴税款时，纳税人应当向扣缴义务人提供纳税人识别号；未发生扣缴时不触发。 | `art9_provision_duty_iff`、`art9_provision_no_duty_iff` |
| 第14条第1款期限 | 预扣、代扣所属月份的次月十五日为法定基准日，十二月对应次年一月十五日；非法日期返回空值。配套规则调整后的实际期限作为独立输入，不臆造法定休息日顺延。 | `art14_deadline_rollover`、`art14_deadline_same_year`、`art14_deadline_invalid`、`art14_actual_no_adjustment`、`art14_actual_with_adjustment`、`art14_actual_invalid_adjustment` |
| 第13条与第14条期限边界 | 次月十五日基准日与既有第13条第1款基准日算法同构，并与第13条第2款的次年六月三十日严格区分、不得混适用。 | `art14_deadline_eq_filing_base`、`art14_deadline_distinct_from_missed_payment` |
| 第14条第1款两项义务 | 已预扣、代扣税款后，缴入国库与报送扣缴申报表是两项独立义务，分别输出、互不替代。 | `art14_remittance_breach_iff`、`art14_filing_breach_iff`、`art14_remittance_performed_iff`、`art14_filing_performed_iff`、`art14_remittance_notTriggered_iff`、`art14_filing_notTriggered_iff`、`art14_remittance_pending_iff`、`art14_filing_pending_iff`、`art14_components_independent` |
| 第14条七类状态 | 区分无扣缴义务人、应扣未扣、已扣未缴库、已缴库未报送、已报送未缴库、全部履行、事实待核七类状态，两两不同；无扣缴义务人与应扣未扣分别对应第13条第1款、第2款，由既有 `IndividualFiling` 另核期限。 | `art14_state_noAgent_iff`、`art14_state_agentFailed_iff`、`art14_state_withheldNotRemitted_iff`、`art14_state_remittedNotFiled_iff`、`art14_state_filedNotRemitted_iff`、`art14_state_fullyPerformed_iff`、`art14_state_pending_iff`、`art14_states_pairwise_distinct`、`art14_failed_withholding_not_remittance_state` |
| 第14条第2款 | 纳税人或者扣缴义务人为纳税人办理汇算清缴退税均适用；先经税务机关审核，再按照国库管理的有关规定办理退税；不另设审核标准或退税额。 | `art14_refund_notApplied_iff`、`art14_refund_applicationPending_iff`、`art14_refund_awaitingReview_iff`、`art14_refund_treasuryPending_iff`、`art14_refund_completed_iff`、`art14_refund_both_applicants` |
| 第15条第1款 | 有关部门应当协助税务机关确认纳税人的身份、金融账户信息（两项义务）；有关部门应当向税务机关提供六项专项附加扣除信息。部门范围为开放列举，是否属于该范围由外部事实核定。 | `art15_identity_assist_iff`、`art15_identity_assist_negated_iff`、`art15_account_assist_iff`、`art15_account_assist_negated_iff`、`art15_deduction_info_iff`、`art15_deduction_info_negated_iff`、`deductionInfoTerms` |
| 第15条第2款 | 税务机关核验义务、不动产转移登记查验义务、股权变更登记查验义务分别判断，互不替代。不动产转移登记查验以“个人转让不动产”为前提：企业之间办理转移登记或非个人转让不触发本项个人所得税完税凭证查验义务；个人转让为否定、待核、成立且已办理登记未查验时分别为否定、待核、成立。 | `art15_tax_verification_breach_iff`、`art15_transfer_check_breach_iff`、`art15_transfer_check_requires_individual_transfer`、`art15_equity_check_breach_iff`、`art15_tax_verification_negated_iff`、`art15_transfer_check_negated_iff`、`art15_equity_check_negated_iff`、`art15_check_components_independent` |
| 第15条第2款效力边界 | 本条只设查验义务；未查验仅表示查验义务未履行，不得仅因登记机关未查验完税凭证就推出交易无效。`registryCheckEffect` 的输入域限于第15条第2款查验义务已触发的登记环节（个人转让不动产办理转移登记、个人转让股权办理变更登记）；企业间转移登记等未触发情形不在该模型输入域内，义务是否发生应读取 `transferCheckDuties` 前置分量。 | `art15_registry_effect_iff`、`art15_unchecked_no_invalidity` |
| 第15条第3款 | 依法将纳税人、扣缴义务人遵守本法的情况纳入信用信息系统，并实施联合激励或者惩戒；纳入与联合措施分别判断，无法定依据时不触发。 | `art15_credit_breach_iff`、`art15_credit_measure_breach_iff`、`art15_credit_performed_iff`、`art15_credit_notTriggered_iff`、`art15_credit_pending_iff`、`art15_credit_measure_performed_iff`、`art15_credit_measure_notTriggered_iff`、`art15_credit_measure_pending_iff`、`art15_credit_no_lawful_basis_not_triggered` |
| 第15条信息缺失边界 | 无信息缺失且无独立认定依据时输出无依据；仅存在信息缺失而无独立依据时，信息缺失仅构成证据不足，不得直接推出偷税或者违法成立；独立认定依据待核，或独立认定依据已否定且信息缺失待核时，结果待核；已有独立认定依据成立时直接认定独立认定，不因信息缺失待核而转为待核。偷税认定须另有独立依据。 | `art15_missing_info_no_evasion`、`art15_evasion_independent_iff`、`art15_evasion_noBasis_iff`、`art15_evasion_insufficient_iff`、`art15_evasion_pending_iff`、`art15_evasion_missing_only_insufficient` |

第14条的次月十五日按公历月份直接计算，不折算为固定天数；配套规则调整后的实际期限与法定基准期限分开登记。所有三态输入为已核事实，待核状态不当作否定。退税阶段以“审核/国库办理尚未证实完成”的待办阶段表示，不据此断定事实上一定未完成；第14条缴库与报送义务状态只读履行事实，不判断当前是否逾期。在仓库根目录运行 `lake env lean CnLaw/Semantics/Economic/Taxation/IndividualTaxAdministration.lean` 可复核全部定理。