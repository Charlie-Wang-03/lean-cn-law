## 印花税的计价替代、免税凭证与申报扣缴管辖

[《中华人民共和国印花税法》](https://jiangsu.chinatax.gov.cn/art/2021/6/10/art_23636_1288.html)（2021-06-10 通过，权威版别键 `2021-06-10`，2022-07-01 施行，`cn_05_063`）。模块及命名空间 `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue`。

| 法条与证明 | 事实与结论 | 定理 |
| --- | --- | --- |
| [第6条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L38) | 未列明金额时，零结算额仍为金额。结算情况待核不能越过顺位。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settled_value_controls`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settlement_missing` |
| [第6条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L44) | 确实不能确定结算金额时，依法应执行政府定价或指导价的，不能用市价填补该口径缺口。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.controlled_price_only`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.settlement_unavailable_iff` |
| [第7条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L74) | 以过户登记时的前一交易日为准。确认无收盘价才用面值，记录待核不够。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.previous_close_first`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.face_only_without_close`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.valuation_missing_iff` |
| [第12条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L107) | 须核实非营利性医疗卫生机构作为采购方。仅作卖方不满足该路径。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.medical_exemption_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.seller_not_buyer` |
| [第12条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L128) | 个人订立电子订单仍须核对相对方是否为电子商务经营者。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.electronic_order_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.counterparty_unresolved` |
| [第12条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L235) | 补齐第 12 条第 1 款第（一）至（六）项其余法定免征凭证及第 2 款国务院减免措施须报全国人大常委会备案的三要件。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.art12_other_exemptions_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.art12_state_council_relief_requires_npcsc_filing` |
| [第13条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L152) | 境内主体转移不动产产权以不动产所在地为准。普通凭证按机构所在地或个人的书立地、居住地分流。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.realty_override`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.personal_venue_iff`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.entity_location` |
| [第14条](../../../CnLaw/Semantics/Economic/StampDuty/PriceAndVenue.lean#L176) | 境外主体的境内代理人待查时，不能确定扣缴，也不默认自行申报；证券登记结算机构作为证券交易扣缴义务人须向机构所在地主管税务机关解缴税款与银行结算利息。 | `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.agent_or_self`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.agent_unresolved`, `CnLaw.Semantics.Economic.StampDuty.PriceAndVenue.art14_securities_withholding_requires_tax_and_interest` |

第6、7条分别限未列明金额的应税合同或产权转移书据、无转让价格的证券交易。不能仅因字段缺失启用替代计价。金额均按本笔计税依据的分值输入，须先核实数量、时点及适用的价格规则。已列金额的处理可对照 `CnLaw.Semantics.StampTaxSchedules` 与 `CnLaw.Semantics.Economic.StampDuty.ScopeAndAdministration`。

第12条现覆盖第一款全部八项免税凭证与第二款国务院减免备案。医疗卫生机构设立须经县级以上人民政府卫生健康行政部门批准或备案，见[财政部、税务总局公告2022年第22号第四部分](https://app.www.gov.cn/govdata/gov/202206/30/486707/article.html)。第13条限境内纳税人的非证券凭证。第14条覆盖境外单位或个人的扣缴/自行申报分流以及证券登记结算机构扣缴解缴义务，境外申报地点另见[税务机关答复](https://tianjin.chinatax.gov.cn/11200000000/0300/030005/20231030142446878.shtml)。

### 逐条原文—规则机器核验（NormVerify）说明

本模块全部条款法源已对齐权威版别键 `2021-06-10` 并接入全法核验叶模块 [NormVerify.lean](../../../CnLaw/Generated/Economic/S063/NormVerify.lean)：第 6、7、13 条完整核验通过；第 12 条（第 1 款上游抽取触发 180 字符截断上限且遗漏第（五）项后段及第（六）至（八）项，第 2 款上游抽取遗漏「报全国人民代表大会常务委员会备案」）与第 14 条（第 1 款后段上游抽取遗漏「具体办法由国务院税务主管部门规定」，其余 2 条记录已核验）均如实保留 100% 逐字词项映射并标记为部分核验，避免掩盖上游抽取缺陷。
