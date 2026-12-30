## 邮政法中邮件损失、查询与汇款退款的否定条件

[《中华人民共和国邮政法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html)（2015-04-24 起施行的版本，`cn_05_006`）

模块与命名空间均为 `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence`。

汇款人已经在一年内持收据查询，查复期是否届满仍待核。尚未查到汇款时，能否直接否定退款？只证明退款成立的情形，无法排除把缺证当作查复期未满。

按原模型逐项核对两条损失路径、免责、禁止限责及查询结果，区分查询期与查复期，给出查询资格成立而退款条件被排除的精确范围。 以下定理直接调用[原模型](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiry.lean)。

| 法条与证明 | 情形 | 判断依据 | 定理 |
| --- | --- | --- | --- |
| [第45条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L15) | 适用本章 | 业务不属普遍服务，或丢失、损毁、短少三项都排除，才否定本章的邮件损失路径。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.chapter_negated_iff` |
| [第45条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L20) | 转适用民事法律 | 须在普遍服务范围外且有损失，范围内或损失全部排除则不走本条转致路径。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.civil_route_bounds` |
| [第45条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L30) | 业务范围待核 | 范围未知时，两条路径同时被排除恰好等价于三种损失均被排除。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.no_route_with_unknown_scope_iff` |
| [第46条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L36) | 平常邮件免责 | 故意或重大过失致损的任一项成立，即排除本项免责。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.ordinary_exemption_negated_iff` |
| [第47条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L41) | 禁止援用限责 | 要排除禁令，须故意和重大过失致损均排除，且营业场所及单据两处提示均合格。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.limit_bar_negated_iff` |
| [第48条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L47) | 给据邮件免责 | 不可抗力被排除或邮件保价，另须物品性质、合理损耗、寄件人过错、收件人过错四项致损均排除。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.recorded_exemption_negated_iff` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L55) | 给据邮件查询 | 核对收据与对应期限，国际邮件只用180日，国内邮件只用一年。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.inquiry_bounds` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L66) | 查复后转赔偿 | 国际或规定边远地区60日，其他30日。查复期未满或已查到则排除转第47条。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.reply_window_and_referral` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L74) | 期内索赔 | 查询期未满、已期内查询或已期内索赔，任一即可排除本款不再担责的事由。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.lapse_negated_iff` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L79) | 汇款查询 | 持收据且在一年内方满足查询条件。任一明确不符即排除。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.remittance_inquiry_bounds` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L86) | 退款条件及金额 | 无收据、已过查询期、查复期未满或已查到，排除本路径退款。查复期为20日，应退时本金与费用相加。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.refund_bounds` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L93) | 可查但暂不退款 | 查询合格且退款已排除，恰在有收据、期内查询且查复期未满或已查到时。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.inquiry_without_refund_iff` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L268) | 查询资格待核 | 持据与适用期间都未被否定，至少一项仍待核。国内用交寄起一年，国际用180日。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.mail_window_pending` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L278) | 转第47条待核 | 国际或规定边远地区60日，其他30日。期满未查到尚不能确认，且未能确认期未满或届满时已查到。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.mail_deadline_and_pending_referral` |
| [第49条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L292) | 不再担责待核 | 查询期届满、期内未查询、期内未索赔三项均未被否定，至少一项待核。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.mail_lapse_pending` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L301) | 查询与退款分别待核 | 先查持据与汇款起一年内，再查是否期满及届满时是否查到。各阶段均须没有否决事实且仍缺要件证据，才保留待核。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.remit_pending` |
| [第50条](../../../CnLaw/Semantics/Economic/PostalServices/LossAndInquiryEvidence.lean#L314) | 告知期与退款项目 | 自用户查询起20日内告知汇款人。只退本金的差额在费用为正时才显现，零费用也不能删去费用项目。 | `CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence.remit_deadline_and_components` |

第46至50条以普遍服务范围及相应业务种类已核定为前提。起算、顺延、届满与国际业务特别规则另核。一年按公历核验。金额以分计，汇款本金和费用之和只在应退款时适用。单项抗辩不决定最终赔款。

八个投影分别对应给据邮件五条记录和汇款三条记录。邮件首条记录合并了国内和国际两种查询期。第50条末句明列查复期满未查到汇款，旧模型按同一次合格查询串联三句。未告知不能证明届满时未查到。第34条逾期未兑领另行处理，第49条第3款不移用于汇款。定理核对指定短语与模型输出，实际抽取记录仍须独立核验。
