# 已公开政府信息的获取与诉讼分流

模块 CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation，命名空间 CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation。

[最高人民法院官方全文](https://www.court.gov.cn/fabu/xiangqing/465541.html)：法释〔2025〕8号，2024年12月24日通过，自2025年6月1日起施行。第十五条同时废止法释〔2011〕17号。此处法源以待登记键标识，不是全国法律登记或整条 NormVerify 覆盖；跨期适用、后续修改废止和竞合均须另核。

| 司法解释 | 输入与局部输出 |
| --- | --- |
| 第五条第二款第一项 | 被告主张已经公开时，产生就公开事实举证及向法院提交已告知获取方式、途径等证据的义务；不等于义务已履行、事实已证明或申请人取得信息。 |
| 第十条第二款第四项及主句 | 重复申请已公开信息且有不予重复处理答复时，未立案裁定不予立案，已立案裁定驳回起诉。 |
| 第十二条第（二）项及主句 | 被告诉讼中公开、原告仍要求确认原不予公开或逾期不予答复行为违法时，判决确认违法。 |
| 第十四条第（二）项及主句 | 信息内容已向公众公开，且被告告知获取方式、途径和时间时，判决驳回诉讼请求。 |

`combined_complete` 对任意输入固定顺序和完整三值表达式：举证责任、未立案不予立案、已立案驳回起诉、确认违法、驳回诉讼请求。各分支并列，不据此决定最终案件结论；公开不等于实际获取，是否具备实际可获取性及规则竞合留待法律和事实复核。强 Kleene 合取遇明确否定为否，其余要件成立但某项待核则待核。`public_unknown_time`、`repeat_without_reply` 和 `suit_publication_does_not_erase_claim` 分别展示缺少时间、缺少答复和公开后坚持请求；`burden_independent_of_actual_acquisition` 防止把取得作为举证义务条件。各 `_source_exact` 及 `supporting_heads_exact` 固定法源身份、版本、条款和引句。
