## 评估报告被违规使用，机构何时赔偿、何时可以追偿？

模块 `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse`，命名空间 `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse`。

[《中华人民共和国资产评估法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html)（`cn_05_047`）2016-07-02 通过，依第55条自 2016-12-01 施行。仅核该版。

报告被超范围使用，专业人员同时违反本法并给其他相关当事人造成损失。假设机构已经赔付、重大过失成立，仍须逐笔核定免责范围。`disputed_scope` 中，免责及于本笔时两项均否，明确不及于本笔时两项均成立，范围未决时两项均待核。

第32条第1款映射两项并行限制，第2款映射两类免责主体。旧模型的规范适用判断在使用主体未确认时仍待核。本模型单独判断本笔抗辩，以使用人身份、违反任一使用规则和本笔属于抗辩范围为合取；两项使用要求均遵守时，即使身份待核亦排除该项抗辩。身份为否则仅排除该项抗辩，不直接断定其他责任。第50条同款两句分别映射受损人和过错范围。首句抽取标签 `.penalty` 对应民事赔偿，次句为追偿权。先审免责沿用原模型解释，因果关系、混合原因下的免责范围、是否履行、金额和实际行权另核。不推及其他付款依据、行政或刑事责任。

以下各例均假定评估专业人员违反本法，给委托人或其他相关当事人造成损失，所在机构已履行赔偿责任，且该专业人员有故意或重大过失。若委托人或报告使用人身份待核，但两项使用要求均已遵守，机构赔偿与追偿在模型中均成立。若已确认违规使用，身份待核且本笔损失属于抗辩范围，两项均待核。若已确认违规使用，本笔损失是否属于抗辩范围待核，且身份已确认或待核，两项也均待核。反之，即使已确认违规使用，只要身份被否定或本笔损失明确不属于抗辩范围，模型就排除这项抗辩，赔偿与追偿均成立。

| 条文与证明 | 边界 | 定理 |
| --- | --- | --- |
| [原文](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L326) | 单独固定各模型实际绑定的第32条两款及第50条两句原文。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.source_quotations` |
| [法定列举](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L334) | 对所有枚举输入固定使用限制、免责主体、受损人及追偿过错的成员。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.source_membership` |
| [法源定位](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L140) | 独立固定法律、版次、条号和款号。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.source_positions` |
| [第32条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L149) | 模型接受的两类主体都须列在第32条第2款的法定名单内。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.protected_actor_exhaustive` |
| [第32条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L154) | 对全部三态输入，两类主体均按明确的使用与本笔范围判断。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.defense_full` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L161) | 对任意请求，两项输出分别遵循明确的受损、免责、履行和过错路径。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.resolve_full` |
| [第32条两款](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L172) | 使用人身份成立时，两类免责主体的使用判断与旧模型相接，另核本笔范围。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.defense_scope` |
| [第32条两款](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L181) | 确认主体后，违法或超范围任一成立且本笔在免责范围内，即可免责。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.defense_iff` |
| [第50条两句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L216) | 免责已排除时，两个输出均与原赔偿模型一致，包括待核状态。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.recover_original` |
| [第50条第一句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L225) | 专业人员违反本法，导致委托人或其他相关当事人损失，且本笔免责已排除。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.compensation_iff` |
| [第50条第二句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L234) | 本条赔偿成立并已履行，故意或重大过失任一成立即可追偿。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.recourse_iff` |
| [第50条两句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L242) | 违法被否、两路致损均被否、免责成立、未履行或两种过错均被否，任一即阻断追偿。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.recourse_barred_iff` |
| [第50条两句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L276) | 违法致损已明、免责待核且未赔付，赔偿待核，追偿已排除。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.unpaid_open_defense` |
| [第50条两句](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L289) | 超范围使用、其他相关当事人受损、已赔且有重大过失时，两项输出随免责范围同步反转。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.disputed_scope` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L190) | 身份为否、两项使用要求均遵守或本笔不在范围内，任一即可排除该项抗辩。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.defense_negated_iff` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L200) | 对照身份待核、合规使用时的旧适用判断与本项抗辩。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.compliant_unknown_identity` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L205) | 本笔范围成立而身份和违规待核时，抗辩仍待核。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.open_identity_and_violation` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L210) | 身份为否仅排除此项抗辩。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.non_user_no_defense` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L254) | 将免责条件展开至赔偿出口的全部输入。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.compensation_inputs_iff` |
| [第32、50条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean#L264) | 追偿出口同时包含赔偿、履行及过错的全部条件。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse.recourse_inputs_iff` |

在仓库根目录复核全文并编译模块。

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_05_047 --articles 32 50 --file CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean
lake env lean CnLaw/Semantics/Economic/AssetAppraisalAndAudit/ReportLossRecourse.lean
```
