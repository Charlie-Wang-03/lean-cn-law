## 审计资料重复索取限制、核实配合与责令改正

[《中华人民共和国审计法》](https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html)（2021-10-23 修正，2022-01-01 施行，`cn_05_021`）。模块及命名空间 `CnLaw.Semantics.Economic.Audit.MaterialRequests`。

审计法第34、35、36、47条。按同一机关、被审计单位、审计需要与资料项核定。分别核查资料性质、法定渠道取得、需要是否满足及重复性，再将结论接入拒绝或拖延提供的改正事由。

| 条文与证明 | 场景与结论 | 定理 |
| --- | --- | --- |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L44) | 财务、会计资料可独立纳入，业务管理等资料另须核对收支关联。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.scope_iff` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L50) | 纯管理资料的关联未明时，电子渠道和重复性不能补齐关联事实。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.management_link` |
| [第35条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L66) | 法定渠道取得、满足本次需要和重复要求三个条件共同决定禁止。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.bar_iff` |
| [第35条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L71) | 仅有访问权限，未实际取得时，不能据此禁止要求提供。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.access_alone` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L86) | 本项要求须在资料范围内且排除重复禁止，其他法定条件另核。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.request_iff` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L91) | 已取得财务资料且要求重复提供时，能否满足需要未明则保留待定。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.in_scope_repeat` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L96) | 确属新资料时，其他项目已满足需要不触发本项重复禁止。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.fresh_material` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L110) | 综合分析所得资料且需向被审计单位核实时触发配合义务。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.cooperation_iff` |
| [第34条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L114) | 禁止重复索取仍可与依法配合情况核实并存。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.verify_without_resubmission` |
| [第36条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L131) | 进行审计时核信息系统安全性、可靠性或经济性均在列明范围内。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.inspection_iff` |
| [第36条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L136) | 只检查系统经济性仍须满足正在进行审计的条件。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.economy_alone` |
| [第47条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L165) | 区分拒绝拖延提供、已提供资料失实残缺、拒绝阻碍法定检查调查核实。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.correction_iff` |
| [第47条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L172) | 只有拒绝被禁止的重复提供且无其他事由时，不能据此责令改正。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.refused_repeat` |
| [第47条](../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L177) | 独立查明阻碍法定检查等行为时，无须再证明拒绝提供资料。 | `CnLaw.Semantics.Economic.Audit.MaterialRequests.obstruction_independent` |

审计管辖、程序、资料与审计事项的关联等其余适用条件外部核定。系统检查限信息系统分支。独立的不实、不完整及阻碍事实须另证，不判断警告或拒不改正的责任。既有 Audit.Procedure 处理账户查询、封存及审计程序。本题处理要求提供资料及其限制。

### 资料已经够用，仍需配合核实吗？

模块 `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests`，命名空间 `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests`。

[《中华人民共和国审计法》第34至36条、第47条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d75487af344b4412ad0ea78ebef7b543.html)按2021年10月23日修正文本核对，[自2022年1月1日起施行](https://www.spp.gov.cn/spp/zdgz/202110/t20211023_533214.shtml)。以下沿用上文的主体、资料项和其余适用条件。

例如，审计机关已通过法定渠道取得足够的账表，综合分析后仍需单位说明账实差异。单位须配合核实。拒绝重交同一账表本身不能证明阻碍核实。如果已供资料真实完整，阻碍事实待核，责令改正也待核。若另查明所供资料失实，即使阻碍待核，改正事由也成立。

| 条文与证明 | 判断边界 | 定理 |
| --- | --- | --- |
| [第34至36条、第47条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/AuditMaterialRequests.lean#L24) | 法定渠道取得、满足需要且要求重交时，排除以本次拒交或拖延为由责令改正。失实、残缺、违法拒绝或阻碍法定检查调查核实三项按三值析取保留。核实配合与系统检查仍各按自身条件判断。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests.barred_request_effects` |
| [第35、47条](../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/AuditMaterialRequests.lean#L39) | 财会资料已从法定渠道取得且要求重交。把够用性从待核改为肯定，结果由待核转为否定，当且仅当拒交或拖延至少一项尚未排除，且其他事由全部明确排除。 | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests.sufficiency_decisive_iff` |

九个投影按原文和抽取字段分别比对。第34条区分机关权限、单位禁止行为、负责人责任和单位配合义务。第35条区分按规定开放与实际取得且够用。第36条检查权引文包含末句，单位不得拒绝另有记录。进行审计的时间条件见原句，资料和资产检查只对照文本。第47条分开核对初次处理和拒不改正后的追责，计算限责令改正。投影不决定通报批评、警告或后续追责权限。
