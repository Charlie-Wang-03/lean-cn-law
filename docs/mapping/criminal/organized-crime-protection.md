## 保护措施并用时，谁执行，谁可以受保护？

[《中华人民共和国反有组织犯罪法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html)（`cn_08_003`，2021-12-24 通过，2022-05-01 施行），第62至64条。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=29)列为2021年通过。

模块 `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`，命名空间 `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`。在原有单项审查基础上，按同一方案合并程序缺口，按同一工作人员匹配关系。

| 条款与投影 | 判断与边界 | 定理 |
| --- | --- | --- |
| 第62条第1款第一句 `policeProjection` | 第61条第三项禁止接触、第四项人身和住宅专门保护分别由公安机关执行。一项执行正确不能补正另一项。 | `gap_iff`、`no_gap_iff`、`gap_pending_iff` |
| 同款第二句 `identityProjection` | 第61条第五项变更身份要求国务院公安部门批准并组织实施。已批准而组织实施待核，其他项执行无误时仍待核。 | `organization_decisive`、`approval_pending` |
| 第62条第1款并用 | 第61条保护条件成立、第三至五项并用且确有身份变更时，将原模块 `OrganizedCrimeOfficialLiabilityAndCooperation` 的三次单项权限结果分别取反再作析取，恰得方案缺口。 | `concurrent_eq_individual` |
| 第62条第2款 `assistanceProjection` | 公检法依法采取保护措施才触发有关单位和个人配合义务。该前提待核时，确认有关且未配合时缺口待核。依法采取被排除、主体无关或已配合，任一成立即无本款配合缺口。 | `assistance_gap_iff`、`assistance_no_gap_iff`、`adoption_unresolved` |
| 第62条第1款计算来源 | 执行与身份计算模型均绑定完整款。 | `procedure_sources_exact` |
| 第62条第1款并用来源 | 并用计算继承完整款，并保留身份模型关联来源。 | `procedure_gap_source_exact` |
| 第62条第1款逐句来源与维度 | 两个投影模型分别绑定精确单句、版次及款项，并锁定各自映射维度。 | `paragraph62_facet_binding` |
| 第62条第1款精确分解 | 两句原文精确拼成完整款，摘录与计算来源对应同一分解。 | `paragraph62_exact_decomposition` |
| 第62条第1款解码 | 两个投影各自解码相应维度，并拒绝交叉动作。 | `paragraph62_projection_decode` |
| 第62条第2款来源 | 配合缺口的实际计算入口绑定完整第二款。 | `assistance_source_exact`、`paragraph62_assistance_decomposition` |
| 第63条 `reference` | 实施有组织犯罪者配合侦查、起诉、审判等，对侦破或查明事实任一方面起重要作用，可参照证人保护规定。 | `reference_iff`、`reference_excluded_iff` |
| 第64条 `staff` | 办案执法、司法人员及其近亲属可受人身保护、禁止接触等措施保护。甲办案与乙有亲属关系不能拼接成资格。 | `staff_iff`、`staff_excluded_iff` |
| 第63、64条合并审查 | 同一对象有任一依据即可。仅在第63条已排除、关联已查尽且逐一排除时，两条依据才都排除。未查尽又无肯定依据时保留待核。 | `available_iff`、`exhausted_iff`、`incomplete_pending` |
| 第63条第1款来源 | 参照证人保护的模型来源记录等于该法2021-12-24版第63条第1款及其官方原文；等式不证明事实或法律解释。 | `reference_source_exact` |
| 第64条第1款来源 | 办案工作人员及其近亲属保护模型的来源记录等于该法2021-12-24版第64条第1款及其官方原文；等式不证明事实或法律解释。 | `staff_source_exact` |

例如，第63条已排除。甲办案，但申请人既非甲本人也非其近亲属。乙是申请人的近亲属，具有司法工作人员身份，但未办理该案。若已查尽，两条依据都可排除。若仍可能有其他关联，结论待核。若乙也办理该案，即使未查尽，第64条依据也已成立。

重要作用、近亲属、措施的依据与合法性须另核。资格成立不强制选择措施，第64条例示未封闭，亦不按名称推定适用第61条。程序缺口否定可能源于不适用，不能推断整体合法。原模型的权限审查结果不能代替对依法采取的独立核实。

第63、64条识别可受保护的对象，不能单凭这两条确定措施实施主体。原有的 `referenceProjection`、`staffProjection` 占位接口始终不解码，仓库内没有跨模块消费者，现已删除；两条未登记为已核验投影。资格的肯定、排除和未查尽边界分别由上表定理证明，不能据此认定实施主体。

`reference_source_exact` 和 `staff_source_exact` 分别将第63、64条模型绑定到 2021-12-24 版的法律编号、条款位置和官方原文；这只检验来源记录，并不替代法学解释或事实核实。依据：[全国人大常委会公报 2022 年第1期第8页](https://wb.flk.npc.gov.cn/flfg/PDF/1425b2e5dddb41e78ff6982cd7e131ec.pdf#page=8)。

映射词为不含句末标点的原文节选；分解定理以实际映射条目按顺序补足标点，证明恰等于各计算入口引用的完整款。第1款两项各解码不同的事项和维度；来源等式仅记录原文与版本，不代替事实或法学核实。
