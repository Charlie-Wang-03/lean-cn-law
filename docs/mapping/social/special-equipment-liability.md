## 特种设备限期改正与事故责任如何区分

模块 `CnLaw.Semantics.Social.SpecialEquipment.CorrectionAndLiability`，命名空间 `CnLaw.Semantics.Social.SpecialEquipment.CorrectionAndLiability`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（`cn_06_022`）于2013-06-29通过，2014-01-01施行。

| 条款项 | 判断与边界 | 定理 |
| --- | --- | --- |
| 86.1.2 | 生产、经营、使用单位实际用人从事所列工作，且该人未取得相应资格，才触发本项限改。资格未查清时，单有用人事实不足。 | `equipment_unqualified_stages` |
| 87.1.1 | 电梯、客运索道、大型游乐设施的运营使用单位，设安全管理机构或配专职人员任一即可排除本项。两者均缺才触发限改。 | `equipment_operator_alternatives` |
| 86.1.2 / 87.1.1 | 两条都先核应否责令限期改正。再核已下令且逾期未改，才触发责令停用有关设备或停产停业整顿并处罚款。若无令却记逾期，后阶段未决，前阶段仍可判断。 | `equipment_correction_record` |
| 90.1.1–90.1.3 | 事故责任单位按一般、较大、重大事故分档，分别为10万至20万、20万至50万、50万至200万元。“以上”“以下”按包含本数理解，按整分验证全区间。 | `equipment_unit_amount` |
| 90.1 | 事故与单位的关联或单位责任未确认、等级未知或特别重大时，无法从本条给出区间。 | `equipment_unit_no_band` |
| 91.1.1–91.1.3 | 责任单位主要负责人未依法履职或负领导责任，任一成立即可按上述三档分别取上一年年收入的30%、40%、60%。 | `equipment_principal_percent` |
| 91.1 | 主体关联未确认、两项个人事由均未证实或无法取得明列档位时，不给比例。仅知单位负有责任不足以对负责人定档。 | `equipment_principal_no_rate` |
| 91.1 | 按统领句另查处分。个人事由成立且负责人为国家工作人员时，即使等级未知，处分条件也可成立。 | `equipment_principal_discipline` |
| 92.1 | 核安全管理人员、检测人员或作业人员。两种读法都须未履行岗位职责且该行为造成事故。另对操作规程和有关安全规章制度，分别测试同时违反与违反任一类。 | `equipment_revocation_conditions` |
| 92.1 | 主体已核时，已履职或行为未造成事故均否定本项吊销条件。要求同时违反时，一类明确未违反就足以否定。要求任一违反时，须两类均未违反才由此否定。 | `equipment_revocation_negative` |
| 92.1 | 只违反操作规程时，只要失职和因果均未被否定，两读法即有差异。两者已证实时分别为否和是，因果未明且失职已证实时分别为否和未定。 | `equipment_revocation_divergence` |
| 92.1 | `revocationCandidates.expected` 第一项等于同时违反候选 `bothBreachesCandidate`，第二项等于任一违反候选 `eitherBreachCandidate`，各自的成立条件也随之核对。两者标识不同，同属第92条，依据的施行日均为2014年1月1日。两者均以所列人员身份已确认为适用条件，其他事实待核不影响比较。 | `equipment_revocation_candidates_projections`, `equipment_revocation_candidates_apply` |
| 92.1 | 所列人员未履职且行为造成事故时，一项候选要求同时违反操作规程和有关安全规章制度，另一项只要求违反任一类。 | `equipment_revocation_candidates_hold` |
| 92.1 | 身份和失职已确认。两类均违反时，两种结果都与因果状态相同。仅违反操作规程时，前者恒否，后者随因果而定，因果未明则待核。 | `equipment_revocation_causation_review` |
| 92.1 | 两项文义解释均待核实，均不进入现行规则集。 | `equipment_revocation_candidates_unverified` |
| 92.1 | 对任意日期和事实，即使两种读法结果一致，仅凭这两个待核候选也不能作出现行结论。 | `equipment_revocation_no_current_conclusion` |
| 100.1 | 军事装备、核设施或航空航天器使用的特种设备，任一环境已核实即命中监督管理排除。三者均否才可否定该项排除。 | `equipment_exclusion_scope` |
| 100.2 | 房屋建筑或市政工程工地用起重机械或场（厂）内专用机动车辆，安装或使用监督均可命中。第1款排除已否时，才据工地分句判断有关部门依本法和其他有关法律实施监管的路径。三类环境中只要有一类确认适用或尚待核实，监管路径就保持待核。 | `equipment_construction_route` |
| 100.1–100.2 | 合成对照假定同时满足核设施使用和所列工地设备安装监督条件。工地分句成立，最终监管路径未定，不预设哪款优先。 | `equipment_supervision_overlap` |

每次只核同一事件的一项事由。主体、行为、期限记录、事故等级及设备分类由外部核定。主体不符或未明时不作个人归责，否定仅针对所核事由。第86、87条只核触发条件，不选措施或计算金额。第90条赔偿等责任另核，第91条输出百分数，不折算个案罚款。两条均未列特别重大事故档位，其他法律依据是否适用另核。

**待法学复核的问题**　第92条的“和”可理解为同时违反两类规范，也可把两类规范看作须整体遵守的要求，违反其中一类即可破坏整体。模型并列检验，不选定读法。第100条中，设备位于工地本身不能证明核设施使用它。两款重叠仅作合成对照，不认定现实冲突或立法缺陷。第2款其他行业及具体主管部门不在判断范围内。
