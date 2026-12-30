## 单位完成新设备培训后，特种作业人员还需满足哪些上岗条件？

模块 `CnLaw.Semantics.Social.WorkplaceSafety.TrainingAndEntry`，命名空间 `CnLaw.Semantics.WorkplaceSafety.TrainingAndEntry`。

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）自 2002-11-01 施行，[2021-06-10 修正内容自 2021-09-01 生效](https://www.mem.gov.cn/hd/gzly/lyhf/202110/t20211013_399934.shtml)。仓库沿用该版定位。[2026-11-06 修改决定](https://www.mod.gov.cn/gfbw/qwfb/16498472.html)自公布之日起施行，修改本法第 8 条第 1 款，未涉及下表条款。2026-12-19 核对应急管理部网页和[第四次修正文本](https://nirp.chinacdc.cn/fsaqssjb/fswsfgbzsjb/fgsjb/flsjb/202611/P020261118556976283242.pdf)，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。第 21、25 条引导句末尾，应急管理部网页用半角冒号，镜像和第四次修正文本用全角冒号，节录止于冒号前。

每次核对同一单位、相应主体及同一次拟上岗。主体不符或身份未明，该项判断未定。证据冲突的事实填未定。第 28、30 条可分别查询，联核须先确认两种身份。限制均未命中也不等于取得上岗许可。

| 条款 | 事实与判断 | 证明 |
| --- | --- | --- |
| 21(1)(3) | 主要负责人组织制定计划后，还须实施。已制定但实施情况不明，履职未定。 | `training_plan_evidence` |
| 25(1)(2) | 逐一核对安全生产管理机构或管理人员。参与即可满足组织或参与这一要求，但未如实记录仍不满足本项。 | `training_record_evidence` |
| 27(1) | 主要负责人或安全生产管理人员均须具备与本单位业务相应的知识和管理能力。兼任者即使参与培训且如实记录，也不能据此补足管理能力或计划实施。 | `safety_competence_evidence`、`training_roles_distinct` |
| 28(1) | 从业人员未经安全生产教育和培训合格，禁止上岗。仅缺合格证据时结论未定。 | `worker_training_bar` |
| 29(1) | 采用新工艺、新技术、新材料或使用新设备，任一成立即触发单位对从业人员的专门教育培训义务。另查该义务是否已触发而未履行。全部否定才排除触发。 | `innovation_training_trigger`、`innovation_training_scope`、`innovation_training_omission` |
| 30(1) | 特种作业人员上岗前须按国家有关规定经专门安全作业培训并取得相应资格。缺一即受限。 | `special_work_bar` |
| 28(1)、29(1)、30(1) | 同属从业人员的特种作业人员，一般培训合格、专门安全作业培训、相应资格任一明确欠缺即受限。无明确欠缺但有未核事实则未定。即使单位完成新设备培训，仍不能替代相应资格。 | `combined_training_bar`、`combined_training_unresolved`、`equipment_training_no_substitute` |

仅核表内分句。身份、业务匹配、何为新工艺等变化、培训完成和资格取得均须外部核实。未评价主管部门考核、档案建立、技术防护或处罚。

## 附：跨法对照——《安全生产法》第 30 条上岗限制与《劳动法》第 55 条义务合规

本模块 `specialBar` 输出的是「是否命中第 30 条上岗限制」指标（`.established` 表示限制命中），而劳动法第 55 条既有模型 `art55QualificationDutyCompliance` 输出的是「义务是否合规」（`.established` 表示合规）。两者极性相反，本模块 `CrossStatuteBridge` 段在不改动任何既有定义的前提下补一组纯对照定理：

- 对照输入映射 `bridgeArt55Facts` 把同一组主体条件、专门培训、相应资格三态事实同时映射给两侧对应槽位，仅用于比较模型行为，不合并两部法律的岗位目录或外部认定口径；`bridge_art55_assess_compliance` 连接组合输出第二分量。
- `bridge_art55_compliance_special_eq_and` 证明确认特种作业时劳动法合规归约为双要件合取；`bridge_bar_eq_negated_compliance_all_inputs_iff`（组合输出写法 `bridge_assess_eq_composite_all_inputs_iff`）给出安法限制命中等于劳动法合规之否定的全域充要条件（27 种三值组合中 17 种成立）。
- 确认特种作业身份时：`bridge_bar_is_not_compliance_when_special` 证明两指标严格互为否定；`bridge_bar_compliance_two_way_iff`、`bridge_no_bar_iff_both_requirements`、`bridge_bar_established_iff_both_negated` 分别给出「不命中限制与合规等价」「命中限制与不合规等价」及双要件充要对应。
- 人群与口径边界：`bridge_non_special_metric_difference` 证明主体确认不属于特种作业时，劳动法合规指标给成立而本模块限制命中指标保守给待核（模型口径差异，非规范冲突）；`bridge_polarity_misread_witness` 给出把安法限制命中的 `.established` 误读为「合规通过」时的可达反例。

## 附二：跨法跨模型对照——第 28 条上岗培训禁令 `generalBar` 与特种设备检验禁令 `stop` 的接口槽位边界

本模块新增 `CrossModelSafetyBarBridge` 段 10 条纯定理（另加一行对既有 `UseSafety` 模块的导入），对照本模块 `generalBar`（《安全生产法》第 28 条第 1 款「未经安全生产教育和培训合格的从业人员，不得上岗作业」，模型版别键 `2021-09-01`）与既有 `SpecialEquipment.UseSafety` 模块中的 `stop`（《特种设备安全法》第 40 条第 3 款「未经定期检验或者检验不合格的特种设备，不得继续使用」，模型版别键 `2013-06-29`、2014-01-01 施行文本）。两模型输出极性相同（`.established` 均表示禁令命中、`.negated` 均表示不命中），但**第 1 个输入参数的语义角色不同**。本段不改任何既有定义、模型或投影，不加辅助函数、覆盖分片或生成文件。

- **第 1 参的术语相对性与接口差异（核心边界）**：`generalBar` 的第 1 参 `worker` 是「从业人员主体适用门控」，主体不确认时一律给 `.undetermined`；`stop` 的第 1 参 `inspected` 是「是否已检验」的事实槽，模型 `scopeNote` 明确「首项为是否已检，次项为该次是否合格。已检事实未核时不采信孤立结果」，因此明确未检且结果待核本身即构成禁止继续使用条件（给 `.established`），而未检却给确定结果视为证据冲突给 `.undetermined`。桥接把首参对齐传入只是为了暴露两接口的这一差异，**不主张从业人员身份与设备检验事实在法律上可互换**，条文版别、培训合格与定期检验标准亦须各自按原法源外部核定。
- **函数体与三态双充要**：`bridge_general_bar_reduce` 给出 `generalBar` 显式展开；`bridge_stop_established_and_negated_iff` 给出 `stop` 成立（未检无结果或已检不合格）与否定（已检且合格）的双充要；`bridge_general_bar_undetermined_iff` 与 `bridge_stop_undetermined_iff` 分别给出两模型输出 `.undetermined` 的全称充要条件，清楚展示两模型产生待核的输入集合不同。
- **同值输入代入的全域关系（9 组中 8 组一致、唯一分歧格）**：把同一对三值输入 `(x, p)` 同时传给两模型时，`bridge_aligned_first_arg_eq_iff` 证明两者相等当且仅当 `x ≠ .negated` 或 `p ≠ .undetermined`；`bridge_aligned_established_first_arg_eq`（首参均 `.established` 时恒等）与 `bridge_aligned_pending_first_arg_eq`（首参均 `.undetermined` 时恒同给待核）覆盖非分歧支；`bridge_negated_first_arg_ne_iff` 证明首参均 `.negated` 时恰在 `p = .undetermined` 时不等，`bridge_sole_divergence_witness` 给出该唯一格的闭式见证（`generalBar` 得待核、`stop` 得禁令命中且两者严格不等）。
- **级联误用警示**：`bridge_reverse_misfeed_output_as_gate` 证明若把 `stop` 对「未检且结果待核」输出的 `.established`（此处含义是「禁用命中」）不加转换地当作 `generalBar` 的主体门控参数传入，会意外满足 `generalBar` 的 `u = .established` 门控（被误当作「从业人员身份确认成立」），使结果变成 `p.not`。下游组合调用两模型时必须显式写明各参数来自哪个事实字段，不能把输出的布尔/三态命中标志直接串到另一模型的主体门控或检验事实槽上。
