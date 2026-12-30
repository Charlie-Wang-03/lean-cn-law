# 劳动安全卫生：制度、设施、防护与劳动过程权利（劳动法第 52–57 条）

模块 `CnLaw.Semantics.Social.Labor.SafetyAndHygiene`，命名空间 `CnLaw.Semantics.SafetyAndHygiene`

## 一、法源与版本

- 《中华人民共和国劳动法》第六章「劳动安全卫生」第 52、53、54、55、56、57 条；1994 年 7 月 5 日通过，2009 年 8 月 27 日第一次修正，2018 年 12 月 29 日第二次修正，仓库版别键与生效日期键均为 `2018-12-29`。
- 固定语料来源页：https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201912/t20191219_1309776.html
- 仓库固定语料：`corpus/labor_law.md`（本模块各法源引文均与固定语料对应款逐字核对）。

## 二、建模范围与计量口径

本专题覆盖第六章「劳动安全卫生」完整六条（第 52 至 57 条），遵循以下口径：

1. 事实条件与义务履行状态统一采用强克莱尼三态 `FactStatus`（`established` 成立、`negated` 否定、`undetermined` 待核）：明确否定主导合取，明确成立主导析取；无明确否定时待核项保持 `undetermined`，不被自动当作否定。
2. 第 52 条未履行计数 `countNegated` 只统计状态为 `negated` 的职责项数（非负整数 `Nat`），`undetermined` 待核项不计入否定数。
3. 「义务合规」表示相应法定义务在已给事实下未被违反（义务不适用或已履行），不代替法院或行政机关认定责任、举证分配或程序合法性；第 52 条的「防止事故、减少职业危害」作为预防与减害义务建模，不把事故发生本身直接等同于义务未履行。

## 三、逐条规则与边界说明

| 条文 | 模型函数 | 规则条件与后果 | 已核边界与未纳入事项 |
| --- | --- | --- | --- |
| 第 52 条 | `art52Assess`、`art52OverallCompliance`、`countNegated` | 五项并列职责分别为制度建立健全（`institutionDutyMet`）、规程标准执行（`standardDutyMet`）、安全教育（`educationDutyMet`）、事故预防（`accidentPreventionDutyMet`）、职业危害减少（`hazardReductionDutyMet`）；第 1 分量为五项合取的整体合规状态，第 2 分量为明确未履行项计数 | 整体合规充要与否定充要分别见 `art52_compliant_established_iff`、`art52_compliant_negated_iff`；待核不计为否定见 `art52_pending_not_counted_as_negated`（全待核时整体为 `undetermined` 而计数为 0），明确否定主导待核见 `art52_one_negation_dominates_pending`。具体制度标准与履职认定外部核定 |
| 第 53 条第 1、2 款 | `art53Assess`、`art53ThreeSimultMet`、`art53ThreeSimultCompliance` | 第 1 分量为款 1 劳动安全卫生设施符合国家规定标准状态；第 2 分量为款 2 三同时义务合规（新建、改建、扩建工程 `newOrAlterOrExpand` 适用时须同时设计、同时施工、同时投入生产和使用三项齐备，非适用范围不负本款特定义务）；第 3 分量为三同时事实落实状态 `art53ThreeSimultMet` | 三项缺一不可见 `art53_three_simult_met_established_iff` 与 `art53_three_simult_met_negated_iff`；义务合规充要与否定充要见 `art53_three_simult_compliance_established_iff`、`art53_three_simult_compliance_negated_iff`。「不适用豁免」与「三同时事实落实」不混同由 `art53_exempt_not_equal_to_three_simult_fact` 见证；上游将第 2 款主体标为「建设单位」，业务层不将主体标签额外改写为原文未写的主体限定 |
| 第 54 条 | `art54Assess`、`art54GeneralProtectionCompliance`、`art54HealthCheckCompliance` | 第 1 分量为面向全体劳动者的一般防护义务合规（符合国家规定的劳动安全卫生条件 `conditionsProvided` 与必要劳动防护用品 `protectiveGearProvided` 均提供）；第 2 分量为定期健康检查义务合规（仅对从事有职业危害作业 `occupationalHazardExposure` 的劳动者适用，适用时须已定期健康检查 `periodicHealthCheckDone`） | 一般防护充要与否定充要见 `art54_general_compliance_established_iff`、`art54_general_compliance_negated_iff`；体检义务充要与否定充要见 `art54_healthcheck_compliance_established_iff`、`art54_healthcheck_compliance_negated_iff`（暴露待核且未体检时合规状态保持 `undetermined` 而非武断判否定，见 `art54_healthcheck_pending_fail_closed`）。人群区分见证：`art54_hazard_not_required_for_general_protection` 与 `art54_gear_does_not_replace_healthcheck`。原文「定期」对应上游 `proceduralTiming` 词项 |
| 第 55 条 | `art55Assess`、`art55BothRequirementsMet`、`art55QualificationDutyCompliance` | 第 1 分量为专门培训 `specialTrainingCompleted` 与特种作业资格 `qualificationObtained` 双要件合取满足状态；第 2 分量为第 55 条义务合规状态（从事特种作业 `specialOperationWork` 者必须双要件齐备，非特种作业者不属本条特定义务人群） | 双要件成立与否定充要见 `art55_both_met_established_iff`、`art55_both_met_negated_iff`；合规充要与否定充要见 `art55_compliance_established_iff`、`art55_compliance_negated_iff`。只培训无资格或只具资格未经培训均不满足双要件：`art55_training_without_qualification_fails`、`art55_qualification_without_training_fails`。特种作业目录与资格许可程序外部核定 |
| 第 56 条第 1、2 款 | `art56Assess`、`art56RuleCompliance`、`art56RefuseExecutionRight`、`art56CriticizeRight` | `Art56Result` 三分量：款 1 遵守安全操作规程义务合规（劳动过程 `inLaborProcess` 中须遵守 `followsSafetyRules`）；款 2 拒绝执行权（`byEmployerManager` 管理人员作出的 `illegalCommand` 违章指挥或 `forcedRiskyWork` 强令冒险作业，两事由按析取处理任一即可）；款 2 批评、检举和控告权（存在危害生命安全和身体健康行为 `lifeHealthEndangeringAct`） | 拒绝权成立与否定充要见 `art56_refuse_established_iff`、`art56_refuse_negated_iff`；仅强令冒险作业即可拒绝见 `art56_forced_risky_alone_gives_refuse`。批评检举控告权范围宽于拒绝权（不以管理人员违章指挥或强令冒险为前提）：`art56_criticize_scope_wider_than_refuse`；款 2 两项权利不附加款 1「在劳动过程中」前提：`art56_rights_not_gated_by_labor_process`。顿号并列事由的析取解释立场已在 `assumptions` 声明 |
| 第 57 条 | `art57Assess`、`art57CaseDutyTriggered`、`art57StatutoryActsDone`、`art57HandlingCompliance` | `Art57Result` 四分量：句 1 国家制度建立状态 `systemEstablished`；句 2 个案职责触发（伤亡事故 `accidentOccurred` 或职业病状况 `diseaseOccurred` 任一出现即触发 `caseDutyTriggered`）；法定作为齐备 `statutoryActsDone`（统计 `statisticsDone`、报告 `reportedDone` 与依法处理 `handledLawfully` 三项缺一不可，显式纳入原文「应当依法」方式要求）；个案职责履行合规 `handlingCompliance` | 触发与法定作为充要见 `art57_case_trigger_established_iff`、`art57_acts_done_established_iff`、`art57_acts_done_negated_iff`；仅出现职业病状况亦触发见 `art57_disease_alone_triggers_duty`；未依法处理不合规见 `art57_unlawful_handling_not_compliant`；国家制度建设层与个案处理层主体不同、互不豁免：`art57_system_layer_independent_of_case_layer`。上游 `what` 未单列「依法」词组，业务模型已显式建模该限定，映射层按上游字段精确对齐 |

## 四、专题登记与定理绑定

`data/semantic_coverage/labor-safety-hygiene-chapter.json` 登记下表的 12 个定理。前六项核对各条的成立条件，后三行分别列出否定和待核的充要条件。

| 条文 | 登记定理 | 证明内容 |
| --- | --- | --- |
| 52 | `art52_all_met_iff` | 五项职责整体合规成立充要条件与明确未履行计数为零充要条件的合取 |
| 53 | `art53_all_obligations_iff` | 款 1 设施标准符合状态、款 2 三同时义务合规与三同时事实落实状态各自成立的充要条件 |
| 54 | `art54_duties_established_iff` | 一般防护义务合规与职业危害岗位定期体检义务合规各自成立的充要条件 |
| 55 | `art55_both_iff` | 培训与资格双要件满足状态及第 55 条义务合规状态各自成立的充要条件 |
| 56 | `art56_two_rights_established_iff` | 遵守规程义务合规、拒绝执行权发生与批评检举控告权发生各自成立的充要条件 |
| 57 | `art57_layers_established_iff` | 国家制度建立、个案职责触发、法定作为齐备与个案处理合规四层各自成立的充要条件 |
| 56 | `art56_rule_compliance_negated_iff`、`art56_rule_compliance_undetermined_iff` | 确认处于劳动过程中且确认未遵守规程，才判不合规。是否处于劳动过程中待核且尚未确认遵守规程，或已确认处于劳动过程中但是否遵守待核，合规均待核。 |
| 56 | `art56_criticize_negated_iff`、`art56_criticize_undetermined_iff` | 确认不存在危害生命安全和身体健康的行为，本款批评、检举和控告的事由才被排除。危害行为待核，权利也待核。 |
| 57 | `art57_handling_compliance_negated_iff`、`art57_handling_compliance_undetermined_iff` | 个案职责已触发且至少一项法定作为明确欠缺，才判不合规。职责是否触发待核且尚未确认履行齐备，或职责已触发、各项均未被否定但仍有待核项，合规均待核。 |

补充否定充要定理 `art52_compliant_negated_iff`、`art53_three_simult_compliance_negated_iff`、`art54_general_compliance_negated_iff`、`art55_compliance_negated_iff`、`art56_refuse_negated_iff`、`art57_acts_done_negated_iff` 与条号钉定定理 `art52Model_article_pinned` 至 `art57Model_article_pinned` 共同锁定否定分支与条文位置；全部证明使用纯内核逻辑与 `decide` 计算，无额外公理。

### 违反规程会影响劳动者的两项权利吗？未报告就一定不合规吗？

第 56 条分别核对劳动者是否遵守规程、能否拒绝执行指令，以及能否提出批评、检举和控告。即使已确认劳动者违反规程，仍须分别核对指令和危害行为。这里的权利否定只排除本款列明的事由。

第 57 条把国家建立制度与具体主体处理个案分开。对县级以上各级人民政府劳动行政部门、有关部门和用人单位，按所核个案分别输入统计、报告和依法处理的履行事实。即使已确认未报告，也须核实劳动过程中发生的伤亡事故或劳动者的职业病状况。两类情形都排除，个案义务未触发，模型判合规。两类均未确认且仍有一类待核，合规待核。确认任一类，未报告即使其他事项待核也足以判不合规。

| 核对事项 | 证明范围 | 定理 |
| --- | --- | --- |
| 第 56 条第 1 款与第 2 款后半句 | 确认不在劳动过程中或确认遵守规程，合规成立。危害行为成立，批评、检举和控告权成立。 | `art56_rule_compliance_established_iff`、`art56_criticize_established_iff` |
| 第 56 条两项权利 | 任意改变劳动过程、遵守规程两项事实，权利结果均不变。已确认违反规程时，固定指令出自用人单位管理人员并排除强令冒险作业，分别改变违章指挥和危害行为，两项权利在模型中可取任意一对状态。 | `art56_rights_independent_of_rule_facts`、`art56_breach_rights_combinations` |
| 第 57 条职责触发 | 伤亡事故或职业病状况任一成立即触发，两者均否定才排除，其他情形待核。 | `art57_case_trigger_established_iff`、`art57_case_trigger_negated_iff`、`art57_case_trigger_undetermined_iff` |
| 第 57 条法定作为 | 统计、报告、依法处理全部成立才算齐备。任一项否定即不齐备。没有否定项而仍有待核项时，是否齐备待核。 | `art57_acts_done_established_iff`、`art57_acts_done_negated_iff`、`art57_acts_done_undetermined_iff` |
| 第 57 条个案合规 | 两类情形均排除或法定作为全部齐备，合规成立。改变国家制度状态不影响个案。未报告时，合规随触发事实变化。 | `art57_handling_compliance_established_iff`、`art57_system_change_preserves_case`、`art57_missing_report_outcomes` |

### 九条抽取记录分别来自哪里？

第 52 至 57 条的九条记录按 `cn_06_010`、`2018-12-29`、条号、款号和原句逐条核对。每条还分别核对关系类型、主体、前提、程序时间和词项。解码器只接受全国库该记录的规范语句，返回所列词项。其他文本均返回 `none`。这项检查要求文本完全相同，不判断改写前后意思是否相近。

| 出处 | 记录与业务判断的关系 | 定理 |
| --- | --- | --- |
| 第 52 条 | 用人单位的义务记录以 3 个词项标识整句，分别是制度建设、执行规程标准和安全教育。实际判断还核对事故预防与职业危害减少，共 5 项职责。 | `art52_duty_record_exact` |
| 第 52 条履行情况 | 原例中规程标准未执行，安全教育待核，其余职责已履行，故整体不合规且明确未履行一项。保持这两项事实，任意改变其余职责，计数等于一加其余职责中明确未履行的项数。 | `art52_one_negation_dominates_pending`、`art52_standards_negated_education_pending` |
| 第 53 条第 1 款 | 设施须符合国家规定的标准。记录主体沿用全国库的“用人单位”。 | `art53_standard_record_exact` |
| 第 53 条第 2 款 | 新建、改建、扩建工程的“三同时”要求。记录主体沿用“建设单位”，不据此缩小条文适用范围。 | `art53_three_simult_record_exact` |
| 第 54 条 | 一般防护和职业危害岗位体检共用一条记录，“定期”对应体检。 | `art54_protection_check_record_exact` |
| 第 55 条 | 从事特种作业的劳动者须经过专门培训并取得资格。 | `art55_training_qual_record_exact` |
| 第 56 条第 1 款 | 遵守安全操作规程以处于劳动过程中为前提。 | `art56_observe_record_exact` |
| 第 56 条第 2 款 | 拒绝执行和批评、检举、控告共用一条权利记录。业务模型分别判断两项权利。 | `art56_rights_record_exact` |
| 第 57 条第 1 句 | 国家建立制度，记录类型为程序。 | `art57_system_record_exact` |
| 第 57 条第 2 句 | 县级以上各级人民政府劳动行政部门、有关部门和用人单位承担个案职责，记录类型为义务。原句保留“依法”。 | `art57_case_record_exact` |
| 第 52 至 57 条 | 第 53、56 条各以第 1 款为支持法源、第 2 款为主法源。第 57 条两句共用同一款号，按原序拼接为模型引文。各条法律模型均调用对应条文的组合判断。 | `chapter_model_sources_exact`、`chapter_model_functions_exact` |

## 五、核验状态与诚实边界

- 本模块 9 条上游抽取记录均配置了类型化词项映射与对照投影（使用 `mapSingleExplicit` 与 `decodeExact` 失败关闭精确核对），并由官方生成器写入劳动法单法核验叶模块 `CnLaw.Generated.Social.S010.NormVerify`；顶层聚合文件未在本专题改动。
- 上游抽取在第 57 条提示「应当依法」词组未进入结构化字段（非上游 ceiling 阻断项）：本模块在业务层以 `handledLawfully` 显式纳入依法处理限定并在文档披露，在对照投影层保持与上游 `what`、`cond`、`when` 字段的精确一致核验。
- 第 56 条第 2 款上游记录将拒绝执行与批评检举控告两组权利合并为一个 `what` 字段并以顿号、分号串联 `cond`；对照投影忠实对齐上游字段，业务模型则按原文分号结构拆分为两项独立权利并分别给出触发条件。
- 覆盖分片登记表示所登记定理在 Lean 内核中证明了对应条文的上述规则，不等于已由法学专家对全部学理争议作最终定性。

## 六、跨法衔接：与《安全生产法》第 54 条拒绝权模型的对照定理

本专题在 `CnLaw.Semantics.Social.Labor.SafetyAndHygiene` 模块内新增一组纯定理（`CrossLawBridge` 段），与既有模块《安全生产法》（`cn_06_016`，版别键 `2021-09-01`）第 54 条第 1 款拒绝权模型 `WorkplaceRights` 中的拒绝权判断做跨法对照；不修改两侧任何既有定义或定理。

1. **对照输入映射（非同一概念断言）**：辅助构造 `bridgeRefuseFacts` 把同一个三值输入 `w` 同时传给劳动法侧 `byEmployerManager`（管理人员主体前提）与安全生产法侧拒绝权函数的第一个参数 `worker`（从业人员身份），把 `illegal`、`forced` 分别传给两侧「违章指挥」「强令冒险作业」事由；与劳动法拒绝权分量无关的另外三个字段固定为成立。这是为比较两套模型行为而设定的对齐假设，**不宣称两部法律在法学上完全同义**：劳动法第 56 条明文限定「用人单位管理人员」，安全生产法第 54 条原文为「从业人员有权拒绝违章指挥和强令冒险作业」。
2. **对照结论**：
   - `art56_assess_refuse_projection` 确认组合输出的拒绝权分量与拒绝权函数对任意输入一致；`bridge_may_refuse_reduce` 证明安全生产法侧模型在三值下精确等价于「主体确认成立时取事由析取、否则返回待核」。
   - `bridge_refuse_eq_all_inputs_iff` 给出两侧在主体输入对齐下**全域相等充要条件**（`w` 确认成立，或 `w` 待核且两类事由至少一项非否定；全部 27 种三值组合中 17 种相等），并同步以 `bridge_art56_assess_refuse_eq_may_refuse_iff` 写在组合输出分量上。
   - 主体前提确认成立时，两模型在全部事由组合下输出相等（`bridge_refuse_equal_when_manager_established`），且成立与否定各有双充要（`bridge_aligned_established_iff`、`bridge_aligned_negated_iff`）。
   - 主体前提为否定时（`bridge_diverge_when_subject_negated`），劳动法侧因强克莱尼合取给否定而安全生产法侧模型保守给待核（全部 9 种事由组合均如此）；主体待核但两事由均否定时的分歧另有具体见证 `bridge_pending_subject_negated_grounds_diverge`。下游组合使用两套模型时须按上述条件核对映射前提，不可不加条件地把一套模型的输出替代另一套。

## 七、跨法衔接：与《安全生产法》第 45 条现场防护用品模型的对照定理

本专题在 `CnLaw.Semantics.Social.Labor.SafetyAndHygiene` 模块末尾新增 `CrossLawGearBridge` 段纯定理（另增一行对该模块所在命名空间的导入），对照《劳动法》（`cn_06_010`，版别键 `2018-12-29`）第 54 条既有模型与《安全生产法》（`cn_06_016`，版别键 `2021-09-01`）第 45 条第 1 款现场防护用品模型 `personalProtection`（位于既有模块 `SiteProtection`）。本段不修改两侧任何既有定义、法律模型或类型化投影，不新增投影、覆盖分片或生成文件。

1. **对照输入映射（非同一概念断言）**：安法侧定理直接写既有模型调用 `personalProtection.expected u p s e`，其中 `u` 是该模型自带的适用前提 `scope`、`p` 是提供达标用品 `supplied`、`s` 是监督佩戴 `supervised`、`e` 是教育佩戴 `educated`。劳动法侧定理在既有 `art54GeneralProtectionCompliance` 的输入位置代入 `bridgeArt54GearFacts c p`，把 `c` 放入安全卫生条件槽 `conditionsProvided`、`p` 放入用品槽 `protectiveGearProvided`（该函数不读取另外两个体检字段，构造中固定为待核）。
   - 这是为比较两套模型三值行为而设定的槽位对齐假设：**不宣称两法标准外延相同**。安法第 45 条写「符合国家标准或者行业标准的劳动防护用品」，劳动法第 54 条写「必要的劳动防护用品」与「符合国家规定的劳动安全卫生条件」；共同输入 `p` 只是对齐后的模型槽位，具体用品是否达标、是否必要仍分别由外部按各自法源认定。
   - 门控结构差异同样显式保留：安法模型在 `u` 非 `.established` 时自带 `.undetermined` 门控；劳动法第 54 条一般防护函数本身不含适用主体门控参数（适用主体与条件由外部核定后传入）。桥接定理如实刻画这一差异而不强行抹平。
2. **对照结论**：
   - 函数体归约与单侧充要：`bridge_ws_art45_reduce` 与 `bridge_art54_general_reduce` 把两侧对照入口化简为显式条件/合取表达式；`bridge_ws_art45_established_iff` 与 `bridge_ws_art45_negated_iff` 给出安法第 45 条模型成立、否定的全称充要（否定端恰为适用前提确认且用品、监督、教育三项至少一项明确否定）；`bridge_art54_general_established_and_negated_iff` 给出劳动法一般防护成立与否定的双充要。
   - 组合关系与蕴含边界：`bridge_both_general_established_iff` 证明两侧同时输出成立当且仅当五个被读取对齐槽位全部成立；`bridge_ws_established_imp_art54_general_when_conditions` 证明在劳动法侧条件槽 `c` 确认成立前提下，安法全程合规单向蕴含劳动法一般防护合规（非全域等价）。
   - 可分离维度与口径分歧：`bridge_art45_supervision_gap_under_art54_compliance` 表明当 `u、p` 及劳动法条件槽均成立时，劳动法一般防护恒成立，而安法第 45 条输出否定恰取决于监督或教育至少一项明确否定（全部 9 种 `(s, e)` 组合）；`bridge_scope_unconfirmed_diverges_when_art54_compliant` 表明适用前提未确认时安法侧返回待核而劳动法一般防护仍可判成立，二者输出不等。
   - 体检维度独立性：劳动法第 54 条「定期进行健康检查」仅针对从事有职业危害作业的劳动者，安法第 45 条 `personalProtection` 不建模体检。`bridge_art54_healthcheck_established_and_negated_iff` 在隔离体检两槽的对照输入上给出体检分量成立与否定的双充要，并与安法第 45 条四项全成立并置，说明用品与监督教育合规不能替代体检义务（安法侧同样另有其他条文规范职业健康，本桥不据此作跨条整体合规结论）。下游若同时调用两套模型，应按上述槽位映射与门控差异核对前提，不可把任一单侧输出无条件当作另一条的结论。
