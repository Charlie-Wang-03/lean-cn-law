## 《国家情报法》机构职权门控、保障救济与法律责任分流核验（第 5、15–19、23–25、28–32 条）

`CnLaw/Semantics/Administrative/NationalIntelligence/NationalIntelligence.lean` 基于全国人大官方发布文本《中华人民共和国国家情报法》（`cn_04_065`，2017 年 6 月 27 日通过，2017 年 6 月 28 日起施行；2018 年 4 月 27 日修正并施行；中国人大网 `http://www.npc.gov.cn/npc/c2/c30834/201905/t20190521_281475.html`，经与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对完全一致，无异文；零 `sorry`、零自定义公理），对其施行与修正时间轴、三类国家情报工作机构范围与有关国家机关配合义务、差异化职权程序门控、优先使用或征用涉及的义务、内部保密与保障救济边界、安置保障以及第四章法律责任分流与主体权限不对称进行纯 Lean 4 形式化建模与性质证明，并与同目录 `GovernanceAndDuties.lean` 共同完成全法 32 条规范核验（NormVerify）覆盖。

模块 `CnLaw.Semantics.Administrative.NationalIntelligence.NationalIntelligence`，命名空间 `CnLaw.Semantics.NationalIntelligence`。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 根据第 32 条与 2018 年修正决定，两个判断返回真的充要条件是  `Ymd.ofDay?` 确认输入为合法公历日期，且日期不早于原法施行日（2017-06-28）或修正版生效日（2018-04-27）。第 32 条的 `art32_in_force_iff` 仅用于时间轴核验，不计入深度语义覆盖。 | `originalEffectiveDate`, `amendment2018Date`, `inForceOn`, `in2018EditionOn` | `art32_in_force_iff`, `edition2018_iff`, `edition2018_implies_in_force` |
| 第 5 条第 1、2 款：三类“国家情报工作机构”明列外延（国家安全机关、公安机关情报机构、军队情报机构）及各有关国家机关根据职能和任务分工密切配合义务 | `IntelligenceAgency`, `intelligenceAgencyScope`, `intelligenceAgencyMapping`, `art5p2OrganCooperation` | `art5_agency_mem_scope`, `art5p2_cooperation_iff` |
| 第 15 条：技术侦察措施与身份保护措施须经严格批准手续（缺证未定、未经批准否决） | `art15SpecialMeasureAuthorized` | `art15_authorized_iff`, `art15_no_strict_approval_negated` |
| 第 16 条：进入限制区域/场所、了解询问、查阅调取三类行动（共享动作词汇适配）及“批准 + 出示证件”双程序硬门控 | `Art16Action`, `art16ActionAdapter`, `art16ActionAuthorized` | `art16_authorized_iff`, `art16_without_credentials_negated` |
| 第 17 条第 1、2 款：紧急通行便利（紧急任务 + 出示证件）；优先使用/依法征用四类客体（交通工具、通信工具、场地、建筑物）。任务完成后须及时归还或恢复原状并依规定支付费用。造成损失即成立补偿义务，即使任务未完成或完成情况未定也一样。损失或其因果关系尚未核定时，补偿义务未定。模型不判断给付时点 | `art17p1PassagePriorityEligible`, `RequisitionObject`, `art17p2RequisitionEligible`, `Art17PostUseObligations`, `art17p2PostUseObligations` | `art17p1_passage_iff`, `art17p2_fee_independent_of_loss`, `art17p2_loss_triggers_compensation`, `art17p2_obligation_statuses` |
| 第 18 条：向海关、出入境边防检查等机关提请免检便利（提请协作权，不自动扩张“等机关”开放兜底） | `InspectionExemptionAgency`, `art18ExemptionRequestEligible` | `art18_request_iff` |
| 第 19 条、第 29 条与第 7 条第 1 款对照：内部禁止泄露三类客体（国家秘密、商业秘密、个人信息）与第 29 条行政拘留罚则仅覆盖“与国家情报工作有关的国家秘密”之客体不对称 | `ProtectedSecretKind`, `art19InternalDisclosureProhibited`, `art29AdminDetentionCoversSecret` | `art19_vs_art29_secret_scope_asymmetry` |
| 第 23 条与第 7 条第 2 款对照：工作人员及合作关系人员本人与近亲属人身安全保护营救；一般未建立合作关系的协助公民不在第 23 条明列主体范围内 | `ProtectionEligibleRole`, `ThreatenedPerson`, `art23ProtectionDutyTriggered` | `art23_protection_iff`, `art23_general_citizen_outside_literal_scope` |
| 第 24 条第 1、2 款（2018-04-27 修正版）：作出贡献并需要安置人员的国家妥善安置触发前提，及协助安置工作的八类明列政府部门（含 2018 年新增退役军人事务、医疗保障） | `art24p1ResettlementEligible`, `ResettlementDepartment`, `resettlementDeptScope2018`, `resettlementDeptMapping2018` | `art24p1_resettlement_iff`, `art24p2_2018_departments_count` |
| 第 25 条第 1、2 款：伤残牺牲死亡抚恤优待与支持协助导致财产损失补偿双轨救济 | `art25p1PensionEligible`, `art25p2PropertyCompEligible` | `art25_relief_iff` |
| 第 28–31 条：1–15 日拘留闭区间校验；军队情报机构无第 28、29 条行政拘留/警告处罚权之主体权限不对称；第四章均不直接设行政罚款；第 30 条转致《治安管理处罚法》与第 31 条内部处分分流 | `PenaltyAuthority`, `penaltyAuthorityRefs`, `art28_29HasAdminPenaltyPower`, `art28_29DetentionDaysValid`, `art28_29DetentionAuthorized`, `OffenseTrack`, `AdminSanctionKind`, `LiabilityDisposition`, `chapter4Liability` | `art28_29_detention_days_iff`, `art28_29_detention_authorized_iff`, `art28_29_military_intel_no_detention_power`, `chapter4_sanction_structure_split`, `art30_vs_art31_non_criminal_path` |

| 条款 | 三态判断 | 定理 |
| --- | --- | --- |
| 第15条 | 机构未明时特别措施最多待核，工作需要、依规或严格批准任一不成立即否定 | `art15_authorized_status` |
| 第16条 | 行动未明不能确认权限，任务、依规、批准和证件均为必要条件 | `art16_authorized_status` |
| 第17条 | 工作人员执行紧急任务并出示证件才满足通行便利条件 | `art17p1_passage_status` |
| 第17条 | 优先使用或征用须查明对象、人员身份、工作需要和依规情形 | `art17p2_requisition_status` |
| 第18条 | 提请免检须核实提请和受请机关、工作需要及依规情形 | `art18_request_status` |
| 第23条 | 保护义务区分一般协助者与法定人员，并核对受威胁对象、因果关系和人身威胁 | `art23_protection_status` |
| 第25条 | 抚恤优待须有情报工作或协助行为及其导致的伤残或死亡 | `art25p1_pension_status` |
| 第25条 | 财产补偿同时要求支持协助和由此造成的财产损失 | `art25p2_property_status` |
| 第28、29条 | 拘留须有权机关、违法事实和一至十五日的期限，机关或日数缺失保留待核分量 | `art28_29_detention_status` |

**建模边界与待法学复核线索**：
- **法源核对**：经核对全国人大网 2018 修正本与仓库固定镜像 `lexifina/china-law@8cfb75cf`，本专题所涉全部条文逐字一致、无异文。
- **三值认识状态与术语相对性**：批准、出示证件、紧急任务、损失、因果关联及构成犯罪等外部事实采用 `FactStatus` 三值逻辑，缺证保持 `.undetermined`；第 23 条“近亲属”仅限定在本法作用域内，不跨法合并。
- **规范核验（NormVerify）与上游规范层保真边界**：本模块与 `GovernanceAndDuties.lean` 合计为《国家情报法》全部 32 条建立原文词项映射并对 49 条霍菲尔德规范中的 48 条完成类型化 `@[norm_projection]` 核验（29 条完全核验，3 条如实保留为部分核验，零缺失字符）：第 1 条上游规范记录遗漏“根据宪法”、第 5 条第 1 款上游规范记录遗漏括号内“以下统称国家情报工作机构”简称定义、第 17 条第 2 款后段上游规范记录将“造成损失的，应当补偿”并入“任务完成后”条件且未列“造成损失”前提，均通过未投影词项映射忠实标出而不迁就上游缺漏。
- **待法学复核口径差异**：
  1. 第 7 条第 1 款要求公民和组织保守“国家情报工作秘密”，而第 29 条行政警告/15 日以下拘留仅覆盖“与国家情报工作有关的国家秘密”；非定密级情报工作秘密泄露的责任衔接留待复核；
  2. 第 23 条人身安全保护营救明列主体为工作人员和“与国家情报工作机构建立合作关系的人员”及其近亲属，未直接涵盖仅履行第 7、14 条一般协助义务的普通公民，其与第 7 条第 2 款原则性保护条款的衔接留待复核；
  3. 第 5 条三类国家情报工作机构包含军队情报机构，但第 28、29 条行政处罚权仅授予国家安全机关、公安机关（属有意制度分工或待衔接空白留待复核）。
