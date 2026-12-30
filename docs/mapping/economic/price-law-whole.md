## 《中华人民共和国价格法》全法形式化补齐与逐条原文—规则机器核验

模块 `CnLaw.Semantics.Economic.Price.GeneralAndOperators`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision`，命名空间 `CnLaw.Semantics.Economic.Price.GeneralAndOperators`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision`（协同补全模块 `CnLaw.Semantics.Economic.Price.PriceExecution` 命名空间 `CnLaw.Semantics.PriceExecution`、模块 `CnLaw.Semantics.Economic.Price.PricingAuthority` 命名空间 `CnLaw.Semantics.PricingAuthority` 与模块 `CnLaw.Semantics.Economic.Price.Conduct` 命名空间 `CnLaw.Semantics.PriceConduct`）

[总则与经营者价格行为模型](../../../CnLaw/Semantics/Economic/Price/GeneralAndOperators.lean) · [定价调控、监督检查与法律责任模型](../../../CnLaw/Semantics/Economic/Price/RegulationAndSupervision.lean) · [官方语料清单](../../../corpus/national/cn_05_030/source.json)

本专题依据全国人大常委会公布的《中华人民共和国价格法》（1997 年 12 月 29 日第八届全国人大常委会第二十九次会议通过，1998 年 5 月 1 日施行，`cn_05_030`，全法 48 条），在保持既有三个模块（`Conduct`、`PriceExecution`、`PricingAuthority`）全部公开定理向后兼容的基础上，统一将法源版本标识对齐至权威通过版 `1997-12-29`，补全其余 32 条成文法语义模型，并对全法 48 条逐款建立类型化规范投影，接入逐条原文—规则机器核验（NormVerify）。全部新增与更新定理均采用三值事实逻辑（`FactStatus`）表达未核明事实，以精确整数分刻画罚款基数与幅度，不引入跳步占位（0 sorry），公理依赖仅限标准逻辑公理集合 `{propext, Classical.choice, Quot.sound}`。

### 一、总则与经营者价格行为（`GeneralAndOperators`）

| 条文 | 规则要点与核验边界 | 核心定理 |
|---|---|---|
| 第 1 条 | 确立规范价格行为、合理配置资源、稳定价格总水平、保护消费者与经营者合法权益的立法宗旨 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art1_purpose_iff` |
| 第 2 条 | 界定境内发生价格行为的地域适用范围，并区分商品价格（有形产品与无形资产）和服务价格（各类有偿服务收费） | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art2_price_scope_iff` |
| 第 3 条 | 确立宏观调控下主要由市场形成价格的机制，界定市场调节价、经营者、政府指导价与政府定价（执行算术模型仍由 `PriceExecution` 承载） | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art3_is_operator_iff` |
| 第 4 条 | 明确国家促进公平公开合法市场竞争、维护正常价格秩序并对价格活动实行管理、监督与必要调控的原则 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art4_price_order_iff` |
| 第 5 条 | 划分国务院价格主管部门、国务院其他有关部门与县级以上地方各级人民政府价格主管部门及其他有关部门的价格工作职权分工 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art5_price_work_competence_iff` |
| 第 6 条 | 确立市场调节价为默认价格形成方式，仅在符合第 18 条政府指导价或政府定价条件时适用例外 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art6_default_market_pricing_iff` |
| 第 7–10 条 | 依次刻画经营者定价三项原则（公平、合法、诚实信用）、基本依据（生产经营成本与市场供求状况）、降本提质与合法利润义务以及内部价格管理与如实核算成本义务 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art7_to_10_operator_duties_spec`、`CnLaw.Semantics.Economic.Price.GeneralAndOperators.art7_pricing_principles_iff`、`CnLaw.Semantics.Economic.Price.GeneralAndOperators.art8_pricing_basis_iff`、`CnLaw.Semantics.Economic.Price.GeneralAndOperators.art9_cost_and_profit_duty_iff`、`CnLaw.Semantics.Economic.Price.GeneralAndOperators.art10_internal_price_system_iff` |
| 第 11 条 | 刻画经营者四项法定定价权利，并严格区分属于政府指导价、政府定价产品范围内的新产品试销价格权与“特定产品除外”法定边界 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art11_new_product_trial_iff` |
| 第 13 条 | 刻画经营者按规定明码标价的作为义务，以及不得在标价之外加价出售商品、不得收取任何未予标明费用的禁止规范 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art13_price_marking_spec` |
| 第 15 条 | 刻画各类中介机构提供有偿服务收费适用本法的原则，并保留“法律另有规定的，按照有关规定执行”的特别法让位分支 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art15_intermediary_fee_iff` |
| 第 16 条 | 刻画经营者销售进口商品、收购出口商品遵守本章规定、维护国内市场秩序的义务 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art16_import_export_iff` |
| 第 17 条 | 刻画行业组织遵守价格法律法规、加强价格自律并接受政府价格主管部门工作指导的义务 | `CnLaw.Semantics.Economic.Price.GeneralAndOperators.art17_trade_association_iff` |

### 二、政府定价程序、价格总水平调控、监督检查与法律责任（`RegulationAndSupervision` 及既有模块补全）

| 条文 | 规则要点与核验边界 | 核心定理 |
|---|---|---|
| 第 21 条 | 刻画制定政府指导价、政府定价须依据社会平均成本、市场供求、国民经济与社会发展要求、社会承受能力并实行合理差价的要求 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art21_gov_pricing_criteria_iff` |
| 第 22 条第 2 款 | 补全既有 `PricingAuthority` 模块中有关单位在价格、成本调查时如实反映情况并提供必需帐簿、文件及其他资料的配合义务 | `CnLaw.Semantics.PricingAuthority.price_cost_survey_cooperation_iff` |
| 第 24 条 | 刻画政府指导价、政府定价制定后由制定价格的部门向消费者、经营者公布的义务 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art24_price_publication_iff` |
| 第 25 条 | 刻画政府按经济运行情况与法定权限程序适时调整价格的义务，以及消费者、经营者提出调整建议的权利 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art25_adjustment_and_proposal_spec` |
| 第 26–29 条 | 依次刻画国家稳定市场价格总水平目标与综合政策措施、重要商品储备与价格调节基金、价格监测制度以及农产品市场收购价过低时的保护价格机制 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art26_to_29_macro_control_spec`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art26_macro_target_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art27_reserve_and_fund_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art28_price_monitoring_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art29_protective_price_iff` |
| 第 32 条 | 补全既有 `PriceExecution` 模块中法定价格干预措施、紧急措施适用情形消除后的及时解除义务 | `CnLaw.Semantics.PriceExecution.art32_lifting_duty_iff` |
| 第 33–34 条 | 刻画县级以上政府价格主管部门的监督检查与处罚职权，以及询问、查询复制帐簿资料、检查财物（必要时责令暂停相关营业）与先行登记保存四项调查职权及禁止转移隐匿销毁义务 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art33_to_34_inspection_spec`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art33_inspection_competence_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art34_inspection_powers_iff` |
| 第 35–36 条 | 刻画经营者接受检查时如实提供资料的义务，以及价格工作人员不得移作他用、不得泄露当事人商业秘密的禁止义务 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art35_to_36_inspection_duties_spec`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art35_truthful_provision_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art36_staff_confidentiality_iff` |
| 第 37–38 条 | 刻画社会监督、舆论监督、价格违法举报制度以及对举报者的鼓励与保密义务 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art37_to_38_public_supervision_spec`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art37_public_media_supervision_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art38_reporting_system_iff` |
| 第 42 条 | 以精确整数分（5,000 元即 `500_000` 分，含端点）刻画违反明码标价规定的责令改正、没收违法所得与五千元以下并处罚款上限 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art42_price_marking_fine_iff` |
| 第 43 条 | 刻画拒不暂停营业或转移、隐匿、销毁登记保存财物时一倍以上三倍以下（均含端点）罚款的精确整数分判定；基数为零时保持未定（`FactStatus.undetermined`），不强行代入零基数乘法 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art43_defiance_fine_positive_iff`、`CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art43_defiance_zero_base_undetermined` |
| 第 46 条 | 刻画价格工作人员泄密、滥用职权、徇私舞弊、玩忽职守、索贿受贿按是否构成犯罪分流追究刑事责任或依法给予处分的责任结构 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art46_price_staff_liability_spec` |
| 第 47 条第 1 款 | 补全既有 `PricingAuthority` 模块中国家行政机关依法收费、严控收费项目与范围标准及国务院另行制定管理办法的规范 | `CnLaw.Semantics.PricingAuthority.admin_agency_fee_control_iff` |
| 第 48 条 | 以精确公历日期（1998 年 5 月 1 日，含施行当日）刻画本法施行时间边界 | `CnLaw.Semantics.Economic.Price.RegulationAndSupervision.art48_commencement_iff` |

### 三、逐条原文—规则机器核验（NormVerify）与上游抽取说明

- **全法对齐**：《中华人民共和国价格法》全部 48 条均已纳入 `scripts/norm_verify_registrations/cn_05_030.json` 注册清单，对应 `CnLawNational.N.Economic.S030` 全部 69 款规范节点、91 条规范记录；`Conduct`、`PriceExecution` 与 `PricingAuthority` 原先误以施行日期 `1998-05-01` 标注的版本号已统一修正为官方语料清单中的权威通过日期 `1997-12-29`。
- **第 11 条第（一）项（上游拼接换行说明）**：上游规范层 `i_18[0]` 将统领句与第（一）项无换行拼接；模型在原文中保留官方换行并通过 `joinPrintedLines := true` 完成 Lean 投影回归核验（`#guard` 通过），快速静态扫描仍诚实将第 11 条记为 `partial`（`95/95` 映射、`67/95` 抽取）。
- **第 18 条（上游引文截断诚实标注为部分核验）**：上游规范层 `i_26[0]` 将第 18 条五类商品和服务范围保留在 `scope` 字段中，但其 `quote` 字段仅截取至冒号前的统领句，未包含第（一）至（五）项分项原文。本模块保留完整逐字原文映射并仅对统领句建立投影，不强行伪造分项投影，因此第 18 条在机器核验中如实呈现为部分核验（`partial`）。
- **第 34 条第（四）项（双记录拆分不互相遮蔽）**：上游规范层将第（四）项拆分为先行登记保存职权（`i_50[4]`）与禁止当事人转移、隐匿、销毁义务（`i_50[5]`）两条记录。模型采用前缀职权映射与尾句禁止义务映射分离投影，使两条记录各自独立通过机器核验。
- **第 5 条与第 20 条（职权分配定性）**：第 5 条“负责全国/本行政区域内的价格工作”与第 20 条“按照定价目录规定的定价权限和具体适用范围制定”属行政管辖与定价职权配置条款，上游按职权（`.power`）归类，模型对应以职权（`.authority`）投影，符合中国成文法职权条款的法教义学属性。
