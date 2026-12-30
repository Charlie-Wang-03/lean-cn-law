---

## 烟草专卖法｜总则、种植调拨、生产标志与辅助品专卖管理

[《中华人民共和国烟草专卖法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html)（`cn_05_010`，2015-04-24 第三次修正并施行）。[语义模块](../../../CnLaw/Semantics/Economic/TobaccoMonopoly/GeneralAndProduction.lean) `CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction`，命名空间 `CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction`。

| 条款 | 模型与可核验结论 | 公开定理 |
| --- | --- | --- |
| 第 1 条 | 五项立法目的合取要件（专卖管理、有计划组织生产经营、提高质量、维护消费者利益、保证国家财政收入）。 | `art1_purpose_iff` |
| 第 3 条 | 生产、销售、进出口三环节专卖管理与烟草专卖许可证制度合取要件。 | `art3_monopoly_regime_iff` |
| 第 4 条 | 省级烟草专卖行政主管部门主管本辖区工作，实行以国务院烟草专卖行政主管部门领导为主的双重领导顺位。 | `art4_dual_leadership_central_primary` |
| 第 5 条 | 第 1 款科研开发、提质、降焦降害合取义务；第 2 款分别刻画公共场所禁限、青少年劝阻与中小学生禁止吸烟，不将劝阻混同为禁止。 | `art5_research_iff`、`art5_smoking_control_distinction` |
| 第 6 条 | 民族自治地方专卖管理兼顾本法与民族区域自治法并照顾当地利益及烟叶种植和烟草制品生产。 | `art6_autonomous_area_iff` |
| 第 8 条 | 因地制宜培育推广优良品种及当地烟草公司组织供应。 | `art8_seed_supply_iff` |
| 第 11 条 | 跨省调拨由国务院计划部门下达、省内由省级计划部门下达，禁止其他单位和个人变更，调拨必须签订合同。 | `art11_transfer_control_iff` |
| 第 13 条 | 烟草制品生产企业为扩大生产能力进行基本建设或技术改造，须经国务院烟草专卖行政主管部门批准。 | `art13_capacity_expansion_iff` |
| 第 17 条 | 卷烟、雪茄烟包装须同时标明焦油含量级和“吸烟有害健康”。 | `art17_packaging_label_iff` |
| 第 18 条 | 广播电台、电视台、报刊三类媒介禁止播放、刊登烟草制品广告（后行广告法更广禁令另核）。 | `art18_ad_ban_iff` |
| 第 19 条 | 第 1 款强制申请商标注册限卷烟、雪茄烟和有包装烟丝；第 2 款禁止假冒他人注册商标涵盖全部烟草制品。 | `art19_trademark_rule_iff` |
| 第 20 条 | 烟草制品商标标识须由省级工商行政管理部门指定企业印制，非指定企业禁止印制。 | `art20_label_printing_iff` |
| 第 24 条 | 卷烟纸、滤嘴棒、烟用丝束、烟草专用机械（仅指整机）生产企业须经中央主管部门批准并取证。 | `art24_auxiliary_license_iff` |
| 第 25 条 | 四类辅助专卖品生产企业须同时按中央主管部门计划与订货合同组织生产。 | `art25_production_order_iff` |
| 第 26 条 | 四类辅助专卖品只可销售给烟草公司或持证烟草制品生产企业。 | `art26_sales_restriction_iff` |
| 第 27 条 | 国务院烟草专卖行政主管部门根据国务院规定管理进出口贸易和对外经济技术合作。 | `art27_foreign_trade_iff` |

### 逐条原文—规则机器核验（NormVerify）说明

本模块全部 16 条已接入独立核验登记 `scripts/norm_verify_registrations/cn_05_010.json`（核验 `CnLawNational.N.Economic.S010` 对应 30 条抽取记录中的 29 条忠实记录，保留全部 16 条 100% 逐字原文字符映射）：

- **完整核验**（13 条）：第 1、3、4、6、8、11、13、17 至 20、24、27 条全部通过逐字原文映射与类型化投影校验。
- **诚实标记为部分核验**（3 条，源于上游抽取层边界）：
  - 第 5 条第 2 款：上游抽取记录将“劝阻青少年吸烟”误标为面向“青少年”的禁止性规范（`.prohibition`），与条文区分“劝阻青少年吸烟”和“禁止中小学生吸烟”的原意不符；本模块保留原文字符映射而不构造误导性投影。
  - 第 25、26 条：上游抽取记录引文截去了主语“生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业”，本模块将主语单独作无投影原文字符映射并对实际引文片段声明投影，不虚报完整核验。
