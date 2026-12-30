# 中国政府采购

谁的报价进入基准价，谁能获得推荐资格，哪些情形需要停止评标？本专题从采购方式和资格审查出发，核对同一项目的评审、签约、救济和责任。金额与评分使用精确运算。各函数标明单位，接入以分计价的台账时须先换算。

[逐条映射](../../../data/government_procurement/coverage.csv)列出 17 份规范的 500 条记录，其中 92 条已建模、352 条部分建模、56 条仅作背景。[全国法律证据分片](../../../data/semantic_coverage/government-procurement.json)列出《政府采购法》81 个条号的公开证明，包含部分建模。原表将第 1、3、9、13、14、39、87 条列为背景。下文将第 39 条与第 31 条合读，[四项证明另行登记](../../../data/semantic_coverage/procurement-single-source.json)，另见[原则与实施义务](gov-procurement-completion.md)。配套文件不计入全国法律部数。

## 法源与核对入口

- [《中华人民共和国政府采购法》](https://guangdong.chinatax.gov.cn/gdsw/czsw_zfcg/2019-06/14/content_7b3cd6a08023458ba310e5664c752cea.shtml)（GPL，2014 年 8 月 31 日修正）、[《中华人民共和国政府采购法实施条例》](https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201502/t20150227_1195516.htm)（GPR，2015 年 3 月 1 日施行）。
- [财政部令第 87 号](https://www.mof.gov.cn/gp/xxgkml/tfs/201707/t20170718_2652766.htm)（2017 年 10 月 1 日施行）、[第 94 号](https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm)（2018 年 3 月 1 日施行）、[财库〔2026〕2 号](https://gks.mof.gov.cn/guizhangzhidu/202601/t20260121_3982332.htm)（CK26002，2026 年 2 月 1 日施行）。
- [编号、版本与官方发布页](../../../data/government_procurement/sources.csv)共列 24 份规范，含 7 份用于衔接其他程序的依据。通知分段、附件的定位见映射表的 clauses 栏，编号末三位不能一律当作法定条号。

| 法源 | 哪个条件改变结果 | Lean 证明 |
|---|---|---|
| GPL 2, 4, 26–32 · GPR 7, 25, 28 | 同一预算项目下，两次添购各自未达公开招标标准，合计可能超过标准。须另查品目、年度、批准与预算调整。 | [`topUp_meets_split`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Route/Methods.lean) |
| GPL 22–25 · GPR 18, 20 | 提供整体设计的单位不投标，只由其控股子公司投标。窄读法未排除后者，仍须另核主体关系与其他限制。 | [`designer_affiliate_gap`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Party/Joint.lean) |
| GPL 34–35 · MOF87 27, 47 | 评委会人数、奇偶与专家占比分别计算。专家最低人数向上取整。 | [`feasiblePanel`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Tender/Panel.lean) |
| MOF87 31, 54–55, 57, 59 | 固定评审名单，用共同正分母精确换算评分。无优惠时，同品牌最高分集合与既有筛选一致，并列仍须另作决议。 | [`brand_pool_iff`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean) |
| MOF87 60 · CK26002 II | 分别比较均值、次低价和限价，保留专家判断。触发审查不会自行淘汰报价。 | [`trigger_iff`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/LowPrice.lean) |
| CK2046 9 · CK2219 II · GB2534 III | 核定主体身份与标的后，同一项优惠不因多重身份重复扣除。采购合同金额另计。 | [`multi_identity_single`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Policy/Stack.lean) |
| GPL 36–37, 77 · GPR 74 · MOF87 37 | 分别输入第 37 条的客观联系与第 74 条行为事实。单凭联系不能在此模型中推出罚款。 | [`penalty_ignores_links`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Collusion/Effect.lean) |
| GPL 31(3), 46–50 | 先区分添购与履行中追加。对补充合同以同一原额和既往分笔为输入，核对累计上限。 | [`supplement_ledger`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean) |
| GPL 52–58 · GPR 53–58 · MOF94 17, 26–28, 42 | 签约、质疑、投诉、处理、暂停各有时钟。请核对工作日、自然日、送达和顺延前提。 | [`pause_cannot_span`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) |
| GPL 71–82 · GPR 68 · MOF94 36 | 不答复且情节不严重时，两条路径的警告条件不同。保留两种结果交复核。 | [`unanswered_two_routes`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Formal/ContestCore.lean) |
| GPL 36 · GPR 25 · MOF87 31 · CO 3 | 并列检验家数、警告和工程采购方式三项分歧。适用范围见各定理。 | [`brand_count`](../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) |

## 证明的边界

请同时核对定义和定理前提。两模型等价的结论限于共同适用范围。证据真伪、行为定性、情节是否严重、日历例外和政策资格仍需外部认定。[算例与复现](../../topics/economic/government-procurement.md) · [法学复核清单](../../topics/economic/government-procurement-review.md) · [案例对照](../../topics/economic/government-procurement-cases.md)。

## 单一来源采购的方式事由与实施义务

模块 `CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4`，命名空间 `CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4`。

[《中华人民共和国政府采购法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_47b5807c40c040368eb5f13b489d6c43.html)第 3、31、39 条，限 2014 年 8 月 31 日修正版适用期间。先核本法适用和主体资格。第 27 条事前批准等程序另核。

| 条文 | 同一笔采购要核对什么 | 定理 |
|---|---|---|
| 第 31、39 条 | 货物或服务按同一原合同以分累计，添购超过原合同采购金额的 10% 只排除第三项。仍须看是否只能向唯一供应商采购，或不可预见的紧急情况是否导致无法向其他供应商采购。已采用该方式且原则、质量保障和价格合理性均成立时，实施结果与双方就该价达成合意的三态相同。 | `art31_over_cap_art39_agreement` |
| 第 3、31、39 条 | 已排除紧急与添购事由时，唯一供应商事由和实际采用分别判断。其余三原则、质量与合理性成立时，严格读法还核公平竞争，适配读法暂不计这一项。两者均核实际采用及合意，均待法学复核。 | `art31_ground_art39_readings` |
| 第 39 条 | 采购人与供应商共同负担义务。删去双方商定会使事项解码失败。若原文无误而合意证据不足，合意仍待核。 | `art39_duty_fields` |
| 第 39 条 | 两种读法下，解码后核原则、项目质量保障、双方商定和同一价格的合理性，连同实际采用，与原模型综合结果三态一致。未采用时综合结果为否，不能据此认定违法。 | `art39_decoded_compliance` |

第 27 条数额标准的前导语未收入抽取引句。第 37 条引句列明批准机关，结构化的批准事项却缺少机关及层级限定。两处均保留原文映射，仍待核验。第 39 条的核验结果不能证明已取得事前批准。
