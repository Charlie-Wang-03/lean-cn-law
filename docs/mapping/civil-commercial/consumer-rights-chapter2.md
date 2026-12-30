## 《消费者权益保护法》第二章消费者的权利（第7至15条）

[《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)（2013-10-25 第二次修正，2014-03-15 施行，`cn_03_006`，版次键 `2013-10-25`）第二章「消费者的权利」整章第7至15条（9 条、16 款）：人身财产安全保护、知情与具体信息请求、自主选择、公平交易与拒绝强制交易、依法获赔、依法结社、消费知识权利与自我保护义务、人格尊严与个人信息保护、监督与检举控告批评建议。本专题为该章新增独立深度模型与逐款对照投影，与既有第十六至十九条经营者义务专题分模块、分条号不重叠。

模块 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2` · 命名空间 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第七条 | 第1款「购买、使用商品和接受服务时」仅修饰该款人身、财产安全不受损害的权利；第2款要求商品和服务符合安全要求无此场景状语。分量一以条件蕴含核第1款消费场景未受损实现状态（场景前提明确不成立时不判权利受侵害），分量二独立核第2款安全要求符合状态；两法源均已绑定，受损不消灭法定权利。 | `art7_safety_rule_exact`, `art7_p1_intact_established_iff`, `art7_p1_intact_negated_iff`, `art7_safety_req_established_iff`, `art7_safety_req_negated_iff`, `art7_boundary_cases` |
| 第八条 | 第1款真实知情状态要求消费关系成立且告知真实，其概括权利项与第2款信息项目分属两个枚举类型。第2款规则直接编码13项商品信息、3项服务信息及「等有关情况」开放尾项：商品场景下13项商品信息必属法定明列范围、服务场景下3项服务信息必属法定明列范围，跨类明列项不属本类明列范围（是否另依开放尾项支持由外部核定），开放尾项取外部同类核定三态。 | `art8_true_info_rule_exact`, `art8_true_info_iff`, `art8_true_info_negated_iff`, `info_scope_goods_items_established`, `info_scope_service_items_established`, `info_scope_cross_class_negated`, `info_scope_other_relevant_eq`, `info_scope_boundary_cases`, `art8_truth_boundary_cases` |
| 第九条 | 第2款自主选择涵盖选定经营者/品种/方式等积极选定，也涵盖「不购买任何一种商品、不接受任何一项服务」的消极决定；规则以消费者自主作出决定且未受经营者强迫为前提，积极选定或消极决定任一成立即为 `.established`，不要求所选对象在经营者提供范围内。第1款概括自主权与第3款比较、鉴别和挑选权已列入关联法源；比较、鉴别、挑选行为本身是否发生由外部另行核定，不作为第2款选择决定的前提。 | `art9_choice_exact`, `art9_choice_established_iff`, `art9_choice_negated_iff`, `art9_choice_undetermined_iff`, `art9_choice_boundary_cases` |
| 第十条 | 第2款句首「在购买商品或者接受服务时」的消费交易前提由外部核定。明列公平交易条件（质量保障、价格合理、计量正确）满足状态与未受强制交易状态分两分量计算；模型另以开放尾项类型保留「等公平交易条件」的开放表述。强制交易存在时未受强制分量为否定，消费者依法享有拒绝经营者强制交易行为的权利，禁止性规范另见第16条。 | `art10_fair_trade_exact`, `art10_named_conditions_iff`, `art10_named_conditions_negated_iff`, `art10_unforced_state_iff`, `art10_unforced_state_negated_iff`, `art10_boundary_cases` |
| 第十一条 | 因购买、使用商品或接受服务受到人身或财产损害即触发依法获得赔偿请求要件：人身损害与财产损害按析取处理（任一明确成立即满足损害项，另一项待核不影响），再与消费致害范围合取。只判定请求要件触发，不判定赔偿数额。 | `art11_compensation_exact`, `art11_compensation_established_iff`, `art11_compensation_negated_iff`, `art11_compensation_boundary_cases` |
| 第十二条 | 依法成立社会组织的权利包含法定成立条件与维护消费者自身合法权益宗旨两项条件（强克莱尼合取）；具体登记程序与社会组织法人资格另依行政法规核定。 | `art12_association_exact`, `art12_association_established_iff`, `art12_association_negated_iff`, `art12_association_boundary_cases` |
| 第十三条 | 第1款为消费者获得消费知识的权利，第2款为消费者自我保护义务，两者分开建模。义务模型将「努力掌握知识与使用技能」与「正确使用商品并提高自我保护意识」分列两个独立分量，核对的是掌握状态而非结果苛责；其中正确使用商品对应原文「正确使用商品」，纯接受服务不涉及商品使用时该分量的适用边界由外部核定。 | `art13_duty_exact`, `art13_knowledge_skill_iff`, `art13_knowledge_skill_negated_iff`, `art13_use_awareness_iff`, `art13_use_awareness_negated_iff`, `art13_duty_boundary_cases` |
| 第十四条 | 第14条句首「在购买、使用商品和接受服务时」同时修饰人格尊严与民族风俗习惯尊重、个人信息依法保护两项并列权利；两分量均以条件蕴含对称纳入该前提，场景明确不成立时不把「不适用」误报为「未受保护」，消费场景内两权利受尊重/保护事实仍独立区分。 | `art14_dignity_info_exact`, `art14_dignity_custom_established_iff`, `art14_dignity_custom_negated_iff`, `art14_info_protected_established_iff`, `art14_info_protected_negated_iff`, `art14_boundary_cases` |
| 第十五条 | 第2款第一类检举控告对象为「侵害消费者权益的行为」，不限行为人仅为经营者（其他主体侵权亦可检举控告）；第二类为国家机关及其工作人员在保护消费者权益工作中的违法失职行为。任一对象明确存在即触发检举控告（析取），两类并存为另一分量（合取）；第2款后半句对保护消费者权益工作提出批评、建议的权利独立存在，不以发生侵权或违法失职为前提。 | `art15_supervision_exact`, `art15_any_target_established_iff`, `art15_any_target_negated_iff`, `art15_both_targets_established_iff`, `art15_both_targets_negated_iff`, `art15_or_vs_and_boundary_cases` |

## 未纳入范围与适用边界

- 商品或服务安全标准、质量、价格合理性、损害与消费行为因果关系、经营者告知内容真实性、人格侵权与个人信息违法的具体认定，均作为外部事实输入，由证据或审理者核定。
- 第8条第2款「等有关情况」与第10条第2款「等公平交易条件」保留开放尾项，具体未列明事项是否属于同类合理范围不作封闭截断；第8条第2款跨类明列项是否可依开放尾项请求，亦须按同类性由外部核定。
- 消费者九项法定权利的存在不以经营者实际履行义务为前提；规则模型中的否定状态指对应事实/条件分量未满足，不等于该法定权利被剥夺。第7条与第14条对「不适用」的场景前提采用条件蕴含，不混同为权利侵害。

## 三值逻辑与核验口径

所有 `FactStatus` 规则采用强克莱尼语义：合取在任一合取项明确为否时即为否定（即使另一项未定），仅当无明确否定且至少一项未定时为待定；析取在任一析取项明确为是时即为成立（即使另一项未定）。每条规则均给出函数等式、成立与否定双充要定理及混合状态边界算例。

## 验证与来源

- 模块构建：`lake build CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`
- 单模块核验：`python scripts/normverify_fast.py --module CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`（实测状态 `complete`，16 个逐款类型化投影全部通过，第7至15条均为 `complete` 且实质映射字符数与抽取字符数相等）
- 架构门禁：`python scripts/check_semantics_conformance.py --base origin/main`
- 变异复验：`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ConsumerProtection/ConsumerRightsChapter2.lean --check-downstream --fail-on-survived`
- 全部 52 条公开定理经 `#print axioms` 核查，仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`。
- 法源引文逐字核对自 `corpus/consumer_protection_law.md`；全国覆盖登记见 [`data/semantic_coverage/consumer-rights-chapter2.json`](../../../data/semantic_coverage/consumer-rights-chapter2.json)。
