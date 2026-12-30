## 台湾同胞投资的范围与征收例外

本专题核验[《中华人民共和国台湾同胞投资保护法》](http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html)第2条（第1款法律适用与转致、第2款定义范围）及第4条。该文本于1994年3月5日通过，经2016年9月3日第一次修正、2019年12月28日第二次修正（权威版别 `2019-12-28`），自2020年1月1日起施行。模块为 `CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation`，登记见 `data/semantic_coverage/taiwan-investment-protection.json`（`cn_05_018`），并已纳入全法逐条原文—规则机器核验登记 [`scripts/norm_verify_registrations/cn_05_018.json`](../../../scripts/norm_verify_registrations/cn_05_018.json)。

该法此前仅第5、6、10条经 [Proceeds 专题](taiwan-investment-proceeds.md) 登记语义证据；本专题按路线图第 3 层“漏斗式深度精证”补足第2条第2款与第4条，条款不重叠，不新增缺陷定性。

### 法源与查重

- 第2条第2款原文：“本法所称台湾同胞投资是指台湾地区的公司、企业、其他经济组织或者个人作为投资者在其他省、自治区和直辖市投资。”
- 第4条原文：“国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。”
- 2026-12-14 已从上述官方页面逐字核对两段引文。
- 查重时该法已有 [Proceeds 专题](taiwan-investment-proceeds.md) 对第5、6、10条的登记；本专题只补足第2条第2款与第4条，条款不重叠，开放 PR 中没有以该法第2条第2款、第4条为标题的专题。仓库现有 `results/admin_regs/faults.jsonl` 候选 `7eb4e97fb47d` 只登记《台湾同胞投资保护法实施细则》第2条第1款与本法第2条第2款的跨层级定义口径差异，本专题不重复处理该定义异同，而是核验投资范围与第4条征收结构。
- 本法未在本专题中另引《外商投资法》第20条作直接适用依据。两部法律的适用对象与转致关系不同，不能把“外国投资者”的补偿标准直接套到台湾同胞投资者；相关比较只作为法学复核背景，不写成 Lean 定理。

### 投资范围

| 定理 | 核验内容 |
| --- | --- |
| `art2p1_application_iff` | 第2条第1款：属于台湾同胞投资时适用本法；本法未规定且国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行。 |
| `inScope_established_iff` | 只有“台湾地区投资者 + 其他省、自治区、直辖市”才落入第2条第2款的定义。 |
| `inScope_negated_iff` | 投资者已明确为其他来源，或目的地已明确为台湾地区、香港、澳门或境外时，否定落入本法定义。 |
| `foreign_investor_out`、`hong_kong_macao_out` | 分别核验两类明确排除情形。 |
| `unresolved_origin_pending` | 来源地未核定且目的地已核定为内地省级目的地时保持未定；明确排除的目的地仍为否定。 |

模型把“其他省、自治区和直辖市”抽象为一个已核定的内地省级目的地类别，不在 Lean 中枚举全部行政区划。目的地为台湾地区、香港、澳门或境外时，均不属于“其他省、自治区和直辖市”。投资者资格、投资形式、准入条件、实际控制关系均另核。

### 第4条：国有化与征收

第4条前句把“国有化”和“征收”并列禁止，分号后的例外只写“征收”。模块并列保留两种读法：

- **文义读法**：国有化始终禁止；例外只开放征收。
- **功能读法**：国有化可作为征收的一种形态，进入同一四项例外。

征收的四项门槛为：特殊情况、社会公共利益、法律程序、相应补偿。四者须同时成立；任一明确否定即阻断；仅当没有明确否定且至少一项未核定时保持未定。`相应补偿` 是外部法律判断，不设统一金额标准。

[2020年修订的实施细则](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_ece8962d95464c53aacd4001daf3ecd9.html)第5条规定，本法及细则未规定的事项比照适用有关涉外经济法律、行政法规。第22条已明确补偿以征收决定前一刻的投资价值为基准，并计入从征收日至支付日按合理利率计算的利息，且可依法兑换外汇、汇回台湾或境外。因此，在应计利息被遗漏时，不得将“相应补偿”直接核定为成立；具体估值、利率及其他适用规范须另核。第28条还规定台湾同胞通过其设于其他国家或地区的组织在大陆投资时可以比照适用细则；本专题的直接定义模型不裁决该比照适用路径。

| 定理 | 核验内容 |
| --- | --- |
| `expropriation_iff`、`expropriationGate_negated_iff`、`expropriationGate_undetermined_iff` | 征收四项门槛的完整三态充要刻画（全成立则成立、任一明确否定则否定、无否定且至少一项待核则未定）。 |
| `permittedReading_expropriation_three_valued`、`permittedReading_functional_nationalization_three_valued`、`permittedReading_procedure_three_state_witness` | 直接在 `permittedReading.expected` 入口证明两种读法下的征收与功能读法下的国有化完整三态刻画，并对照法律程序分别取未定、否定、成立的三态切换。 |
| `all_conditions_necessary`、`compensation_required`、`procedure_required` | 从征收成立反推四项必要条件。 |
| `missing_compensation_blocks`、`missing_procedure_blocks` | 补偿或法律程序被明确否定时，征收被阻断。 |
| `pending_compensation` | 其余三项成立而补偿未核定时，征收保持未定。 |
| `nationalization_forbidden_literal` | 文义读法下，国有化在任何事实组合中均为禁止。 |
| `nationalization_functional_iff` | 功能读法下，国有化与征收共用同一四项门槛。 |
| `readings_diverge_on_nationalization` | 四项门槛全部成立时，文义读法仍禁止国有化，功能读法放行，两种读法结论相反。 |
| `requisition_unresolved` | 第4条未出现“征用”，该分支保持未定，不因四项例外成立而自动放行。 |
| `literal_gate_ignores_timeliness_and_fairness` | 文义模型对“及时”和“公平合理”不敏感；即使两项均被否定，只要四项明文门槛成立，征收仍被本模型放行。 |

最后一项只证成固定“相应补偿”判断时模型对两个未参与计算的字段不敏感。实施细则第22条已规定估值和利息，不能由该定理推出法律允许遗漏利息或不公平补偿。其他及时、公平合理要求如何适用，以及国有化是否属于征收，仍须法学复核。

### 算例

设四项门槛全部成立：

- 征收：文义读法放行。
- 国有化：文义读法仍禁止；功能读法放行。
- 征用：未定。

设前三项成立、相应补偿被明确否定：征收被阻断。设前三项成立、相应补偿未核定：征收保持未定。设四项均成立但及时补偿与公平合理补偿均被否定：文义模型仍放行征收，显示该模型不覆盖这两个维度。

### 验证

```text
lake build CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation
# 23 条公开定理逐项 #print axioms：仅标准公理（propext 等）
python scripts/semantic_coverage.py
```

本专题未宣称任何条款已被定性为立法技术瑕疵。国有化的功能读法、相应补偿是否吸收及时与公平合理、征用是否另受其他法律规范，均保留给法学复核。
