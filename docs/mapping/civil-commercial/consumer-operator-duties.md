## 《消费者权益保护法》第十六至十九条：经营者一般义务、听取监督、安全保障与缺陷处置

[《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)（2013-10-25 第二次修正，2014-03-15 施行，`cn_03_006`）第十六至十九条：经营者依法依约履行义务、诚信经营与禁止不公平交易；听取消费者意见并接受监督；商品服务安全保障、风险告知与经营场所安全保障；缺陷报告、告知消费者、处置措施与召回必要费用承担。第23至25条等质量保证与退货规则另见既有消费者保护专题，本模块不重复。

模块 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties` · 命名空间 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第十六条 | 法定义务成立、约定履行且约定不违背法律法规、诚信经营并保障消费者权益且无不公平不合理交易条件或强制交易；三个分量分别记录法定义务、约定可履行、公平交易合规。 | `art16_operator_duty_exact`, `art16_statutory_duty_iff`, `art16_statutory_duty_negated_iff`, `art16_agreement_enforceable_iff`, `art16_agreement_enforceable_negated_iff`, `art16_fair_dealing_iff`, `art16_fair_dealing_negated_iff`, `art16_edges` |
| 第十七条 | 听取消费者意见并接受消费者监督，两项须同时成立；任一明确否定即不合规，待查时保持待定。 | `art17_supervision_exact`, `art17_supervision_iff`, `art17_supervision_negated_iff`, `art17_edges` |
| 第十八条 | 商品或服务符合安全保障要求；可能危及安全时须真实说明、明确警示并说明正确使用及防止危害方法；经营场所经营者尽到安全保障义务。 | `art18_safety_duty_exact`, `art18_goods_safety_iff`, `art18_goods_safety_negated_iff`, `art18_premises_iff`, `art18_premises_negated_iff`, `art18_edges` |
| 第十九条 | 发现缺陷且有安全危险时须立即报告、告知消费者并采取处置措施。采取召回措施时须独立承担消费者因商品被召回支出的必要费用。两项分别判断，合取为第二分量。 | `art19_defect_response_exact`, `art19_obligation_triggered_iff`, `art19_obligation_triggered_negated_iff`, `art19_response_compliance_iff`, `art19_response_compliance_negated_iff`, `art19_edges`, `art19_recall_cost_independent_of_discovery`, `art19_recall_cost_edges` |

**未纳入本模块。** 商品或服务质量与安全的具体判断、约定是否违背法律法规、不公平不合理交易条件与强制交易的认定、监督方式、缺陷与危险认定、措施适当性、及时性与召回费用数额；第20条以后经营者义务及第23至25条质量保证、退货规则等由外部规范、既有专题或审理者核定。

**适用说明。** 本模块把第16条法定义务、约定可履行与公平交易合规分列；第17条要求听取意见与接受监督两项同时成立；第18条把商品服务安全与经营场所安全保障分列，风险告知义务因可能危及安全而触发；第19条第一分量仅记录缺陷处置义务是否触发，第二分量还独立核对召回费用。以上均不作为立法缺陷定性。

**验证。** 用 `lake build CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties` 构建主题，用 `python scripts/check_semantics_conformance.py --base origin/main` 核查架构。变异复验使用 `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ConsumerProtection/OperatorGeneralDuties.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived`，无效样本另计。公开定理的 `#print axioms` 核查仅见标准公理 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/consumer_protection_law.md`；全国覆盖登记见 [`data/semantic_coverage/consumer-operator-duties.json`](../../../data/semantic_coverage/consumer-operator-duties.json)。
