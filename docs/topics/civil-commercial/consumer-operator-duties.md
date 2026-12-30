# 经营者基本义务有哪些：消费者权益保护法第16至19条的边界

[English](../../en/topics/civil-commercial/consumer-operator-duties.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/OperatorGeneralDuties.lean) · [映射分片](../../mapping/civil-commercial/consumer-operator-duties.md)

经营者提供商品或服务时，既要依法依约履行义务、诚信经营，也要听取消费者意见、保障安全并妥善处理缺陷。《消费者权益保护法》第16至19条规定了这些一般义务。本专题逐条建模，与既有质量保证、退货与缺陷举证专题互补。

## 法源与范围

- [《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)（2013-10-25 第二次修正，2014-03-15 施行，`cn_03_006`）第十六至十九条。
- 第20条以后经营者义务及第23至25条质量保证、退货规则等另见既有专题，本专题不重复。
- 未纳入：商品服务质量和安全的具体判断、约定是否违背法律法规、不公平不合理交易条件与强制交易的认定、监督方式、缺陷与危险认定、措施适当性与及时性、召回费用数额。

## 模型核到的边界

- **第十六条（依法依约与公平交易）**：三个分量分别记录法定义务是否成立、约定是否可履行（约定存在且不违背法律法规）、公平交易是否合规（诚信经营保障权益且无不公平不合理交易条件或强制交易）。
- **第十七条（听取意见与接受监督）**：听取消费者意见和接受消费者监督两项须同时成立，任一明确否定即不合规，待查时保持待定。
- **第十八条（安全保障）**：商品或服务须符合人身财产安全要求；可能危及安全时须作出真实说明和明确警示，并说明正确使用及防止危害的方法；经营场所经营者须尽到安全保障义务。模型把商品服务安全与经营场所安全分列。
- **第十九条（缺陷处置与召回费用）**。发现缺陷且有危及人身、财产安全的危险时，经营者须立即报告、告知消费者并采取处置措施。经营者采取召回措施时，还须承担消费者因商品被召回支出的必要费用。两项义务分别判断。

## 算例与边界

- 经营者有约定且约定不违背法律法规：按约定履行义务可执行；约定违背法律法规：约定履行义务不成立；无法定义务且无有效约定：相关分量否定。
- 听取意见与接受监督均成立：合规；任一否定：不合规；仅一项待查：合规状态待定。
- 商品不存在安全危险且符合安全要求：商品安全合规；可能危及安全但无真实说明或明确警示：不合规；仅是否可能危及安全待查：保持待定。
- 商品已经召回，消费者支出必要的寄回运费，经营者拒绝承担。即使尚未查清经营者是否发现缺陷，整体合规仍为否证。若处置义务已确定未触发，而召回费用是否承担尚未查清，整体合规为未定。

## 待法学复核的问题

1. 第16条法定义务、约定义务与不公平不合理交易条件的认定。
2. 第17条听取意见、接受监督的方式和标准。
3. 第18条“可能危及人身、财产安全”的判断、警示与说明的充分性及经营场所安全保障范围。
4. 第19条“立即”的时限、缺陷与危险认定、措施适当性及召回必要费用范围。

## 范围与验证

- 模型证明的是第16至19条所写要件在给定事实输入下的逻辑后果；经营者义务履行、危险、缺陷与费用等事实由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 变异复验命令为 `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ConsumerProtection/OperatorGeneralDuties.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived`。统计时区分有效与无效样本。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/consumer_protection_law.md`；全国覆盖登记见 [`data/semantic_coverage/consumer-operator-duties.json`](../../../data/semantic_coverage/consumer-operator-duties.json)。
