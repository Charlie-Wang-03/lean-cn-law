# 侵犯通信自由：刑法第252条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-communication-freedom.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean) · [映射分片](../../mapping/criminal/criminal-communication-freedom.md)

《刑法》第252条规定：隐匿、毁弃或者非法开拆他人信件，侵犯公民通信自由权利，情节严重的，处一年以下有期徒刑或者拘役。本专题分离构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“信件”的范围，“隐匿、毁弃、非法开拆”“侵犯公民通信自由权利”“情节严重”的认定，与私自开拆、隐匿、毁弃邮件、电报罪（第253条）的界分，自首立功、数罪并罚、拘役等主刑与宣告刑裁量。

## 模型核到的边界

- **第252条构成要件**：（隐匿、毁弃他人信件 ∨ 非法开拆他人信件）∧ 侵犯公民通信自由权利 ∧ 情节严重 → 成立。
- **第252条有期徒刑幅度**：一年以下为 6–12 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 隐匿他人信件 + 侵犯通信自由权利 + 情节严重 → 成立；非法开拆 + 权利侵害 + 情节严重 → 成立；三项之一否定 → 否定；某一行为未定而另一否定 → 未定（行为未定 + 其余成立 → 未定）。
- 月数边界：5 个月否定、6 与 12 个月成立、13 个月否定。

## 待法学复核的问题

1. **“信件”的范围**：电子邮件、即时通信等是否属于“信件”。
2. **“隐匿、毁弃、非法开拆”与“情节严重”**：行为方式与情节的标准。
3. **与第253条的界分**：邮政工作人员私自开拆、隐匿、毁弃邮件、电报罪与本罪的界限与竞合。

## 范围与验证

- 模型证明的是第252条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean --check-downstream`：生成 24 个候选（22 有效、2 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第252条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-communication-freedom.json`](../../../data/semantic_coverage/criminal-communication-freedom.json)。
