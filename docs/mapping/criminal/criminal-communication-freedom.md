## 《刑法》第二百五十二条：侵犯通信自由罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十二条：隐匿、毁弃或者非法开拆他人信件，侵犯公民通信自由权利，情节严重的，处一年以下有期徒刑或者拘役。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime` · 命名空间 `CnLaw.Semantics.CriminalCommunicationFreedom`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十二条（构成要件） | （隐匿、毁弃他人信件 ∨ 非法开拆他人信件）∧ 侵犯公民通信自由权利 ∧ 情节严重 → 构成要件成立。 | `art252_communication_freedom_elements_iff`, `art252_communication_freedom_elements_negated_iff`, `art252_communication_freedom_elements_edges` |
| 第252条有期徒刑幅度 | 一年以下为 6 至 12 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art252_fixed_term_bounds_iff`, `art252_fixed_term_bounds_negated_iff`, `art252_fixed_term_bounds_edges` |

**未纳入本模块。** “信件”的范围，“隐匿、毁弃、非法开拆”“侵犯公民通信自由权利”“情节严重”的认定，与私自开拆、隐匿、毁弃邮件、电报罪（第253条）的界分，自首立功、数罪并罚、拘役等主刑与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第252条构成要件为“（隐匿、毁弃他人信件 ∨ 非法开拆他人信件）∧ 侵犯公民通信自由权利 ∧ 情节严重”；有期徒刑月数依第45条与第99条核定（6–12）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean --check-downstream`（生成 24 个候选：22 有效、2 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第252条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-communication-freedom.json`](../../../data/semantic_coverage/criminal-communication-freedom.json)。
