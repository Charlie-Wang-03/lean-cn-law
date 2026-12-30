# 破坏选举：刑法第256条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-election-disruption.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean) · [映射分片](../../mapping/criminal/criminal-election-disruption.md)

《刑法》第256条规定：在选举各级人民代表大会代表和国家机关领导人员时，以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段破坏选举或者妨害选民和代表自由行使选举权和被选举权，情节严重的，处三年以下有期徒刑、拘役或者剥夺政治权利。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：各项手段、破坏选举或妨害自由行使选举权和被选举权、情节严重的认定，自首立功、数罪并罚、拘役与剥夺政治权利等主刑与附加刑、宣告刑裁量。

## 模型核到的边界

- **第256条构成要件**：选举期间 ∧ 法定手段 ∧ 破坏选举或者妨害选民和代表自由行使选举权和被选举权 ∧ 情节严重 → 成立。
- **第256条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、剥夺政治权利不在本模型。

## 算例与边界

- 四要件并存 → 成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“选举”的范围**：各级人民代表大会代表和国家机关领导人员的选举；村民委员会等自治选举是否适用。
2. **手段与结果**：暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等的手段认定；破坏选举或妨害自由行使选举权和被选举权的认定。
3. **“情节严重”**的标准。

## 范围与验证

- 模型证明的是第256条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean --check-downstream`：生成 24 个候选（22 有效、2 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第256条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-election-disruption.json`](../../../data/semantic_coverage/criminal-election-disruption.json)。
