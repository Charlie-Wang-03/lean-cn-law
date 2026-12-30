# 非法剥夺宗教信仰自由与侵犯少数民族风俗习惯：刑法第251条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-religious-freedom-ethnic-customs.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean) · [映射分片](../../mapping/criminal/criminal-religious-freedom-ethnic-customs.md)

《刑法》第251条规定：国家机关工作人员非法剥夺公民的宗教信仰自由和侵犯少数民族风俗习惯，情节严重的，处二年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“非法剥夺公民的宗教信仰自由”“侵犯少数民族风俗习惯”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第251条（构成要件）**：国家机关工作人员 ∧（非法剥夺公民的宗教信仰自由 ∨ 侵犯少数民族风俗习惯）∧ 情节严重 → 构成要件成立。
- **第251条有期徒刑幅度**：二年以下为 6–24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 国家机关工作人员 + 非法剥夺宗教信仰自由 + 情节严重 → 成立；国家机关工作人员 + 侵犯少数民族风俗习惯 + 情节严重 → 成立；非国家机关工作人员 → 否定；两项行为均否定 → 否定；情节严重否定 → 否定；某一行为未定且另一否定 → 未定。
- 月数边界：5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **主体**：“国家机关工作人员”的范围。
2. **两项行为**：“非法剥夺公民的宗教信仰自由”“侵犯少数民族风俗习惯”的认定；两项行为能否并罚的界限。
3. **“情节严重”**：情节严重的认定标准。

## 范围与验证

- 模型证明的是第251条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
