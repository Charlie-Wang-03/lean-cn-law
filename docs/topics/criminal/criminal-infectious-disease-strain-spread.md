# 传染病菌种、毒种扩散：刑法第331条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-infectious-disease-strain-spread.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseStrainSpreadCrime.lean) · [映射分片](../../mapping/criminal/criminal-infectious-disease-strain-spread.md)

《刑法》第331条规定：从事实验、保藏、携带、运输传染病菌种、毒种的人员，违反国务院卫生行政部门的有关规定，造成传染病菌种、毒种扩散，后果严重的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“从事实验、保藏、携带、运输传染病菌种、毒种的人员”“国务院卫生行政部门的有关规定”“造成传染病菌种、毒种扩散”“后果严重”“后果特别严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第331条（构成要件）**：人员身份 ∧ 违反规定 ∧ 造成扩散 ∧ 后果严重 → 构成要件成立。
- **第331条两档法定刑**：基本档（三年以下有期徒刑或者拘役）与后果特别严重的加重档（三年以上七年以下有期徒刑）互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 四要件均成立 → 成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 两档选择：后果特别严重否定 → 基本档；后果特别严重成立 → 加重档；构成要件否定 → 两档均不成立。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 84 成立、85 否定。

## 待法学复核的问题

1. **主体**：“从事实验、保藏、携带、运输传染病菌种、毒种的人员”的范围。
2. **违反规定**：“国务院卫生行政部门的有关规定”的清单与适用范围。
3. **后果**：“后果严重”“后果特别严重”的认定标准。

## 范围与验证

- 模型证明的是第331条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseStrainSpreadCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseStrainSpreadCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
