# 妨害动植物防疫、检疫：刑法第337条的构成要件、有期徒刑幅度与单位犯罪

[English](../../en/topics/criminal/criminal-animal-plant-epidemic.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantEpidemicCrime.lean) · [映射分片](../../mapping/criminal/criminal-animal-plant-epidemic.md)

《刑法》第337条规定：违反有关动植物防疫、检疫的国家规定，引起重大动植物疫情的，或者有引起重大动植物疫情危险，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“违反有关动植物防疫、检疫的国家规定”“引起重大动植物疫情”“有引起重大动植物疫情危险”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第337条第1款（构成要件）**：违反有关动植物防疫、检疫的国家规定 ∧（引起重大动植物疫情 ∨（有引起重大动植物疫情危险 ∧ 情节严重））→ 构成要件成立；有期徒刑 6–36 个月。
- **第337条第2款（单位犯罪）**：单位 ∧ 犯第1款罪 → 对单位判处罚金，并对直接责任人员依第1款的规定处罚。

## 算例与边界

- 违反规定 + 引起重大动植物疫情 → 成立；违反规定 + 风险 + 情节严重 → 成立；违反规定 + 风险但情节不严重 → 否定；违反规定否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 第2款：单位 + 犯第1款罪 → 成立；任一否定 → 否定。

## 待法学复核的问题

1. **“违反有关动植物防疫、检疫的国家规定”**：相关法律、行政法规与规章的范围。
2. **“重大动植物疫情”“有引起重大动植物疫情危险”“情节严重”**：认定标准（含司法解释）。
3. **第2款**：单位犯罪与直接责任人员的认定；罚金数额。

## 范围与验证

- 模型证明的是第337条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantEpidemicCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantEpidemicCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
