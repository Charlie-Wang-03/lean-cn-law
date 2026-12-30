# 妨害国境卫生检疫：刑法第332条的构成要件、有期徒刑幅度与单位犯罪

[English](../../en/topics/criminal/criminal-frontier-health-quarantine.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FrontierHealthQuarantineCrime.lean) · [映射分片](../../mapping/criminal/criminal-frontier-health-quarantine.md)

《刑法》第332条规定：违反国境卫生检疫规定，引起检疫传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役，并处或者单处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“违反国境卫生检疫规定”“检疫传染病”“传播”“传播严重危险”“单位”“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第332条第1款（构成要件）**：违反国境卫生检疫规定 ∧（引起检疫传染病传播 ∨ 有传播严重危险）→ 构成要件成立；有期徒刑 6–36 个月。
- **第332条第2款（单位犯罪）**：单位 ∧ 犯第1款罪 → 对单位判处罚金，并对直接责任人员依第1款的规定处罚。

## 算例与边界

- 第1款：违反规定 + 引起传播 → 成立；违反规定 + 有传播严重危险 → 成立；任一要件否定 → 否定；某一要件未定而另一成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 第2款：单位 + 犯第1款罪 → 成立；任一否定 → 否定。

## 待法学复核的问题

1. **“违反国境卫生检疫规定”**：国境卫生检疫法律法规的范围。
2. **“检疫传染病”“传播严重危险”**：检疫传染病的范围与传播严重危险的认定。
3. **第2款**：单位犯罪与直接责任人员的认定；罚金数额。

## 范围与验证

- 模型证明的是第332条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FrontierHealthQuarantineCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FrontierHealthQuarantineCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
