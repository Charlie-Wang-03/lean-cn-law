# 准备实施恐怖活动：刑法第120条之二的四行为构成与两档法定刑

[English](../../en/topics/criminal/criminal-preparing-terrorist-activities.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PreparingTerroristActivitiesCrime.lean) · [映射分片](../../mapping/criminal/criminal-preparing-terrorist-activities.md)

《刑法》第120条之二（准备实施恐怖活动罪）列出四项行为：为实施恐怖活动准备凶器、危险物品或者其他工具；组织或者积极参加恐怖活动培训；为实施恐怖活动与境外恐怖活动组织或者人员联络；为实施恐怖活动进行策划或者其他准备。有四项行为之一的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。本专题分离四行为构成要件、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之二；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `AssistingTerrorismCrime`（第120条之一）、`TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。
- 未纳入：“为实施恐怖活动”“凶器、危险物品或者其他工具”“恐怖活动培训”“境外恐怖活动组织或者人员”“策划或者其他准备”“情节严重”的认定，第二款择一重处理，与第120条、第120条之一等罪的竞合，附加刑与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第120条之二构成要件（四行为择一）**：准备凶器危险物品或其他工具 ∨ 组织或积极参加恐怖活动培训 ∨ 与境外恐怖活动组织或人员联络 ∨ 进行策划或其他准备 → 成立。
- **第120条之二两档**：构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重 → 五年以上有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–60 个月；加重档 60–180 个月。

## 算例与边界

- 四项行为任一成立 → 构成要件成立；四项均否定 → 否定；四项未定而余者成立 → 未定。
- 构成要件成立、情节不严重 → 基本档；情节严重 → 加重档；情节严重未定 → 两档均未定。
- 月数边界：基本档 5 否定、6 与 60 成立、61 否定；加重档 59 否定、60 与 180 成立、181 否定。

## 待法学复核的问题

1. **四项行为的认定**：“准备凶器、危险物品或者其他工具”“策划或者其他准备”的边界；“积极参加恐怖活动培训”的程度标准。
2. **“境外恐怖活动组织或者人员”**：境外的界定；“联络”的形式。
3. **竞合与择一重**：第二款“同时构成其他犯罪的，依照处罚较重的规定定罪处罚”与第120条、第120条之一等罪的竞合处理。

## 范围与验证

- 模型证明的是第120条之二所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreparingTerroristActivitiesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreparingTerroristActivitiesCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之二.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-preparing-terrorist-activities.json`](../../../data/semantic_coverage/criminal-preparing-terrorist-activities.json)。
