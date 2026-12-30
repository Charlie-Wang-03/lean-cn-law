# 组织、领导、参加恐怖组织：刑法第120条的角色三档与有期徒刑幅度

[English](../../en/topics/criminal/criminal-terrorist-organization.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TerroristOrganizationCrime.lean) · [映射分片](../../mapping/criminal/criminal-terrorist-organization.md)

《刑法》第120条（组织、领导、参加恐怖组织罪）按角色设三档法定刑：组织、领导恐怖活动组织的，处十年以上有期徒刑或者无期徒刑，并处没收财产；积极参加的，处三年以上十年以下有期徒刑，并处罚金；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。犯前款罪并实施杀人、爆炸、绑架等犯罪的，依照数罪并罚的规定处罚。本专题分离角色三档与三档有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `AssistingTerrorismCrime`（第120条之一）、`PreparingTerroristActivitiesCrime`（第120条之二）、`TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。
- 未纳入：“恐怖活动组织”“组织、领导”“积极参加”“其他参加”的认定，第二款数罪并罚，与第120条之一至之六等罪的竞合，附加刑（没收财产、罚金）与无期徒刑、拘役、管制、剥夺政治权利等主刑，自首立功与宣告刑裁量。

## 模型核到的边界

- **第120条三档（角色划分）**：组织、领导 → 十年以上有期徒刑或者无期徒刑；不属于组织、领导且积极参加 → 三年以上十年以下有期徒刑；不属于组织、领导、非积极参加且其他参加 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；三档互斥。
- **有期徒刑月数**：组织、领导者档 120–180 个月（无期徒刑不在本模型）；积极参加者档 36–120 个月；其他参加者档 6–36 个月。

## 算例与边界

- 组织、领导成立 → 一档（十年以上）；不属于组织、领导且积极参加 → 二档；不属于组织、领导、非积极参加且其他参加 → 三档；三者均不成立 → 三档均不成立。
- 组织、领导未定而积极参加成立 → 一档未定、二档未定；其他参加未定 → 三档未定。
- 三档不可同时成立。
- 月数边界：组织、领导者档 119 否定、120 与 180 成立、181 否定；积极参加者档 35 否定、36 与 120 成立、121 否定；其他参加者档 5 否定、6 与 36 成立、37 否定。

## 待法学复核的问题

1. **“恐怖活动组织”与“组织、领导”**：恐怖活动组织的认定；“组织、领导”与“积极参加”的界分。
2. **“积极参加”与“其他参加”**：区分的具体标准；“其他参加的”是否以参加为前提。
3. **数罪并罚与竞合**：第二款“犯前款罪并实施杀人、爆炸、绑架等犯罪的，依照数罪并罚的规定处罚”的适用；与第120条之一至之六的竞合。

## 范围与验证

- 模型证明的是第120条所写条件在给定事实输入下的逻辑后果；角色与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerroristOrganizationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerroristOrganizationCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-terrorist-organization.json`](../../../data/semantic_coverage/criminal-terrorist-organization.json)。
