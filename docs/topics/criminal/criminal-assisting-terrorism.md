# 帮助恐怖活动：刑法第120条之一的构成要件与两档法定刑

[English](../../en/topics/criminal/criminal-assisting-terrorism.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AssistingTerrorismCrime.lean) · [映射分片](../../mapping/criminal/criminal-assisting-terrorism.md)

《刑法》第120条之一（帮助恐怖活动罪）规定：资助恐怖活动组织、实施恐怖活动的个人的，或者资助恐怖活动培训的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。为恐怖活动组织、实施恐怖活动或者恐怖活动培训招募、运送人员的，依照前款的规定处罚。本专题分离三行为构成要件、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。
- 未纳入：“资助”“恐怖活动组织”“实施恐怖活动的个人”“恐怖活动培训”“招募、运送人员”“情节严重”的认定，第三款单位犯罪，与第120条、第120条之二等罪的竞合，附加刑与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第120条之一构成要件（三行为择一）**：资助恐怖活动组织、实施恐怖活动的个人 ∨ 资助恐怖活动培训 ∨ 招募、运送人员 → 成立。
- **第120条之一两档**：构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重 → 五年以上有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–60 个月；加重档 60–180 个月。

## 算例与边界

- 三种行为任一成立 → 构成要件成立；三者均否定 → 否定；三者未定而余者成立 → 未定。
- 构成要件成立、情节不严重 → 基本档；情节严重 → 加重档；情节严重未定 → 两档均未定。
- 月数边界：基本档 5 否定、6 与 60 成立、61 否定；加重档 59 否定、60 与 180 成立、181 否定。

## 待法学复核的问题

1. **“资助”与对象**：“资助”的形式（财物、人力、信息等）；“恐怖活动组织”“实施恐怖活动的个人”“恐怖活动培训”的范围。
2. **第二款的适用**：招募、运送人员是否一律依照第一款处罚；与第120条组织、领导、参加恐怖组织罪、第120条之二准备实施恐怖活动罪的界限。
3. **单位犯罪**：第三款对单位判处罚金与对直接责任人员依照第一款处罚的关系。

## 范围与验证

- 模型证明的是第120条之一所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssistingTerrorismCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssistingTerrorismCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-assisting-terrorism.json`](../../../data/semantic_coverage/criminal-assisting-terrorism.json)。
