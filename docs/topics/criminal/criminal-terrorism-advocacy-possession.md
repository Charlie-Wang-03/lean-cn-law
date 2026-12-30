# 宣扬恐怖主义、极端主义等三项关联犯罪：刑法第120条之三、之五、之六的构成与法定刑

[English](../../en/topics/criminal/criminal-terrorism-advocacy-possession.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TerrorismAdvocacyAndPossessionCrimes.lean) · [映射分片](../../mapping/criminal/criminal-terrorism-advocacy-possession.md)

《刑法》第120条之三（宣扬恐怖主义、极端主义、煽动实施恐怖活动罪）、第120条之五（强制穿戴宣扬恐怖主义、极端主义服饰、标志罪）、第120条之六（非法持有宣扬恐怖主义、极端主义物品罪）是恐怖主义、极端主义关联犯罪的三个条文。本专题分离三条的构成要件、法定刑档与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之三、第一百二十条之五、第一百二十条之六；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文（第121–126、129–132条）分属不同条文，不重复。
- 未纳入：“恐怖主义、极端主义”“宣扬”“煽动”“公共场所”“服饰、标志”“明知”“情节严重”的认定，与第120条（组织、领导、参加恐怖组织罪）等罪的竞合，自首立功、数罪并罚、附加刑（罚金、剥夺政治权利、没收财产）与拘役、管制等主刑，以及宣告刑裁量。

## 模型核到的边界

- **第120条之三（构成要件，三行为择一）**：制作、散发宣扬物品 ∨ 讲授、发布信息宣扬 ∨ 煽动实施恐怖活动 → 成立。
- **第120条之三（两档）**：构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重 → 五年以上有期徒刑；两档互斥。
- **第120条之五**：以暴力、胁迫等方式强制他人 ∧ 在公共场所 ∧ 穿着、佩戴宣扬恐怖主义、极端主义服饰、标志 → 成立；三年以下。
- **第120条之六**：明知宣扬恐怖主义、极端主义物品 ∧ 非法持有 ∧ 情节严重 → 成立；三年以下。
- **有期徒刑月数**：第120条之三基本档 6–60 个月、加重档 60–180 个月；第120条之五、之六各 6–36 个月。

## 算例与边界

- 第120条之三：三种行为任一成立 → 构成要件成立；三者均否定 → 否定；三者均未定而其余成立 → 未定；无严重情节 → 基本档；情节严重 → 加重档。
- 第120条之五：三要件并存 → 成立；在公共场所要件否定 → 否定。
- 第120条之六：三要件并存 → 成立；明知否定 → 否定；情节严重未定 → 未定。
- 月数边界：第120条之三基本档 5 否定、6 与 60 成立、61 否定；加重档 59 否定、60 与 180 成立、181 否定；第120条之五、之六 5 否定、6 与 36 成立、37 否定。

## 待法学复核的问题

1. **“恐怖主义、极端主义”“宣扬”“煽动”的界定**：与学术讨论、宗教表达、新闻报道等言论的边界；"制作、散发"与"讲授、发布信息"的交叉。
2. **“公共场所”“服饰、标志”“明知”的认定**：强制穿戴的"他人"范围；非法持有型犯罪的“明知”证明与推定。
3. **竞合与附加刑**：与第120条组织、领导、参加恐怖组织罪的竞合；罚金、剥夺政治权利、没收财产等附加刑的适用。

## 范围与验证

- 模型证明的是第120条之三、之五、之六所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerrorismAdvocacyAndPossessionCrimes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerrorismAdvocacyAndPossessionCrimes.lean --check-downstream`：生成 24 个候选（21 有效、3 无效），拦截 21/21，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之三.md`、`第120条之五.md`、`第120条之六.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-terrorism-advocacy-possession.json`](../../../data/semantic_coverage/criminal-terrorism-advocacy-possession.json)。
