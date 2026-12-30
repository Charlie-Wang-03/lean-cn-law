# 利用极端主义破坏法律实施：刑法第120条之四的构成与三档法定刑

[English](../../en/topics/criminal/criminal-extremism-disrupting-law.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ExtremismDisruptingLawCrime.lean) · [映射分片](../../mapping/criminal/criminal-extremism-disrupting-law.md)

《刑法》第120条之四规定：利用极端主义煽动、胁迫群众破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。本专题分离构成要件、三档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之四；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）等条文分属不同条文，不重复。
- 未纳入：“极端主义”“煽动、胁迫群众”“国家法律确立的婚姻、司法、教育、社会管理等制度”“情节严重”“情节特别严重”的认定，与第120条、第120条之三等罪的竞合，附加刑（罚金、没收财产）与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第120条之四构成要件**：利用极端主义煽动、胁迫群众 ∧ 破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施 → 成立。
- **第120条之四三档**：构成要件成立且两情节均不成立 → 三年以下；构成要件成立且情节严重 → 三年以上七年以下；构成要件成立且情节特别严重 → 七年以上；三档互斥。
- **有期徒刑月数**：基本档 6–36 个月；严重档 36–84 个月；特别严重档 84–180 个月。

## 算例与边界

- 利用极端主义煽动、胁迫群众 + 破坏制度实施 → 构成要件成立；某一要件否定 → 否定；某一要件未定而另一成立 → 未定。
- 构成要件成立、两情节均不成立 → 基本档；情节严重成立、特别严重不成立 → 严重档；特别严重成立 → 特别严重档（不假定“特别严重”以“严重”为前提）。
- 三档不可同时成立。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；严重档 35 否定、36 与 84 成立、85 否定；特别严重档 83 否定、84 与 180 成立、181 否定。

## 待法学复核的问题

1. **“极端主义”与“煽动、胁迫群众”的界定**：与宗教活动、民族习惯的边界；“群众”的范围。
2. **“国家法律确立的婚姻、司法、教育、社会管理等制度”的范围**：“等”是否开放；“破坏……实施”的认定。
3. **情节标准与竞合**：“情节严重”“情节特别严重”的具体标准及是否具有层级关系；与第120条、第120条之三等罪的竞合。

## 范围与验证

- 模型证明的是第120条之四所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExtremismDisruptingLawCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExtremismDisruptingLawCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之四.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-extremism-disrupting-law.json`](../../../data/semantic_coverage/criminal-extremism-disrupting-law.json)。
