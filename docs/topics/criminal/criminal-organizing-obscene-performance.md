# 组织淫秽表演：刑法第365条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-organizing-obscene-performance.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingObscenePerformanceCrime.lean) · [映射分片](../../mapping/criminal/criminal-organizing-obscene-performance.md)

《刑法》第365条规定：组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。本专题核验组织淫秽表演罪的构成要件、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“组织”“进行淫秽表演”“淫秽表演”“情节严重”的认定，拘役、管制、罚金数额，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **构成要件**：组织进行表演 ∧ 表演属于淫秽表演 → 组织淫秽表演罪构成要件成立；组织不成立或者表演不属于淫秽表演的不成立。
- **两档法定刑**：构成要件成立 ∧ 情节严重否定 → 三年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立 ∧ 情节严重 → 三年以上十年以下有期徒刑，并处罚金；两档互斥。
- **基本档有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。
- **情节严重档有期徒刑幅度**：三年以上十年以下为 36–120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。

## 算例与边界

- 构成要件：组织成立且表演属于淫秽表演 → 成立；组织否定 → 否定；表演不属于淫秽表演 → 否定；组织未定而表演属于淫秽表演 → 未定。
- 两档：〔构成要件成立、情节严重否定〕→ 基本档成立、情节严重档否定；〔构成要件成立、情节严重成立〕→ 情节严重档成立、基本档否定；〔构成要件否定、情节严重成立〕→ 两档均否定；〔构成要件成立、情节严重未定〕→ 两档均未定。
- 月数边界：基本档 5 否定 / 6 与 36 成立 / 37 否定；情节严重档 35 否定 / 36 与 120 成立 / 121 否定。

## 待法学复核的问题

1. **“淫秽表演”**：淫秽表演的认定标准（与刑法第367条淫秽物品范围的关系）。
2. **“组织”**：组织行为的范围与共同犯罪界分。
3. **“情节严重”**：司法解释的具体标准。

## 范围与验证

- 模型证明的是第365条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingObscenePerformanceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值；两档法定刑另证互斥（`*_exclusive`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingObscenePerformanceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第365条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organizing-obscene-performance.json`](../../../data/semantic_coverage/criminal-organizing-obscene-performance.json)。
