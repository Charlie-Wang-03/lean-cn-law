# 非法处置查封、扣押、冻结的财产：刑法第314条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-disposing-sealed-property.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisposingSealedPropertyCrime.lean) · [映射分片](../../mapping/criminal/criminal-disposing-sealed-property.md)

《刑法》第314条规定：隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，情节严重的，处三年以下有期徒刑、拘役或者罚金。本专题分离构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“司法机关”“查封、扣押、冻结”“隐藏、转移、变卖、故意毁损”“情节严重”的认定，自首立功、数罪并罚、拘役与罚金、宣告刑裁量。

## 模型核到的边界

- **第314条构成要件**：隐藏、转移、变卖、故意毁损行为 ∧ 已被司法机关查封、扣押、冻结的财产 ∧ 情节严重 → 成立。
- **第314条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。

## 算例与边界

- 三要件并存 → 成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“司法机关”“查封、扣押、冻结”**：查封、扣押、冻结的范围与程序；是否包括行政、监察机关的查封。
2. **行为**：“隐藏、转移、变卖、故意毁损”的认定；“故意”的证明。
3. **“情节严重”**的标准。

## 范围与验证

- 模型证明的是第314条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisposingSealedPropertyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisposingSealedPropertyCrime.lean --check-downstream`：生成 23 个候选（22 有效、1 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第314条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-disposing-sealed-property.json`](../../../data/semantic_coverage/criminal-disposing-sealed-property.json)。
