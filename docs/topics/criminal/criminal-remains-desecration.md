# 盗窃、侮辱、故意毁坏尸体、尸骨、骨灰：刑法第302条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-remains-desecration.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RemainsDesecrationCrime.lean) · [映射分片](../../mapping/criminal/criminal-remains-desecration.md)

《刑法》第302条规定：盗窃、侮辱、故意毁坏尸体、尸骨、骨灰的，处三年以下有期徒刑、拘役或者管制。本专题分离构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“尸体、尸骨、骨灰”“盗窃”“侮辱”“故意毁坏”的认定，自首立功、数罪并罚、拘役与管制、宣告刑裁量。

## 模型核到的边界

- **第302条构成要件**：盗窃 ∨ 侮辱 ∨ 故意毁坏（尸体、尸骨、骨灰）→ 成立。
- **第302条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。

## 算例与边界

- 三种行为任一成立 → 构成要件成立；三者均否定 → 否定；某一种未定而余者否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“尸体、尸骨、骨灰”的范围**：是否包括人工器官、胎盘等；与“尸骨、骨灰”的界定。
2. **行为**：“侮辱”“故意毁坏”的认定；盗窃、侮辱、故意毁坏的竞合。
3. **与关联犯罪**：与故意杀人罪、盗窃罪等的界分。

## 范围与验证

- 模型证明的是第302条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RemainsDesecrationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RemainsDesecrationCrime.lean --check-downstream`：生成 23 个候选（22 有效、1 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第302条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-remains-desecration.json`](../../../data/semantic_coverage/criminal-remains-desecration.json)。
