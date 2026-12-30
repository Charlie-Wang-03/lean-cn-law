# 打击报复证人：刑法第308条的构成、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-retaliating-against-witness.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean) · [映射分片](../../mapping/criminal/criminal-retaliating-against-witness.md)

《刑法》第308条规定：对证人进行打击报复的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。本专题分离构成要件、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“证人”“打击报复”“情节严重”的认定，自首立功、数罪并罚、拘役等主刑与宣告刑裁量。

## 模型核到的边界

- **第308条构成要件**：证人 ∧ 对证人进行打击报复 → 成立。
- **第308条两档**：构成要件成立且情节不严重 → 三年以下有期徒刑或者拘役；构成要件成立且情节严重 → 三年以上七年以下有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 证人 + 打击报复 → 成立；非证人 → 否定；未打击报复 → 否定。
- 构成要件成立、情节不严重 → 基本档；情节严重 → 加重档；两档互斥。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 84 成立、85 否定。

## 待法学复核的问题

1. **“证人”的范围**：刑事诉讼、民事诉讼、行政诉讼中的证人；鉴定人、翻译人员等是否属于。
2. **“打击报复”**：行为的样态与程度；是否包括对证人近亲属的打击报复。
3. **“情节严重”**的标准。

## 范围与验证

- 模型证明的是第308条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第308条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retaliating-against-witness.json`](../../../data/semantic_coverage/criminal-retaliating-against-witness.json)。
