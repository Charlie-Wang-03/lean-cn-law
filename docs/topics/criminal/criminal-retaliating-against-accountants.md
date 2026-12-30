# 打击报复会计、统计人员：刑法第255条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-retaliating-against-accountants.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstAccountantsCrime.lean) · [映射分片](../../mapping/criminal/criminal-retaliating-against-accountants.md)

《刑法》第255条规定：公司、企业、事业单位、机关、团体的领导人，对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复，情节恶劣的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“公司、企业、事业单位、机关、团体的领导人”“会计、统计人员”“打击报复”“情节恶劣”的认定，自首立功、数罪并罚、拘役等主刑与宣告刑裁量。

## 模型核到的边界

- **第255条构成要件**：单位领导人 ∧ 对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复 ∧ 情节恶劣 → 成立。
- **第255条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 单位领导人 + 打击报复 + 情节恶劣 → 成立；任一要件否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **主体**：“公司、企业、事业单位、机关、团体的领导人”的范围。
2. **对象与行为**：“会计、统计人员”的范围；“依法履行职责、抵制违反会计法、统计法行为”与“打击报复”的认定。
3. **“情节恶劣”**的标准。

## 范围与验证

- 模型证明的是第255条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstAccountantsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstAccountantsCrime.lean --check-downstream`：生成 23 个候选（22 有效、1 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第255条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retaliating-against-accountants.json`](../../../data/semantic_coverage/criminal-retaliating-against-accountants.json)。
