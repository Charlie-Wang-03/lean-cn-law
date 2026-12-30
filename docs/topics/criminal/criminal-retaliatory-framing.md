# 报复陷害：刑法第254条的构成、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-retaliatory-framing.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean) · [映射分片](../../mapping/criminal/criminal-retaliatory-framing.md)

《刑法》第254条规定：国家机关工作人员滥用职权、假公济私，对控告人、申诉人、批评人、举报人实行报复陷害的，处二年以下有期徒刑或者拘役；情节严重的，处二年以上七年以下有期徒刑。本专题分离构成要件、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“滥用职权、假公济私”“控告人、申诉人、批评人、举报人”“报复陷害”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第254条构成要件**：国家机关工作人员 ∧ 滥用职权、假公济私 ∧ 对控告人、申诉人、批评人、举报人实行报复陷害 → 成立。
- **第254条两档**：构成要件成立且情节不严重 → 二年以下有期徒刑或者拘役；构成要件成立且情节严重 → 二年以上七年以下有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–24 个月；加重档 24–84 个月。

## 算例与边界

- 国家机关工作人员 + 滥用职权、假公济私 + 报复陷害 → 构成要件成立；任一要件否定 → 否定。
- 构成要件成立、情节不严重 → 基本档；情节严重 → 加重档；两档互斥。
- 月数边界：基本档 5 否定、6 与 24 成立、25 否定；加重档 23 否定、24 与 84 成立、85 否定。

## 待法学复核的问题

1. **主体与行为**：“国家机关工作人员”的范围；“滥用职权、假公济私”与“报复陷害”的认定。
2. **对象**：“控告人、申诉人、批评人、举报人”的范围（是否包括其近亲属等）。
3. **“情节严重”**的标准与从重情节。

## 范围与验证

- 模型证明的是第254条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第254条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retaliatory-framing.json`](../../../data/semantic_coverage/criminal-retaliatory-framing.json)。
