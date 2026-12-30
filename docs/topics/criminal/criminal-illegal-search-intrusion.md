# 非法搜查与非法侵入住宅：刑法第245条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-illegal-search-intrusion.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean) · [映射分片](../../mapping/criminal/criminal-illegal-search-intrusion.md)

《刑法》第245条规定：非法搜查他人身体、住宅，或者非法侵入他人住宅的，处三年以下有期徒刑或者拘役。司法工作人员滥用职权，犯前款罪的，从重处罚。本专题分离二行为构成要件、有期徒刑幅度与司法工作人员从重条件。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“非法搜查”“非法侵入”“住宅”的范围与“非法”的判断，“司法工作人员”“滥用职权”的认定，“从重处罚”的具体幅度，与关联行为的界限，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第245条第1款（构成要件，二行为择一）**：非法搜查他人身体、住宅 ∨ 非法侵入他人住宅 → 成立。
- **第245条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。
- **第245条第2款（从重条件）**：司法工作人员 ∧ 滥用职权 ∧ 犯前款罪 → 从重处罚条件成立。

## 算例与边界

- 非法搜查他人身体 → 构成要件成立；非法侵入他人住宅 → 成立；二者均否定 → 否定；二者之一未定而另一否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 司法工作人员 + 滥用职权 + 犯前款罪 → 从重条件成立；任一否定 → 不成立；滥用职权未定 → 未定。

## 待法学复核的问题

1. **“非法搜查”“非法侵入”**：有权机关依法搜查与“非法”的界限；“侵入”的方式（进入后拒不退出等是否属于）。
2. **“住宅”**：住宅的范围（出租屋、宿舍、经营场所等）。
3. **第二款“从重处罚”**：司法工作人员的范围；“滥用职权”的认定；“从重”的幅度与行使方式。

## 范围与验证

- 模型证明的是第245条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第245条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-search-intrusion.json`](../../../data/semantic_coverage/criminal-illegal-search-intrusion.json)。
