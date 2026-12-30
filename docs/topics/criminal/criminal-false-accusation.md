# 诬告陷害：刑法第243条的构成、两档法定刑、从重与错告排除

[English](../../en/topics/criminal/criminal-false-accusation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseAccusationCrime.lean) · [映射分片](../../mapping/criminal/criminal-false-accusation.md)

《刑法》第243条规定：捏造事实诬告陷害他人，意图使他人受刑事追究，情节严重的，处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上十年以下有期徒刑。国家机关工作人员犯前款罪的，从重处罚。不是有意诬陷，而是错告，或者检举失实的，不适用前两款的规定。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“捏造事实”“诬告陷害”“意图使他人受刑事追究”“情节严重”“造成严重后果”“国家机关工作人员”“错告、检举失实”的认定，“从重处罚”的具体幅度，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第243条第1款（构成要件）**：捏造事实诬告陷害他人 ∧ 意图使他人受刑事追究 ∧ 情节严重 → 成立。
- **第243条第1款（两档）**：构成要件成立且未造成严重后果 → 三年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果 → 三年以上十年以下有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–120 个月。
- **第243条第2款（从重）**：国家机关工作人员 ∧ 犯前款罪 → 从重条件成立。
- **第243条第3款（排除）**：不是有意诬陷 ∧ 属于错告或者检举失实 → 不适用前两款。

## 算例与边界

- 捏造事实诬告陷害 + 意图使他人受刑事追究 + 情节严重 → 构成要件成立；任一要件否定 → 否定。
- 构成要件成立、无严重后果 → 基本档；造成严重后果 → 加重档；两档互斥。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 120 成立、121 否定。
- 国家机关工作人员 + 犯前款罪 → 从重条件成立；反之不成立。
- 不是有意诬陷 + 错告或检举失实 → 排除成立；反之不成立。

## 待法学复核的问题

1. **“捏造事实”“诬告陷害”“意图使他人受刑事追究”**：诬告的内容是否须为犯罪事实；如实告发但夸大其词的界限。
2. **第2款与第3款**：“国家机关工作人员”的范围；“有意诬陷”与“错告、检举失实”的界分与证明。
3. **“情节严重”“造成严重后果”**：标准；与诬告陷害相关联行为的界限。

## 范围与验证

- 模型证明的是第243条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseAccusationCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第243条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-false-accusation.json`](../../../data/semantic_coverage/criminal-false-accusation.json)。
