# 侮辱与诽谤：刑法第246条的构成要件、告诉才处理与网络证据协助

[English](../../en/topics/criminal/criminal-insult-defamation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsultAndDefamationCrime.lean) · [映射分片](../../mapping/criminal/criminal-insult-defamation.md)

《刑法》第246条规定：以暴力或者其他方法公然侮辱他人或者捏造事实诽谤他人，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。前款罪，告诉的才处理，但是严重危害社会秩序和国家利益的除外。通过信息网络实施第一款规定的行为，被害人向人民法院告诉，但提供证据确有困难的，人民法院可以要求公安机关提供协助。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“公然侮辱”“捏造事实诽谤”“情节严重”“严重危害社会秩序和国家利益”“提供证据确有困难”的认定，自诉与公诉的衔接，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第246条第1款（构成要件）**：（公然侮辱他人 ∨ 捏造事实诽谤他人）∧ 情节严重 → 成立。
- **第246条有期徒刑幅度**：三年以下为 6–36 个月；拘役、管制、剥夺政治权利不在本模型。
- **第246条第2款（告诉才处理）**：严重危害社会秩序和国家利益不成立 → 告诉才处理成立；例外成立 → 告诉才处理不成立。
- **第246条第3款（网络证据协助）**：通过信息网络实施第一款行为 ∧ 被害人已告诉但提供证据确有困难 → 法院可以要求公安机关协助。

## 算例与边界

- 公然侮辱 + 情节严重 → 成立；捏造事实诽谤 + 情节严重 → 成立；二者均否定 → 否定；情节严重否定 → 否定；某一行为未定而另一否定 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 严重危害社会秩序和国家利益否定 → 告诉才处理成立；成立 → 不成立（按公诉处理）；未定 → 未定。
- 通过信息网络 + 提供证据确有困难 → 证据协助条件成立；任一否定 → 不成立。

## 待法学复核的问题

1. **“公然侮辱”“捏造事实诽谤”**：公然性的认定；单位、法人能否成为侮辱、诽谤的对象；“网络暴力”相关司法解释的衔接。
2. **“情节严重”**：浏览、转发数量等量化标准；司法解释的适用。
3. **第2款与第3款**：“严重危害社会秩序和国家利益”的范围；自诉转公诉的衔接；网络证据协助的具体程序。

## 范围与验证

- 模型证明的是第246条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultAndDefamationCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第246条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-insult-defamation.json`](../../../data/semantic_coverage/criminal-insult-defamation.json)。
