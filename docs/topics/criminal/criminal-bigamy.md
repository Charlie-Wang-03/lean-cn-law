# 重婚：刑法第258条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-bigamy.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/BigamyCrime.lean) · [映射分片](../../mapping/criminal/criminal-bigamy.md)

《刑法》第258条规定：有配偶而重婚的，或者明知他人有配偶而与之结婚的，处二年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“有配偶”“重婚”“明知”“他人有配偶”“结婚”的认定，重婚的民事法律后果（婚姻无效），自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第258条（构成要件）**：（有配偶 ∧ 重婚）∨（明知他人有配偶 ∧ 与之结婚）两种情形择一 → 构成要件成立。
- **第258条有期徒刑幅度**：二年以下为 6–24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 有配偶 + 重婚 → 成立；明知他人有配偶 + 与之结婚 → 成立；有配偶 + 明知 + 与之结婚 → 成立（第二情形）；有配偶否定而重婚成立、且明知/结婚均否定 → 否定；两情形要件均否定 → 否定；某一情形要件未定而另一情形否定 → 未定。
- 月数边界：5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **“有配偶”“重婚”**：事实重婚（以夫妻名义共同生活）与法律重婚的认定；婚姻关系存续的认定。
2. **“明知”“他人有配偶”**：明知的内容与认定；被害人告诉与自诉的衔接。
3. **民事后果**：重婚导致婚姻无效的民事规范衔接。

## 范围与验证

- 模型证明的是第258条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BigamyCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BigamyCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
