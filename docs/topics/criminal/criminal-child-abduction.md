# 拐骗儿童：刑法第262条的构成要件、年龄上界与有期徒刑幅度

[English](../../en/topics/criminal/criminal-child-abduction.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean) · [映射分片](../../mapping/criminal/criminal-child-abduction.md)

《刑法》第262条规定：拐骗不满十四周岁的未成年人，脱离家庭或者监护人的，处五年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“拐骗”“脱离家庭或者监护人”的认定，周岁计算，被拐骗儿童的后续情形，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第262条（构成要件）**：被害人不满十四周岁 ∧ 拐骗 ∧ 脱离家庭或者监护人 → 构成要件成立。
- **第262条“不满十四周岁”的年龄上界**：周岁年龄 < 14 成立（13 周岁及以下）；14 周岁及以上不成立。
- **第262条有期徒刑幅度**：五年以下为 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 不满十四周岁 + 拐骗 + 脱离家庭或者监护人 → 成立；三者任一否定 → 否定；年龄未定而其他成立 → 未定。
- 年龄边界：0 与 13 周岁成立、14 与 18 周岁否定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“拐骗”与“脱离家庭或者监护人”**：拐骗是否包含欺骗、利诱等方法；脱离家庭或者监护人的认定。
2. **年龄**：周岁计算与生日当日的认定。
3. **竞合**：与拐卖妇女儿童罪（第240条）、绑架罪（第239条）等衔接。

## 范围与验证

- 模型证明的是第262条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
