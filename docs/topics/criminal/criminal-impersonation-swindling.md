# 招摇撞骗：刑法第279条的构成要件、两档法定刑与冒充人民警察从重

[English](../../en/topics/criminal/criminal-impersonation-swindling.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean) · [映射分片](../../mapping/criminal/criminal-impersonation-swindling.md)

《刑法》第279条规定：冒充国家机关工作人员招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。冒充人民警察招摇撞骗的，依照前款的规定从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“冒充国家机关工作人员”“招摇撞骗”“情节严重”“冒充人民警察”“从重处罚”的认定与裁量，诈骗罪（第266条）的竞合，自首立功、数罪并罚。

## 模型核到的边界

- **第279条第1款（构成要件）**：冒充国家机关工作人员 ∧ 招摇撞骗 → 构成要件成立。
- **第279条第1款两档法定刑**：构成要件成立且情节非严重 → 基本档；构成要件成立且情节严重 → 加重档；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–120 个月。
- **第279条第2款（冒充人民警察从重）**：冒充人民警察 ∧ 招摇撞骗 → 依照第1款的规定从重处罚。

## 算例与边界

- 冒充国家机关工作人员 + 招摇撞骗 → 成立；任一否定 → 否定；冒充未定而招摇撞骗成立 → 未定。
- 两档选择：情节否定 → 基本档；情节成立 → 加重档；构成要件否定 → 两档均不成立。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 120 成立、121 否定。
- 冒充人民警察 + 招摇撞骗 → 从重成立；任一否定 → 否定。

## 待法学复核的问题

1. **“冒充国家机关工作人员”**：国家机关工作人员的范围；“冒充”的认定（是否需使人误信）。
2. **“招摇撞骗”**：骗取的利益的认定；与诈骗罪（第266条）的竞合。
3. **第2款**：“冒充人民警察”的范围与从重幅度。

## 范围与验证

- 模型证明的是第279条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
