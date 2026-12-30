# 聚众淫乱：刑法第301条的构成要件、有期徒刑幅度与引诱未成年人从重

[English](../../en/topics/criminal/criminal-group-promiscuity.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean) · [映射分片](../../mapping/criminal/criminal-group-promiscuity.md)

《刑法》第301条规定：聚众进行淫乱活动的，对首要分子或者多次参加的，处五年以下有期徒刑、拘役或者管制。引诱未成年人参加聚众淫乱活动的，依照前款的规定从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“聚众进行淫乱活动”“首要分子”“多次参加”“引诱未成年人”“从重处罚”的认定与裁量，自首立功、数罪并罚。

## 模型核到的边界

- **第301条第1款（构成要件）**：聚众进行淫乱活动 ∧（首要分子 ∨ 多次参加）→ 构成要件成立。
- **第301条第1款有期徒刑幅度**：五年以下为 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。
- **第301条第2款（引诱未成年人从重）**：引诱未成年人 ∧ 参加聚众淫乱活动 → 依照第1款的规定从重处罚。

## 算例与边界

- 聚众活动 + 首要分子（多次参加否定）→ 成立；聚众活动 + 多次参加（首要分子否定）→ 成立；聚众活动否定 → 否定；两种身份均否定 → 否定；某一身份未定而另一否定 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。
- 第2款：引诱未成年人 + 参加聚众淫乱活动 → 从重成立；任一否定 → 否定。

## 待法学复核的问题

1. **“聚众进行淫乱活动”**：与组织卖淫罪、传播淫秽物品罪的界限。
2. **“首要分子”“多次参加”**：认定标准。
3. **第2款**：“引诱未成年人”“从重处罚”的认定与幅度。

## 范围与验证

- 模型证明的是第301条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
