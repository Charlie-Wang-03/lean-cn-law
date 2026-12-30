# 故意延误投递邮件：刑法第304条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-postal-delay.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PostalDelayCrime.lean) · [映射分片](../../mapping/criminal/criminal-postal-delay.md)

《刑法》第304条规定：邮政工作人员严重不负责任，故意延误投递邮件，致使公共财产、国家和人民利益遭受重大损失的，处二年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“邮政工作人员”“严重不负责任”“故意延误投递邮件”“致使公共财产、国家和人民利益遭受重大损失”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第304条（构成要件）**：邮政工作人员 ∧ 严重不负责任 ∧ 故意延误投递邮件 ∧ 致使公共财产、国家和人民利益遭受重大损失 → 构成要件成立。
- **第304条有期徒刑幅度**：二年以下为 6–24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 四要件均成立 → 构成要件成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **“邮政工作人员”**：主体范围（含邮政企业委托、代办人员等）。
2. **“严重不负责任”“故意延误投递邮件”**：认定标准与主观故意。
3. **“致使公共财产、国家和人民利益遭受重大损失”**：损失认定与因果关系。

## 范围与验证

- 模型证明的是第304条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalDelayCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalDelayCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
