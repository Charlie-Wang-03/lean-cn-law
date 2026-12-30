# 私自开拆、隐匿、毁弃邮件、电报：刑法第253条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-postal-mail-offence.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PostalMailOffenceCrime.lean) · [映射分片](../../mapping/criminal/criminal-postal-mail-offence.md)

《刑法》第253条规定：邮政工作人员私自开拆或者隐匿、毁弃邮件、电报的，处二年以下有期徒刑或者拘役。犯前款罪而窃取财物的，依照本法第二百六十四条的规定定罪从重处罚。本专题分离构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“邮政工作人员”“私自开拆”“隐匿、毁弃”“邮件、电报”的认定，第二款转化条款，自首立功、数罪并罚、拘役等主刑与宣告刑裁量。

## 模型核到的边界

- **第253条构成要件**：邮政工作人员 ∧ 私自开拆或者隐匿、毁弃邮件、电报 → 成立。
- **第253条有期徒刑幅度**：二年以下为 6–24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。

## 算例与边界

- 邮政工作人员 + 私自开拆/隐匿毁弃邮件 → 成立；非邮政工作人员 → 否定；行为否定 → 否定；行为未定 → 未定。
- 月数边界：5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **主体**：“邮政工作人员”的范围（是否包括委托代办人员等）。
2. **行为与对象**：“私自开拆”“隐匿、毁弃”的认定；“邮件、电报”的范围。
3. **转化条款**：第二款“窃取财物依照第264条定罪从重处罚”的适用与竞合。

## 范围与验证

- 模型证明的是第253条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalMailOffenceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalMailOffenceCrime.lean --check-downstream`：生成 19 个候选（19 有效、0 无效），拦截 19/19，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第253条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-postal-mail-offence.json`](../../../data/semantic_coverage/criminal-postal-mail-offence.json)。
