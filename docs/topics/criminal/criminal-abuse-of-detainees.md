# 虐待被监管人：刑法第248条的构成、两档法定刑与指使被监管人

[English](../../en/topics/criminal/criminal-abuse-of-detainees.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfDetaineesCrime.lean) · [映射分片](../../mapping/criminal/criminal-abuse-of-detainees.md)

《刑法》第248条规定：监狱、拘留所、看守所等监管机构的监管人员对被监管人进行殴打或者体罚虐待，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪从重处罚。监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“监管机构的监管人员”“被监管人”“殴打或者体罚虐待”“情节严重”“情节特别严重”“指使”的认定，转化条款（致人伤残、死亡依第234、232条定罪从重），自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第248条第1款（构成要件）**：监管人员 ∧ 对被监管人进行殴打或者体罚虐待 ∧ 情节严重 → 成立。
- **第248条第1款（两档）**：构成要件成立且情节非特别严重 → 三年以下有期徒刑或者拘役；构成要件成立且情节特别严重 → 三年以上十年以下有期徒刑；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–120 个月。
- **第248条第2款（指使被监管人）**：监管人员 ∧ 指使被监管人殴打或者体罚虐待其他被监管人 → 依前款处罚。

## 算例与边界

- 监管人员 + 殴打或者体罚虐待 + 情节严重 → 构成要件成立；任一要件否定 → 否定。
- 构成要件成立、情节非特别严重 → 基本档；情节特别严重 → 加重档；两档互斥。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 120 成立、121 否定。
- 监管人员 + 指使被监管人 → 第2款成立；非监管人员 → 不成立。

## 待法学复核的问题

1. **主体与对象**：“监管机构的监管人员”的范围（是否包括协管人员、辅警等）；“被监管人”的范围。
2. **行为与情节**：“殴打或者体罚虐待”“情节严重”“情节特别严重”的标准。
3. **转化条款与竞合**：“致人伤残、死亡”依照第234条、第232条定罪从重处罚的适用；第2款指使被监管人的认定。

## 范围与验证

- 模型证明的是第248条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfDetaineesCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfDetaineesCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第248条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abuse-of-detainees.json`](../../../data/semantic_coverage/criminal-abuse-of-detainees.json)。
