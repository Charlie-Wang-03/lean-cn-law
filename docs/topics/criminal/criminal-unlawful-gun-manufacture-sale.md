# 违规制造、销售枪支：刑法第126条的构成要件与三档法定刑

[English](../../en/topics/criminal/criminal-unlawful-gun-manufacture-sale.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnlawfulGunManufactureAndSaleCrime.lean) · [映射分片](../../mapping/criminal/criminal-unlawful-gun-manufacture-sale.md)

刑法第126条规定：依法被指定、确定的枪支制造企业、销售企业，违反枪支管理规定，有法定三项行为之一的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员处三档法定刑：五年以下有期徒刑；情节严重的，五年以上十年以下有期徒刑；情节特别严重的，十年以上有期徒刑或者无期徒刑。本专题分离构成要件、三档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `GunAndDangerousItemsPublicSafety`（第129、130条）等同章条文分属不同条文，不重复。
- 未纳入：“依法被指定、确定的枪支制造企业、销售企业”的范围、三项行为的认定、“情节严重”“情节特别严重”的标准、单位罚金、与非法买卖枪支罪（第125条）等罪的竞合、自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第126条构成要件**：依法被指定、确定的枪支制造企业、销售企业 ∧ 违反枪支管理规定 ∧ 三项行为之一 → 成立。
- **第126条三档**：构成要件成立且情节严重、情节特别严重均不成立 → 五年以下；构成要件成立且情节严重 → 五年以上十年以下；构成要件成立且情节特别严重 → 十年以上或者无期；三档互斥。
- **有期徒刑月数**：基本档 6–60 个月；严重档 60–120 个月；特别严重档 120–180 个月。

## 算例与边界

- 主体适格 + 违反规定 + 行为一 → 构成要件成立；三项行为均否定 → 否定；行为未定而其余成立 → 未定。
- 构成要件成立、两情节均不成立 → 基本档；情节严重成立、特别严重不成立 → 严重档；特别严重成立 → 特别严重档（不假定“特别严重”以“严重”为前提）。
- 三档不可同时成立。
- 月数边界：基本档 5 否定、6 与 60 成立、61 否定；严重档 59 否定、60 与 120 成立、121 否定；特别严重档 119 否定、120 与 180 成立、181 否定。

## 待法学复核的问题

1. **主体与行为范围**：依法被指定、确定的枪支制造企业、销售企业的范围；三项行为（尤其第三项“在境内销售为出口制造的枪支”）的认定。
2. **情节标准**：“情节严重”“情节特别严重”的具体标准；二者是否具有层级关系（“特别严重”是否以“严重”成立为前提）。
3. **责任与竞合**：对单位判处罚金与对直接负责的主管人员和其他直接责任人员处罚的关系；与非法买卖枪支罪（第125条）等罪的竞合。

## 范围与验证

- 模型证明的是第126条所写条件在给定事实输入下的逻辑后果；要件与情节的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnlawfulGunManufactureAndSaleCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnlawfulGunManufactureAndSaleCrime.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第126条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json`](../../../data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json)。
