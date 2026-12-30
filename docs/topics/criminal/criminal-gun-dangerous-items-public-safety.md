# 丢失枪支不报与非法携带危险物品危及公共安全：刑法第129条、第130条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-gun-dangerous-items-public-safety.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/GunAndDangerousItemsPublicSafety.lean) · [映射分片](../../mapping/criminal/criminal-gun-dangerous-items-public-safety.md)

刑法第129条（丢失枪支不报罪）以“依法配备公务用枪的人员，丢失枪支不及时报告，造成严重后果”为要件；第130条（非法携带枪支、弹药、管制刀具、危险物品危及公共安全罪）以“非法携带法定危险物品，进入公共场所或者公共交通工具，危及公共安全，情节严重”为要件。两条均为三年以下有期徒刑或者拘役（第130条另有管制）。本专题分离要件并核对有期徒刑月数边界。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十九条、第一百三十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）、`TransportOperationAccidentCrimes`（第131、132条）分属不同条文，不重复。
- 未纳入：“依法配备公务用枪的人员”的范围、“丢失枪支”“不及时报告”“造成严重后果”的认定、“管制刀具”与其他危险物品的外延、“公共场所”“公共交通工具”的范围及“情节严重”的标准、与非法持有枪支罪（第128条）等罪的竞合、自首立功、数罪并罚、拘役与管制等主刑，以及宣告刑裁量。

## 模型核到的边界

- **第129条构成要件**：依法配备公务用枪的人员 ∧ 丢失枪支 ∧ 不及时报告 ∧ 造成严重后果 → 成立。
- **第130条构成要件**：非法携带法定危险物品 ∧（进入公共场所 ∨ 进入公共交通工具）∧ 危及公共安全 ∧ 情节严重 → 成立。
- **有期徒刑幅度**：两条的“三年以下有期徒刑”均为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。

## 算例与边界

- 第129条：四要件均成立 → 成立；其中任一否定 → 否定；不及时报告未定而其余成立 → 未定。
- 第130条：非法携带 + 进入公共场所 + 危及公共安全 + 情节严重 → 成立；进入公共场所与公共交通工具二者均否定 → 否定；仅未定 → 未定；情节严重否定 → 否定。
- 月数边界：两条均为 5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **主体与物品范围**：“依法配备公务用枪的人员”的范围；“管制刀具”“其他危险物品”的外延。
2. **要件认定**：“丢失枪支”“不及时报告”“造成严重后果”的认定；“公共场所”“公共交通工具”的范围与“情节严重”的标准。
3. **竞合**：与非法持有、私藏枪支弹药罪（第128条）、非法携带枪支弹药管制刀具危险物品危及公共安全罪与其他公共安全犯罪的界分。

## 范围与验证

- 模型证明的是第129、130条所写条件在给定事实输入下的逻辑后果；要件与结果的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GunAndDangerousItemsPublicSafety`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GunAndDangerousItemsPublicSafety.lean --check-downstream`：生成 24 个候选（21 有效、3 无效），拦截 21/21，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第129条.md`、`第130条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json`](../../../data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json)。
