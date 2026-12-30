# 破坏广播电视设施、公用电信设施：刑法第124条的故意犯与过失犯两档

[English](../../en/topics/criminal/criminal-broadcasting-telecom-facilities.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/BroadcastingTelecomFacilityCrimes.lean) · [映射分片](../../mapping/criminal/criminal-broadcasting-telecom-facilities.md)

刑法第124条规定：破坏广播电视设施、公用电信设施，危害公共安全的，处三年以上七年以下有期徒刑；造成严重后果的，处七年以上有期徒刑。过失犯前款罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。本专题分离故意犯/过失犯的要件与四档有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十四条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）、`TransportOperationAccidentCrimes`（第131、132条）、`GunAndDangerousItemsPublicSafety`（第129、130条）分属不同条文，不重复。
- 未纳入：“广播电视设施”“公用电信设施”的范围，“破坏”“危害公共安全”“造成严重后果”“情节较轻”的认定，故意与过失的区分，与盗窃罪、故意毁坏财物罪等罪的竞合，自首立功、数罪并罚、拘役等主刑，以及宣告刑裁量。

## 模型核到的边界

- **第124条第1款构成要件**：破坏广播电视设施、公用电信设施 ∧ 危害公共安全 → 成立。
- **第124条第1款两档**：构成要件成立且未造成严重后果 → 三年以上七年以下；构成要件成立且造成严重后果 → 七年以上；两档互斥。
- **第124条第2款两档**：过失犯前款罪且非情节较轻 → 三年以上七年以下；过失犯前款罪且情节较轻 → 三年以下有期徒刑或者拘役；两档互斥。
- **有期徒刑幅度**：故意基本档 36–84 个月；故意加重档 84–180 个月；过失基本档 36–84 个月；过失较轻档 6–36 个月。

## 算例与边界

- 故意：破坏设施 + 危害公共安全 → 构成要件成立；未造成严重后果 → 基本档；造成严重后果 → 加重档；构成要件不成立 → 两档均不成立。
- 过失：过失犯前款罪 → 基本档；情节较轻 → 较轻档；两档互斥。
- 月数边界：故意基本档 35 否定、36 与 84 成立、85 否定；故意加重档 83 否定、84 与 180 成立、181 否定；过失基本档 35/36/84/85；过失较轻档 5 否定、6 与 36 成立、37 否定。

## 待法学复核的问题

1. **对象范围**：“广播电视设施”“公用电信设施”的范围；破坏行为是否要求物理性破坏。
2. **结果与情节**：“危害公共安全”“造成严重后果”“情节较轻”的认定标准。
3. **竞合**：与盗窃罪、故意毁坏财物罪等罪的界分与竞合；过失犯与重大责任事故类犯罪的界分。

## 范围与验证

- 模型证明的是第124条所写条件在给定事实输入下的逻辑后果；要件与结果的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BroadcastingTelecomFacilityCrimes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BroadcastingTelecomFacilityCrimes.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第124条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-broadcasting-telecom-facilities.json`](../../../data/semantic_coverage/criminal-broadcasting-telecom-facilities.json)。
