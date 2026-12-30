# 业务过失与两档法定刑：刑法第131条重大飞行事故罪、第132条铁路运营安全事故罪

[English](../../en/topics/criminal/criminal-transport-operation-accidents.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/TransportOperationAccidentCrimes.lean) · [映射分片](../../mapping/criminal/criminal-transport-operation-accidents.md)

刑法第131条（重大飞行事故罪）与第132条（铁路运营安全事故罪）同为业务过失犯罪：行为人违反规章制度，致使发生事故并造成严重后果，基本档为三年以下有期徒刑或者拘役，并各有一个加重结果（第131条为造成飞机坠毁或者人员死亡，第132条为特别严重后果）。本专题分离要件、加重结果、两档法定刑与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百三十一条、第一百三十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）分属不同条文，不重复。
- 未纳入：“航空人员”“铁路职工”“规章制度”的范围，“重大飞行事故”“铁路运营安全事故”“造成严重后果”“特别严重后果”的认定，因果关系与过失的证明，与重大责任事故罪、交通肇事罪等罪的竞合，自首立功、数罪并罚、拘役等主刑，以及宣告刑裁量。

## 模型核到的边界

- **第131条前段（重大飞行事故罪构成要件）**：航空人员违反规章制度 ∧ 致使发生重大飞行事故 ∧ 造成严重后果 → 成立。
- **第131条后段（加重结果）**：造成飞机坠毁或者造成人员死亡 → 加重结果成立。
- **第131条法定刑档**：构成要件成立且无加重结果 → 三年以下有期徒刑或者拘役；构成要件成立且加重结果成立 → 三年以上七年以下有期徒刑；两档互斥。
- **第132条前段（铁路运营安全事故罪构成要件）**：铁路职工违反规章制度 ∧ 致使发生铁路运营安全事故 ∧ 造成严重后果 → 成立。
- **第132条法定刑档**：构成要件成立且无特别严重后果 → 三年以下有期徒刑或者拘役；构成要件成立且特别严重后果成立 → 三年以上七年以下有期徒刑；两档互斥。
- **有期徒刑月数**：两条的基本档 6–36 个月、加重档 36–84 个月。

## 算例与边界

- 第131条：航空人员违反规章制度、发生重大飞行事故、造成严重后果 → 构成要件成立；三要件任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 第131条加重结果：飞机坠毁 ∨ 人员死亡；二者均否定 → 加重结果否定；二者均未定 → 未定。
- 第131条法定刑：构成要件成立且无加重 → 基本档；构成要件成立且加重结果成立 → 加重档；构成要件不成立 → 两档均不成立。
- 第132条：构成要件成立且特别严重后果不成立 → 基本档；特别严重后果成立 → 加重档；两档互斥。
- 月数边界：基本档 5 个月否定、6 与 36 个月成立、37 个月否定；加重档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **主体与规范范围**：“航空人员”“铁路职工”的范围；“规章制度”是否包括操作规程、行业规范等。
2. **事故与结果的认定**：“重大飞行事故”“铁路运营安全事故”的认定标准；“严重后果”“特别严重后果”的标准；因果关系与过失的证明。
3. **与其他罪名的竞合**：与重大责任事故罪（第134条）、交通肇事罪（第133条）等罪的界分与竞合。

## 范围与验证

- 模型证明的是第131、132条所写条件在给定事实输入下的逻辑后果；要件与结果的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TransportOperationAccidentCrimes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TransportOperationAccidentCrimes.lean --check-downstream`：生成 24 个候选（22 有效、2 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第131条.md`、`第132条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-transport-operation-accidents.json`](../../../data/semantic_coverage/criminal-transport-operation-accidents.json)。
