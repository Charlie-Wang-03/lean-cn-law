## 《刑法》第一百三十一条、第一百三十二条：重大飞行事故罪与铁路运营安全事故罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百三十一条、第一百三十二条：航空人员违反规章制度致使发生重大飞行事故、铁路职工违反规章制度致使发生铁路运营安全事故的业务过失犯罪构成要件、加重结果与两档法定刑；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TransportOperationAccidentCrimes` · 命名空间 `CnLaw.Semantics.CriminalTransportOperationAccidents`。与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百三十一条前段（重大飞行事故罪的构成要件） | 航空人员违反规章制度 ∧ 致使发生重大飞行事故 ∧ 造成严重后果 → 构成要件成立；三要件之一不成立的不成立。 | `art131_major_flight_accident_elements_iff`, `art131_major_flight_accident_elements_negated_iff`, `art131_major_flight_accident_elements_edges` |
| 第一百三十一条后段（加重结果） | 造成飞机坠毁或者造成人员死亡，二者之一成立的，加重结果成立。 | `art131_aggravated_outcome_iff`, `art131_aggravated_outcome_negated_iff`, `art131_aggravated_outcome_edges` |
| 第一百三十一条（两档法定刑） | 构成要件成立且加重结果不成立 → 三年以下有期徒刑或者拘役；构成要件成立且加重结果成立 → 三年以上七年以下有期徒刑；两档互斥。 | `art131_penalty_tiers_iff`, `art131_penalty_tiers_negated_iff`, `art131_penalty_tiers_exclusive`, `art131_penalty_tiers_edges` |
| 第131条基本档有期徒刑幅度 | 三年以下有期徒刑为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art131_basic_fixed_term_bounds_iff`, `art131_basic_fixed_term_bounds_negated_iff`, `art131_basic_fixed_term_bounds_edges` |
| 第131条加重档有期徒刑幅度 | 三年以上七年以下有期徒刑为 36 至 84 个月（含本数）。 | `art131_aggravated_fixed_term_bounds_iff`, `art131_aggravated_fixed_term_bounds_negated_iff`, `art131_aggravated_fixed_term_bounds_edges` |
| 第一百三十二条前段（铁路运营安全事故罪的构成要件） | 铁路职工违反规章制度 ∧ 致使发生铁路运营安全事故 ∧ 造成严重后果 → 构成要件成立。 | `art132_railway_operation_accident_elements_iff`, `art132_railway_operation_accident_elements_negated_iff`, `art132_railway_operation_accident_elements_edges` |
| 第一百三十二条（两档法定刑） | 构成要件成立且未造成特别严重后果 → 三年以下有期徒刑或者拘役；构成要件成立且造成特别严重后果 → 三年以上七年以下有期徒刑；两档互斥。 | `art132_penalty_tiers_iff`, `art132_penalty_tiers_negated_iff`, `art132_penalty_tiers_exclusive`, `art132_penalty_tiers_edges` |
| 第132条基本档有期徒刑幅度 | 6 至 36 个月（含本数；拘役不在本模型）。 | `art132_basic_fixed_term_bounds_iff`, `art132_basic_fixed_term_bounds_negated_iff`, `art132_basic_fixed_term_bounds_edges` |
| 第132条加重档有期徒刑幅度 | 36 至 84 个月（含本数）。 | `art132_aggravated_fixed_term_bounds_iff`, `art132_aggravated_fixed_term_bounds_negated_iff`, `art132_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “航空人员”“铁路职工”的范围，“规章制度”的范围，“重大飞行事故”“铁路运营安全事故”“造成严重后果”“特别严重后果”的认定，因果关系与过失的证明，与重大责任事故罪、交通肇事罪（第133条）等罪的竞合，自首立功、数罪并罚、拘役等主刑，以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第131、132条同为业务过失犯罪，结构对称：违反规章制度 → 致使发生事故 → 造成严重后果（基本档），并各设一个加重结果（第131条为造成飞机坠毁或者人员死亡，第132条为特别严重后果）。第131条加重结果是两项并列（飞机坠毁 ∨ 人员死亡），第132条是单一开放要件。两档法定刑分量互斥。有期徒刑幅度以整月计（一年按 12 个月折算），依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TransportOperationAccidentCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TransportOperationAccidentCrimes.lean --check-downstream`（生成 24 个候选：22 有效、2 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第131条.md`、`第132条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-transport-operation-accidents.json`](../../../data/semantic_coverage/criminal-transport-operation-accidents.json)。
