## 《刑法》第一百二十四条：破坏广播电视设施、公用电信设施罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十四条：破坏广播电视设施、公用电信设施，危害公共安全的故意犯（基本档与造成严重后果的加重档）与过失犯（基本档与情节较轻档）；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.BroadcastingTelecomFacilityCrimes` · 命名空间 `CnLaw.Semantics.CriminalBroadcastingTelecomFacilities`。与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）、`TransportOperationAccidentCrimes`（第131、132条）、`GunAndDangerousItemsPublicSafety`（第129、130条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十四条第一款（故意犯构成要件） | 破坏广播电视设施、公用电信设施 ∧ 危害公共安全 → 构成要件成立。 | `art124_destroys_broadcast_telecom_elems_iff`, `art124_destroys_broadcast_telecom_elems_negated_iff`, `art124_destroys_broadcast_telecom_elems_edges` |
| 第一百二十四条第一款（故意犯两档） | 构成要件成立且未造成严重后果 → 三年以上七年以下有期徒刑；构成要件成立且造成严重后果 → 七年以上有期徒刑；两档互斥。 | `art124_intentional_penalty_tiers_iff`, `art124_intentional_penalty_tiers_negated_iff`, `art124_intentional_penalty_tiers_exclusive`, `art124_intentional_penalty_tiers_edges` |
| 第一百二十四条第二款（过失犯两档） | 过失犯前款罪且非情节较轻 → 三年以上七年以下有期徒刑；过失犯前款罪且情节较轻 → 三年以下有期徒刑或者拘役；两档互斥。 | `art124_negligent_penalty_tiers_iff`, `art124_negligent_penalty_tiers_negated_iff`, `art124_negligent_penalty_tiers_exclusive`, `art124_negligent_penalty_tiers_edges` |
| 故意犯基本档有期徒刑幅度 | 36 至 84 个月（含本数）。 | `art124_intentional_basic_fixed_term_bounds_iff`, `art124_intentional_basic_fixed_term_bounds_negated_iff`, `art124_intentional_basic_fixed_term_bounds_edges` |
| 故意犯加重档有期徒刑幅度 | 84 至 180 个月（第45条十五年上限）。 | `art124_intentional_aggravated_fixed_term_bounds_iff`, `art124_intentional_aggravated_fixed_term_bounds_negated_iff`, `art124_intentional_aggravated_fixed_term_bounds_edges` |
| 过失犯基本档有期徒刑幅度 | 36 至 84 个月（含本数）。 | `art124_negligent_basic_fixed_term_bounds_iff`, `art124_negligent_basic_fixed_term_bounds_negated_iff`, `art124_negligent_basic_fixed_term_bounds_edges` |
| 过失犯情节较轻档有期徒刑幅度 | 6 至 36 个月（第45条六个月下限；拘役不在本模型）。 | `art124_negligent_lesser_fixed_term_bounds_iff`, `art124_negligent_lesser_fixed_term_bounds_negated_iff`, `art124_negligent_lesser_fixed_term_bounds_edges` |

**未纳入本模块。** “广播电视设施”“公用电信设施”的范围，“破坏”“危害公共安全”“造成严重后果”“情节较轻”的认定，故意与过失的区分，与破坏广播电视设施、公用电信设施罪的关联犯罪及盗窃罪、故意毁坏财物罪的竞合，自首立功、数罪并罚、拘役等主刑，以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第124条第一款为故意犯（两类对象并列于同一“破坏……危害公共安全”构成），设基本档（三年以上七年以下）与加重档（七年以上，以“造成严重后果”为条件）；第二款为过失犯，设基本档（三年以上七年以下）与情节较轻档（三年以下或者拘役）。两档法定刑分量各自互斥。有期徒刑月数依第45条与第99条核定：故意基本档 36–84、故意加重档 84–180、过失基本档 36–84、过失较轻档 6–36。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BroadcastingTelecomFacilityCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BroadcastingTelecomFacilityCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第124条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-broadcasting-telecom-facilities.json`](../../../data/semantic_coverage/criminal-broadcasting-telecom-facilities.json)。
