## 《刑法》第三百三十四条：非法采集、供应血液、制作、供应血液制品罪与采集、供应血液、制作、供应血液制品事故罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十四条第一款：非法采集、供应血液或者制作、供应血液制品，不符合国家规定的标准，足以危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；对人体健康造成严重危害的，处五年以上十年以下有期徒刑，并处罚金；造成特别严重后果的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。第二款：经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门，不依照规定进行检测或者违背其他操作规定，造成危害他人身体健康后果的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.BloodCollectionAndSupplyCrimes` · 命名空间 `CnLaw.Semantics.CriminalBloodCollectionAndSupply`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百三十四条第1款（构成要件） | （非法采集血液 ∨ 非法供应血液 ∨ 非法制作血液制品 ∨ 非法供应血液制品）∧ 不符合国家规定的标准 ∧ 足以危害人体健康 → 构成要件成立。 | `art334_1_elements_iff`, `art334_1_elements_negated_iff`, `art334_1_elements_edges` |
| 第1款（三档法定刑） | 构成要件成立 ∧ 严重危害否定 ∧ 特别严重后果否定 → 基本档（五年以下有期徒刑或者拘役，并处罚金）；构成要件成立 ∧ 严重危害 ∧ 特别严重后果否定 → 严重危害档（五年以上十年以下有期徒刑，并处罚金）；构成要件成立 ∧ 特别严重后果 → 特别严重后果档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；三档两两互斥。 | `art334_1_penalty_tiers_iff`, `art334_1_penalty_tiers_negated_iff`, `art334_1_penalty_tiers_exclusive`, `art334_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役与罚金不在本模型。 | `art334_1_basic_fixed_term_bounds_iff`, `art334_1_basic_fixed_term_bounds_negated_iff`, `art334_1_basic_fixed_term_bounds_edges` |
| 第1款严重危害档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art334_1_serious_fixed_term_bounds_iff`, `art334_1_serious_fixed_term_bounds_negated_iff`, `art334_1_serious_fixed_term_bounds_edges` |
| 第1款特别严重后果档有期徒刑幅度 | 十年以上有期徒刑为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产不在本模型。 | `art334_1_especially_serious_fixed_term_bounds_iff`, `art334_1_especially_serious_fixed_term_bounds_negated_iff`, `art334_1_especially_serious_fixed_term_bounds_edges` |
| 第三百三十四条第2款（构成要件） | 经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门 ∧（不依照规定进行检测 ∨ 违背其他操作规定）∧ 造成危害他人身体健康后果 → 构成要件成立。 | `art334_2_elements_iff`, `art334_2_elements_negated_iff`, `art334_2_elements_edges` |
| 第2款直接责任人员有期徒刑幅度 | 直接负责的主管人员和其他直接责任人员五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役与对单位判处的罚金不在本模型。 | `art334_2_personnel_fixed_term_bounds_iff`, `art334_2_personnel_fixed_term_bounds_negated_iff`, `art334_2_personnel_fixed_term_bounds_edges` |

**未纳入本模块。** “非法”“采集、供应、制作”“血液制品”“不符合国家规定的标准”“足以危害人体健康”“对人体健康造成严重危害”“造成特别严重后果”“经国家主管部门批准的部门”“不依照规定进行检测”“违背其他操作规定”“造成危害他人身体健康后果”“直接负责的主管人员和其他直接责任人员”的认定，拘役、无期徒刑、对单位判处的罚金、罚金与没收财产等附加刑，以及宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第334条第1款构成要件为“（非法采集血液 ∨ 非法供应血液 ∨ 非法制作血液制品 ∨ 非法供应血液制品）∧ 不符合国家规定的标准 ∧ 足以危害人体健康”；三档法定刑按特别严重后果 → 严重危害 → 基本档排他划分（法条以递进情节列举三档，本模型按从重情形优先确定档位）；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180 个月）；第2款构成要件为“经批准部门 ∧（不依照规定进行检测 ∨ 违背其他操作规定）∧ 造成危害他人身体健康后果”，责任人员有期徒刑幅度为 6–60 个月，对单位判处罚金不在本模型。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BloodCollectionAndSupplyCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BloodCollectionAndSupplyCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第334条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-blood-collection-and-supply.json`](../../../data/semantic_coverage/criminal-blood-collection-and-supply.json)。
