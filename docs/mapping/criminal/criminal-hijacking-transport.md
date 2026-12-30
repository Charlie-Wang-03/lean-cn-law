## 《刑法》第一百二十一条、第一百二十二条：劫持航空器罪与劫持船只、汽车罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十一条、第一百二十二条：以暴力、胁迫或者其他方法劫持航空器、船只、汽车的构成要件、加重结果与法定刑档次；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源；第四十九条死刑禁止经既有 `DeathPenalty.art49DeathPenaltyBar` 接入第一百二十一条后段死刑档的衔接。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.HijackingTransportCrimes` · 命名空间 `CnLaw.Semantics.CriminalHijackingTransport`。与既有 `DeathPenalty`（第四十八至五十一条死刑适用、死缓）互补，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十一条前段（劫持航空器罪的构成要件） | 以暴力、胁迫或者其他方法之一劫持航空器的，构成要件成立；三种方法均不成立或未劫持航空器的不成立。 | `art121_hijacking_aircraft_elements_iff`, `art121_hijacking_aircraft_elements_edges` |
| 第一百二十一条后段（三项加重结果） | 致人重伤、死亡或者使航空器遭受严重破坏三者之一成立的，加重结果成立。 | `art121_hijacking_aircraft_aggravating_iff`, `art121_hijacking_aircraft_aggravating_edges` |
| 第一百二十一条（两档法定刑） | 构成要件成立且加重结果不成立的，处十年以上有期徒刑或者无期徒刑；构成要件成立且加重结果成立的，处死刑；两档互斥。 | `art121_hijacking_aircraft_penalty_tiers_iff`, `art121_hijacking_aircraft_penalty_tiers_exclusive`, `art121_hijacking_aircraft_penalty_tiers_edges` |
| 第一百二十一条基本档有期徒刑幅度 | 十年以上有期徒刑的宣告刑月数须在 120 至 180 个月之间（第四十五条十五年上限，第九十九条“以上”包括本数）。 | `art121_hijacking_aircraft_fixed_term_bounds_iff`, `art121_hijacking_aircraft_fixed_term_bounds_edges` |
| 第一百二十一条加重档与第四十九条死刑禁止的衔接（跨条） | 构成要件与加重结果成立、且第四十九条死刑禁止不成立的，死刑档成立；第四十九条死刑禁止成立（犯罪时不满十八周岁、审判时怀孕的妇女，或者审判时已满七十五周岁且非特别残忍手段致人死亡）的，即使构成要件与加重结果成立，死刑档也不成立（跨条互斥）。 | `art121_hijacking_aircraft_death_tier_after_art49_iff`, `art121_hijacking_aircraft_death_tier_after_art49_blocked`, `art121_hijacking_aircraft_death_tier_after_art49_minor_blocked`, `art121_hijacking_aircraft_death_tier_after_art49_pregnant_blocked`, `art121_hijacking_aircraft_death_tier_after_art49_age75_blocked`, `art121_hijacking_aircraft_death_tier_after_art49_edges` |
| 第一百二十二条前段（劫持船只、汽车罪的构成要件） | 以暴力、胁迫或者其他方法之一劫持船只、汽车的，构成要件成立；三种方法均不成立或未劫持船只、汽车的不成立。 | `art122_hijacking_vessel_vehicle_elements_iff`, `art122_hijacking_vessel_vehicle_elements_edges` |
| 第一百二十二条（两档法定刑） | 构成要件成立且未造成严重后果的，处五年以上十年以下有期徒刑；构成要件成立且造成严重后果的，处十年以上有期徒刑或者无期徒刑；两档互斥。 | `art122_hijacking_vessel_vehicle_penalty_tiers_iff`, `art122_hijacking_vessel_vehicle_penalty_tiers_exclusive`, `art122_hijacking_vessel_vehicle_penalty_tiers_edges` |
| 第一百二十二条基本档有期徒刑幅度 | 五年以上十年以下有期徒刑的宣告刑月数须在 60 至 120 个月之间（含本数）。 | `art122_hijacking_vessel_vehicle_basic_fixed_term_bounds_iff`, `art122_hijacking_vessel_vehicle_basic_fixed_term_bounds_edges` |
| 第一百二十二条加重档有期徒刑幅度 | 十年以上有期徒刑的宣告刑月数须在 120 至 180 个月之间（含本数）。 | `art122_hijacking_vessel_vehicle_aggravated_fixed_term_bounds_iff`, `art122_hijacking_vessel_vehicle_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “暴力、胁迫或者其他方法”的实质认定，“航空器”“船只、汽车”的范围以及是否处于飞行或使用中，重伤、死亡与严重破坏的鉴定及与劫持行为的因果关系，“造成严重后果”的具体标准及其与“尚未造成严重后果”的界限，与故意杀人、故意伤害等罪的竞合，死刑缓期执行与核准程序，自首、立功、数罪并罚以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第121条把“暴力、胁迫或者其他方法”三种手段并列，任一种手段与劫持航空器行为并存即可；第121条后段三项加重结果并列，其一成立即进入死刑档。第122条与第121条结构相同而法定刑较轻：基本档为五年以上十年以下有期徒刑，加重档为十年以上有期徒刑或者无期徒刑，“造成严重后果”作为开放要件留给外部核定。两罪的基本档与加重档分量互斥：构成要件成立且加重结果未成立的只进基本档，加重结果成立的只进加重档，构成要件不成立的任何档均不成立。有期徒刑幅度以整月计（一年按 12 个月折算），基本/加重档月数区间依第45条与第99条核定。第49条作为总则对分则“处死刑”的当然限制：`art121_hijacking_aircraft_death_tier_after_art49_*` 以既有 `DeathPenalty.art49DeathPenaltyBar` 的三值输出为前提，证得第49条死刑禁止成立时第121条后段死刑档为 `negated`，并分别证出未成年（犯罪时不满十八周岁）、审判时怀孕的妇女、审判时已满七十五周岁且非特别残忍手段致人死亡三种情形的阻断；第49条内部构成不在本模块重复定义。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HijackingTransportCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HijackingTransportCrimes.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值（其余输入即 `.undetermined`）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第121条.md`、`第122条.md`、`第045条.md`、`第049条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-hijacking-transport.json`](../../../data/semantic_coverage/criminal-hijacking-transport.json)。
