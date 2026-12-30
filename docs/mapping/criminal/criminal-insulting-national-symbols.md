## 《刑法》第二百九十九条：侮辱国旗、国徽、国歌罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十九条：在公共场合，故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。在公共场合，故意篡改中华人民共和国国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌，情节严重的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.InsultingNationalSymbolsCrime` · 命名空间 `CnLaw.Semantics.CriminalInsultingNationalSymbols`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十九条第一款（构成要件） | 在公共场合 ∧ 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽 → 构成要件成立。 | `art299_flag_emblem_elements_iff`, `art299_flag_emblem_elements_negated_iff`, `art299_flag_emblem_elements_edges` |
| 第299条第1款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art299_flag_emblem_fixed_term_bounds_iff`, `art299_flag_emblem_fixed_term_bounds_negated_iff`, `art299_flag_emblem_fixed_term_bounds_edges` |
| 第二百九十九条第二款（构成要件） | 在公共场合 ∧ 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌 ∧ 情节严重 → 构成要件成立。 | `art299_anthem_elements_iff`, `art299_anthem_elements_negated_iff`, `art299_anthem_elements_edges` |
| 第299条第2款依前款处罚的幅度 | 依照第1款的规定处罚，有期徒刑 6 至 36 个月（第45条、第99条）。 | `art299_anthem_fixed_term_bounds_iff`, `art299_anthem_fixed_term_bounds_negated_iff`, `art299_anthem_fixed_term_bounds_edges` |

**未纳入本模块。** “在公共场合”“焚烧、毁损、涂划、玷污、践踏等方式”“侮辱”“篡改”“歪曲、贬损”“其他方式”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第299条第1款构成要件为“在公共场合 ∧ 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽”，有期徒刑 6–36；第2款构成要件为“在公共场合 ∧ 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌 ∧ 情节严重”，依照第1款的规定处罚（同为有期徒刑 6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultingNationalSymbolsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultingNationalSymbolsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第299条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-insulting-national-symbols.json`](../../../data/semantic_coverage/criminal-insulting-national-symbols.json)。
