## 《刑法》第二百九十一条之一：投放虚假危险物质罪、编造、故意传播虚假恐怖信息罪、编造、故意传播虚假信息罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十一条之一：投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质，或者编造爆炸威胁、生化威胁、放射威胁等恐怖信息，或者明知是编造的恐怖信息而故意传播，严重扰乱社会秩序的，处五年以下有期徒刑、拘役或者管制；造成严重后果的，处五年以上有期徒刑。编造虚假的险情、疫情、灾情、警情，在信息网络或者其他媒体上传播，或者明知是上述虚假信息，故意在信息网络或者其他媒体上传播，严重扰乱社会秩序的，处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FabricatedDangerousInformationCrime` · 命名空间 `CnLaw.Semantics.CriminalFabricatedDangerousInformation`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十一条之一第1款（构成要件） | （投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质 ∨ 编造爆炸威胁、生化威胁、放射威胁等恐怖信息 ∨ 明知是编造的恐怖信息而故意传播）∧ 严重扰乱社会秩序 → 构成要件成立。 | `art291_1_paragraph_one_elements_iff`, `art291_1_paragraph_one_elements_negated_iff`, `art291_1_paragraph_one_elements_edges` |
| 第二百九十一条之一第1款（两档法定刑） | 构成要件成立且未造成严重后果 → 五年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果 → 五年以上有期徒刑；两档互斥。 | `art291_1_paragraph_one_penalty_tiers_iff`, `art291_1_paragraph_one_penalty_tiers_negated_iff`, `art291_1_paragraph_one_penalty_tiers_exclusive`, `art291_1_paragraph_one_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art291_1_paragraph_one_basic_fixed_term_bounds_iff`, `art291_1_paragraph_one_basic_fixed_term_bounds_negated_iff`, `art291_1_paragraph_one_basic_fixed_term_bounds_edges` |
| 第1款加重档有期徒刑幅度 | 五年以上为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）。 | `art291_1_paragraph_one_aggravated_fixed_term_bounds_iff`, `art291_1_paragraph_one_aggravated_fixed_term_bounds_negated_iff`, `art291_1_paragraph_one_aggravated_fixed_term_bounds_edges` |
| 第二百九十一条之一第2款（构成要件） | （编造虚假的险情、疫情、灾情、警情 ∧ 在信息网络或者其他媒体上传播）∨（明知是上述虚假信息 ∧ 在信息网络或者其他媒体上传播），并与严重扰乱社会秩序合取 → 构成要件成立。 | `art291_1_paragraph_two_elements_iff`, `art291_1_paragraph_two_elements_negated_iff`, `art291_1_paragraph_two_elements_edges` |
| 第二百九十一条之一第2款（两档法定刑） | 构成要件成立且未造成严重后果 → 三年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果 → 三年以上七年以下有期徒刑；两档互斥。 | `art291_1_paragraph_two_penalty_tiers_iff`, `art291_1_paragraph_two_penalty_tiers_negated_iff`, `art291_1_paragraph_two_penalty_tiers_exclusive`, `art291_1_paragraph_two_penalty_tiers_edges` |
| 第2款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art291_1_paragraph_two_basic_fixed_term_bounds_iff`, `art291_1_paragraph_two_basic_fixed_term_bounds_negated_iff`, `art291_1_paragraph_two_basic_fixed_term_bounds_edges` |
| 第2款加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）。 | `art291_1_paragraph_two_aggravated_fixed_term_bounds_iff`, `art291_1_paragraph_two_aggravated_fixed_term_bounds_negated_iff`, `art291_1_paragraph_two_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “虚假的爆炸性、毒害性、放射性、传染病病原体等物质”“爆炸威胁、生化威胁、放射威胁等恐怖信息”“故意传播”“严重扰乱社会秩序”“虚假的险情、疫情、灾情、警情”“在信息网络或者其他媒体上传播”“故意”“造成严重后果”的认定，与第291条、第293条等罪的竞合关系，拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第291条之一第1款的三种行为并列择一，第2款两支行为（编造后在信息网络或其他媒体传播；明知是虚假信息而在信息网络或其他媒体传播）并列择一且均以严重扰乱社会秩序为要件；第1款与第2款分别适用各自的法定刑档（第1款 5年以下 / 5年以上；第2款 3年以下 / 3–7年），以“造成严重后果”为界且互斥。有期徒刑月数依第45条与第99条核定（6–60 / 60–180 / 6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FabricatedDangerousInformationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FabricatedDangerousInformationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第291条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-fabricated-dangerous-information.json`](../../../data/semantic_coverage/criminal-fabricated-dangerous-information.json)。
