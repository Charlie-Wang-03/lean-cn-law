## 《刑法》第四百一十六条：不解救被拐卖、绑架的妇女、儿童罪与阻碍解救被拐卖、绑架的妇女、儿童罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十六条第一款：对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员，接到被拐卖、绑架的妇女、儿童及其家属的解救要求或者接到其他人的举报，而对被拐卖、绑架的妇女、儿童不进行解救，造成严重后果的，处五年以下有期徒刑或者拘役。第二款：负有解救职责的国家机关工作人员利用职务阻碍解救的，处二年以上七年以下有期徒刑；情节较轻的，处二年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbductedPersonsRescueCrimes` · 命名空间 `CnLaw.Semantics.CriminalAbductedPersonsRescue`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第四百一十六条第1款（构成要件） | 负有解救职责 ∧（接到被拐卖、绑架的妇女、儿童及其家属的解救要求 ∨ 接到其他人的举报）∧ 不进行解救 ∧ 造成严重后果 → 构成要件成立。 | `art416_1_elements_iff`, `art416_1_elements_negated_iff`, `art416_1_elements_edges` |
| 第1款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型；第1款未规定罚金。 | `art416_1_fixed_term_bounds_iff`, `art416_1_fixed_term_bounds_negated_iff`, `art416_1_fixed_term_bounds_edges` |
| 第四百一十六条第2款（构成要件） | 负有解救职责 ∧ 利用职务阻碍解救 → 构成要件成立。 | `art416_2_elements_iff`, `art416_2_elements_negated_iff`, `art416_2_elements_edges` |
| 第四百一十六条第2款（两档法定刑） | 构成要件成立 ∧ 情节较轻否定 → 二年以上七年以下有期徒刑；构成要件成立 ∧ 情节较轻 → 二年以下有期徒刑或者拘役；两档互斥。 | `art416_2_penalty_tiers_iff`, `art416_2_penalty_tiers_negated_iff`, `art416_2_penalty_tiers_exclusive`, `art416_2_penalty_tiers_edges` |
| 第2款基本档有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（第99条“以上”“以下”包括本数）；第2款未规定罚金。 | `art416_2_basic_fixed_term_bounds_iff`, `art416_2_basic_fixed_term_bounds_negated_iff`, `art416_2_basic_fixed_term_bounds_edges` |
| 第2款情节较轻档有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art416_2_minor_fixed_term_bounds_iff`, `art416_2_minor_fixed_term_bounds_negated_iff`, `art416_2_minor_fixed_term_bounds_edges` |

**未纳入本模块。** “被拐卖、绑架的妇女、儿童”“解救职责”“国家机关工作人员”“解救要求”“举报”“不进行解救”“严重后果”“利用职务阻碍解救”“情节较轻”的认定，拘役与宣告刑裁量，均由外部规范或事实核定；两条款均未规定罚金。

**适用说明。** 第416条第1款构成要件为“负有解救职责 ∧（接到被拐卖、绑架的妇女、儿童及其家属的解救要求 ∨ 接到其他人的举报）∧ 不进行解救 ∧ 造成严重后果”，法定刑为五年以下有期徒刑或者拘役（6–60 个月）；第2款构成要件为“负有解救职责 ∧ 利用职务阻碍解救”，两档法定刑为“二年以上七年以下有期徒刑”与“情节较轻 → 二年以下有期徒刑或者拘役”（24–84、6–24 个月）；有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbductedPersonsRescueCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbductedPersonsRescueCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第416条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abducted-persons-rescue.json`](../../../data/semantic_coverage/criminal-abducted-persons-rescue.json)。
