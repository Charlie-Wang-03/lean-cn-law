## 《刑法》第三百六十三条：制作、复制、出版、贩卖、传播淫秽物品牟利罪与为他人提供书号出版淫秽书刊罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十三条第一款：以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。第二款：为他人提供书号，出版淫秽书刊的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；明知他人用于出版淫秽书刊而提供书号的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ObscenePublicationsCrimes` · 命名空间 `CnLaw.Semantics.CriminalObscenePublications`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百六十三条第1款（构成要件） | 以牟利为目的 ∧（制作 ∨ 复制 ∨ 出版 ∨ 贩卖 ∨ 传播淫秽物品）→ 构成要件成立。 | `art363_1_elements_iff`, `art363_1_elements_negated_iff`, `art363_1_elements_edges` |
| 第三百六十三条第1款（三档法定刑） | 构成要件成立且情节严重、情节特别严重均为否定 → 三年以下档；构成要件成立且情节严重成立、情节特别严重否定 → 三年以上十年以下档；构成要件成立且情节特别严重成立 → 十年以上有期徒刑或者无期徒刑档；三档互斥。 | `art363_1_penalty_tiers_iff`, `art363_1_penalty_tiers_negated_iff`, `art363_1_penalty_tiers_exclusive`, `art363_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art363_1_basic_fixed_term_bounds_iff`, `art363_1_basic_fixed_term_bounds_negated_iff`, `art363_1_basic_fixed_term_bounds_edges` |
| 第1款情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）。 | `art363_1_serious_fixed_term_bounds_iff`, `art363_1_serious_fixed_term_bounds_negated_iff`, `art363_1_serious_fixed_term_bounds_edges` |
| 第1款情节特别严重档有期徒刑幅度 | 十年以上为 120 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑、罚金与没收财产不在本模型。 | `art363_1_especially_serious_fixed_term_bounds_iff`, `art363_1_especially_serious_fixed_term_bounds_negated_iff`, `art363_1_especially_serious_fixed_term_bounds_edges` |
| 第三百六十三条第2款前段（构成要件） | 为他人提供书号 ∧ 出版淫秽书刊 → 构成要件成立。 | `art363_2_providing_book_number_elements_iff`, `art363_2_providing_book_number_elements_negated_iff`, `art363_2_providing_book_number_elements_edges` |
| 第2款前段有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art363_2_providing_book_number_fixed_term_bounds_iff`, `art363_2_providing_book_number_fixed_term_bounds_negated_iff`, `art363_2_providing_book_number_fixed_term_bounds_edges` |
| 第三百六十三条第2款后段（转致规则） | 明知他人用于出版淫秽书刊 ∧ 提供书号 → 依照第1款的规定处罚。 | `art363_2_knowing_provision_rule_iff`, `art363_2_knowing_provision_rule_negated_iff`, `art363_2_knowing_provision_rule_edges` |

**未纳入本模块。** “淫秽物品”“书号”“牟利目的”“制作、复制、出版、贩卖、传播”“情节严重”“情节特别严重”“为他人提供书号”“出版淫秽书刊”的认定，拘役、管制、罚金、没收财产与无期徒刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第363条第1款构成要件为“以牟利为目的 ∧（制作 ∨ 复制 ∨ 出版 ∨ 贩卖 ∨ 传播淫秽物品）”，三档法定刑按情节特别严重 → 情节严重 → 基本档排他划分；第2款前段构成要件为“为他人提供书号 ∧ 出版淫秽书刊”，有期徒刑月数为 6–36；第2款后段以“明知他人用于出版淫秽书刊 ∧ 提供书号”为适用条件，依照第1款的规定处罚（本模型不展开第1款各档量刑）；有期徒刑月数依第45条与第99条核定（6–36、36–120、120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObscenePublicationsCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObscenePublicationsCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第363条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-obscene-publications.json`](../../../data/semantic_coverage/criminal-obscene-publications.json)。
