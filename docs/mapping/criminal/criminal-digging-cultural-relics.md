## 《刑法》第三百二十八条：盗掘古文化遗址、古墓葬罪与盗掘古人类化石、古脊椎动物化石罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十八条第一款：盗掘具有历史、艺术、科学价值的古文化遗址、古墓葬的，处三年以上十年以下有期徒刑，并处罚金；情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：（一）盗掘确定为全国重点文物保护单位和省级文物保护单位的古文化遗址、古墓葬的；（二）盗掘古文化遗址、古墓葬集团的首要分子；（三）多次盗掘古文化遗址、古墓葬的；（四）盗掘古文化遗址、古墓葬，并盗窃珍贵文物或者造成珍贵文物严重破坏的。第二款：盗掘国家保护的具有科学价值的古人类化石和古脊椎动物化石的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DiggingCulturalRelicsCrimes` · 命名空间 `CnLaw.Semantics.CriminalDiggingCulturalRelics`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十八条第1款（构成要件） | 盗掘 ∧ 盗掘对象为具有历史、艺术、科学价值的古文化遗址、古墓葬 → 构成要件成立。 | `art328_1_elements_iff`, `art328_1_elements_negated_iff`, `art328_1_elements_edges` |
| 第1款（四项加重情形） | 第（一）项至第（三）项为列举情形，第（四）项为“盗窃珍贵文物 ∨ 造成珍贵文物严重破坏”的选择关系；任一项成立 → 加重情形成立；各项均否定 → 加重情形否定。 | `art328_1_aggravating_circumstances_iff`, `art328_1_aggravating_circumstances_negated_iff`, `art328_1_aggravating_circumstances_edges` |
| 第1款（三档法定刑） | 构成要件成立 ∧ 情节较轻否定 ∧ 加重情形否定 → 基本档（三年以上十年以下有期徒刑，并处罚金）；构成要件成立 ∧ 情节较轻 ∧ 加重情形否定 → 情节较轻档（三年以下有期徒刑、拘役或者管制，并处罚金）；构成要件成立 ∧ 加重情形 → 加重档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；三档两两互斥。 | `art328_1_penalty_tiers_iff`, `art328_1_penalty_tiers_negated_iff`, `art328_1_penalty_tiers_exclusive`, `art328_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第45条总则幅度、第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art328_1_basic_fixed_term_bounds_iff`, `art328_1_basic_fixed_term_bounds_negated_iff`, `art328_1_basic_fixed_term_bounds_edges` |
| 第1款情节较轻档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art328_1_minor_fixed_term_bounds_iff`, `art328_1_minor_fixed_term_bounds_negated_iff`, `art328_1_minor_fixed_term_bounds_edges` |
| 第1款加重档有期徒刑幅度 | 十年以上有期徒刑为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产不在本模型。 | `art328_1_aggravated_fixed_term_bounds_iff`, `art328_1_aggravated_fixed_term_bounds_negated_iff`, `art328_1_aggravated_fixed_term_bounds_edges` |
| 第三百二十八条第2款（转致规则） | 盗掘 ∧ 对象属于国家保护的具有科学价值的古人类化石和古脊椎动物化石 → 转致规则成立，依照第1款的规定处罚。 | `art328_2_referral_rule_iff`, `art328_2_referral_rule_negated_iff`, `art328_2_referral_rule_edges` |

**未纳入本模块。** “盗掘”“具有历史、艺术、科学价值的古文化遗址、古墓葬”“确定为全国重点文物保护单位和省级文物保护单位”“首要分子”“多次”“珍贵文物”“严重破坏”“国家保护的具有科学价值的古人类化石和古脊椎动物化石”的认定，拘役、管制、无期徒刑、罚金与没收财产等附加刑，以及宣告刑裁量，均由外部规范或事实核定；第2款的“前款”即第1款，其构成要件、加重情形与三档法定刑见本模块第1款模型，不重复展开。

**适用说明。** 第328条第1款构成要件为“盗掘 ∧ 对象为具有历史、艺术、科学价值的古文化遗址、古墓葬”；四项加重情形中第（四）项为“盗窃珍贵文物 ∨ 造成珍贵文物严重破坏”，第（一）项原文写“全国重点文物保护单位和省级文物保护单位”；三档法定刑为基本档（三年以上十年以下）、情节较轻档（三年以下）与加重档（十年以上有期徒刑或者无期徒刑）；法条未明文规定“情节较轻”与“有下列情形之一”并存时的适用顺序，本模型按列举加重情形优先，即具有列举情形之一者适用加重档，不再属于情节较轻；有期徒刑月数依第45条与第99条核定（36–120、6–36、120–180 个月）；第2款依原文转致第1款处罚。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DiggingCulturalRelicsCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DiggingCulturalRelicsCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第328条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-digging-cultural-relics.json`](../../../data/semantic_coverage/criminal-digging-cultural-relics.json)。
