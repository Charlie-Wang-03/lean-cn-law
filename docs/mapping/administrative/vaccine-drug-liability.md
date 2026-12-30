## 假药、劣药案件中，单位受罚是否意味着个人也受罚？

[《中华人民共和国疫苗管理法》第79、80条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dde03480953841a5912c864dc29003d0.html)于2019年6月29日通过，依第100条自2019年12月1日起施行。[截至2026年8月28日的现行有效法律目录第64项](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列2019年通过版。核对日为2026年12月26日。固定语料为 `cn_04_069`，版次 `2019-06-29`，镜像 `lexifina/china-law@8cfb75cf`。

模块 `CnLaw.Semantics.Administrative.VaccineAdministration.DrugLiability`，命名空间 `CnLaw.Semantics.VaccineAdministration.DrugLiability`。

单位受罚不能单独证明个人也应按第80条第3款受罚。

假定某单位销售的疫苗已认定为劣药，已排除假药，货值四十万元。按五十万元计，单位罚款为五百万元至一千五百万元，含两端。即使涉案人员已确定是关键岗位人员，只要情节严重性仍未查明，第80条第2款的证照处分和第3款的个人责任就都待定。认定情节严重后，个人罚款另按违法行为发生期间自本单位所获收入计算。是否构成犯罪仍需独立认定。

`valuationModel` 以第80条第1款完整原文为主法源、第2款完整原文为关联依据，绑定实际计价函数 `Record.valuation`；`unitBand` 调用该模型的 `expected`，供假药与劣药两档罚款使用。货值与基数均以分计；基数本身不决定处罚，缺货值不转成零。

| 条款与原文绑定 | 判断及边界 | 公开定理 |
| --- | --- | --- |
| 第79条第1款 `art79p1` | 对同一主体，违反本法且构成犯罪才依法从重追究刑事责任。任一事实被否定即排除本条从重。违反本法已定时，构罪待定则从重也待定。 | `heavier_iff`、`heavier_negated_iff`、`independent_crime` |
| 第80条第1、2款 | 生产或销售时，假药、劣药各自触发基础处罚。仅劣药的证照处分要求情节严重。两档分别核验拟罚款。 | `unit_results`、`unit_fine_absolute_minimum`、`unit_unknown_at_minimum` |
| 第80条第1款 `art80p1` | 生产或销售假药，适用证照处分，罚款为计价基数的15至50倍。两款单位罚款均仅在货值不足五十万元时上调基数。 | `fake_fine_iff`、`valuation_split` |
| 第80条第2款 `art80p2` | 生产或销售劣药，罚款为计价基数的10至30倍。情节严重才进入证照处分。缺货值仍可判断处分条件。 | `poor_fine_iff`、`unknown_value`、`severity_scope` |
| 第80条第3款 `art80p3` | 法定代表人、主要负责人、直接负责的主管人员、关键岗位人员或其他责任人员遇假药或严重劣药情形，触发个人责任。两款证照条件取或再与身份相交，待定时也成立这一等式。 | `personal_iff`、`personal_certificate_link` |
| 第80条第3款 | 省级以上人民政府药品监督管理部门没收上述收入、并处收入1至10倍罚款、终身禁止从事药品生产经营活动。公安机关处5至15日拘留。收入缺证不影响日数审查。 | `personal_result`、`personal_fine_iff`、`missing_income`、`detention_iff` |

第80条前两款由省级以上人民政府药品监督管理部门执行。`basic` 合并表示没收违法所得、违法生产销售的疫苗及本款列明的专用物品、责令停产停业整顿并处罚款的共同条件。`certificates` 表示吊销药品注册证书直至吊销药品生产许可证等的适用条件，不推定一律吊销生产许可证。第3款关联的是条件，无须先作出证照处分。

若销售的是货值四十万元的假药疫苗，即使情节不严重，单位基础处罚和证照处分条件仍成立，拟罚七百五十万元恰达下限。若某人唯一可能的身份是直接负责的主管人员，排除该身份则第3款对其不适用，身份待核则个人责任待核。

单位货值缺证时，假药拟罚低于750万元或劣药拟罚低于500万元即不通过；恰达各自下限且责任成立时仍待核，因为实际货值可能更高。个人收入缺证且责任成立时，个人罚款核验待定。责任条件已否定，即使金额缺证，核验也不通过。拟罚款或拘留日数已知越界时，即使责任待核，该方案也不通过。

按同一行为输入，分别运行 `fake.expected`、`poor.expected` 和 `personal.expected`。各幅度均含本数，金额以分计，缺证用 `none`。拟罚款或拘留日数的判断同时要求相应责任成立。药品分类、身份、情节严重性及构罪由外部认定。两个分类如有冲突应复核，模型不合并处罚，不判断竞合、折抵、具体裁量或实际执行。

在仓库根目录运行 `lake env lean CnLaw/Semantics/Administrative/VaccineAdministration/DrugLiability.lean` 可复核证明和算例。用 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_069 --articles 79 80` 对照四款引文，每款的投影按同名绑定加 `Projection` 定位。
