## 现役军官撤职后未任新职，何时应确定职务等级待遇？

模块 `CnLaw.Semantics.Administrative.ActiveOfficers.Discipline`，命名空间 `CnLaw.Semantics.Administrative.ActiveOfficers.Discipline`。

[《中华人民共和国现役军官法》第34至36条](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html)（`cn_04_014`）采用[主席令第43号](https://zfgb.fujian.gov.cn//7308)于2000-12-28公布施行的第二次修正版。第54条保留原条例施行日1989-01-01。[改革期间调整适用决定](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3523309.html)自2017-01-01施行，涉及职务等级、任免和待遇保障等事项。这里只核固定文本，具体试行范围及配套规定另查。

已核实撤职且未任新职，即使违法构罪并须依法追究刑责，也应确定该军官的职务等级待遇。已经确定待遇时，义务仍曾触发，核查时没有这一缺项。只有降职或降衔时，不能据此认定撤职。

| 条款及投影 | 核查事项 | 证明 |
| --- | --- | --- |
| 34(1) `disciplineProjection` | 军官违反军纪，按中央军委规定处分。已确认没有处分与处分依据待核须分别处理。 | `discipline_status` |
| 34(1) `disciplineProjection` | 军官违反军纪，按中央军委规定处分。已确认没有处分与处分依据待核须分别处理。 | `discipline_gap_iff` |
| 34(1) `disciplineProjection` | 军官违反军纪，按中央军委规定处分。已确认没有处分与处分依据待核须分别处理。 | `missing_and_uncertain` |
| 34(1) `disciplineProjection` | 军官违反军纪，按中央军委规定处分。已确认没有处分与处分依据待核须分别处理。 | `discipline_binding_status` |
| 34(1) `disciplineProjection` | 军官违反军纪，按中央军委规定处分。已确认没有处分与处分依据待核须分别处理。 | `model_provisions` |
| 34(2) `kindsProjection` | 警告、严重警告、记过、记大过、降职（级）、降衔、撤职、开除军籍分别编码。其他处分须有军委规定依据。单项处分中仅撤职进入第35条。 | `sole_sanction` |
| 35 `followUpProjection` | “对被撤职的军官”指明处理对象。已任新职时核查是否根据所犯错误的具体情况任命。未任新职时应确定职务等级待遇。 | `appointment_status` |
| 35 `followUpProjection` | “对被撤职的军官”指明处理对象。已任新职时核查是否根据所犯错误的具体情况任命。未任新职时应确定职务等级待遇。 | `grade_status` |
| 35 `followUpProjection` | “对被撤职的军官”指明处理对象。已任新职时核查是否根据所犯错误的具体情况任命。未任新职时应确定职务等级待遇。 | `removal_binding_status` |
| 35 `followUpProjection` | “对被撤职的军官”指明处理对象。已任新职时核查是否根据所犯错误的具体情况任命。未任新职时应确定职务等级待遇。 | `binding_sources` |
| 35 | 绑定分别规定任命依据与待遇事项的成立、否定和未定条件。 | `removal_binding_assessment_complete` |
| 35 | 撤职后已任新职的，若任命时未考虑所犯错误的具体情况，任命依据仍有缺项。撤职后未任新职的，应当确定职务等级待遇。在这种情况下，待遇未定表示该义务尚未履行，待遇已定表示该义务已履行。 | `omission_iff` |
| 35 | 撤职后已任新职的，若任命时未考虑所犯错误的具体情况，任命依据仍有缺项。撤职后未任新职的，应当确定职务等级待遇。在这种情况下，待遇未定表示该义务尚未履行，待遇已定表示该义务已履行。 | `review_status` |
| 35 | 撤职后已任新职的，若任命时未考虑所犯错误的具体情况，任命依据仍有缺项。撤职后未任新职的，应当确定职务等级待遇。在这种情况下，待遇未定表示该义务尚未履行，待遇已定表示该义务已履行。 | `fulfilled_without_crime` |
| 35 | 不能拼接不同备选中的撤职和未任事实。若所有备选均有缺项，即使无法确定适用哪一分支，仍可确认缺项。 | `correlated_alternatives` |
| 35 | 不能拼接不同备选中的撤职和未任事实。若所有备选均有缺项，即使无法确定适用哪一分支，仍可确认缺项。 | `split_but_outstanding` |
| 36 `liabilityProjection` | 军官违法且构成犯罪才触发依法追究刑事责任。追责与第35条待遇义务可同时触发。 | `criminal_status` |
| 36 `liabilityProjection` | 军官违法且构成犯罪才触发依法追究刑事责任。追责与第35条待遇义务可同时触发。 | `concurrent_tracks` |
| 36 `liabilityProjection` | 军官违法且构成犯罪才触发依法追究刑事责任。追责与第35条待遇义务可同时触发。 | `crime_binding_status` |

公开组合绑定的全称定理 `discipline_binding_status`、`removal_binding_status` 和 `crime_binding_status` 分别约束处分缺项、撤职处置及刑责输出；`model_provisions` 固定四处法源的法律、版本和款次，`binding_sources` 核对绑定与对应模型的法源一致。空候选与分歧仍按未定处理。

每条 `Record` 代表同一军官在同一时点的一种完整可能。处分表为空表示确认无处分。应提供全部相容备选。撤职已确认但是否任新职待核时，应同时保留已任和未任两种可能。没有候选或各候选对所问事项结论不一致时，`review` 返回未定。第35条未规定应在多少日内确定待遇。

复现时运行 `python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_014 --articles 34 35 36 --file CnLaw/Semantics/Administrative/ActiveOfficers/Discipline.lean`，再用 `lake env lean CnLaw/Semantics/Administrative/ActiveOfficers/Discipline.lean` 检查证明。模型不选择处分、新职或待遇数额，不裁断任命效力、迟延、救济或罪名。
