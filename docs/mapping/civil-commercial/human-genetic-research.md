# 人体基因、人体胚胎医学科研活动边界（第 1009 条）

模块 `CnLaw.Semantics.CivilCommercial.PersonalityRights.HumanGeneticResearch`，命名空间 `CnLaw.Semantics.HumanGeneticResearch`。

[《民法典》第 1009 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。该条要求从事与人体基因、人体胚胎等有关的医学和科研活动遵守法律、行政法规和国家有关规定，并不得危害人体健康、不得违背伦理道德、不得损害公共利益。本模块将四项规范要求展开为三态核验，并把适用范围本身（`related`）作为三态事实处理：确认不属于该范围的，本条不适用；确认属于该范围的，按四项要求核验；适用范围待核时返回 `none` 待核。本模块不替代伦理审查、行政监管或侵权责任判断。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 适用范围：确认不属于与人体基因、人体胚胎等有关的医学和科研活动的，本条不适用；适用范围待核时返回 `none` 待核 | `ActivityFacts`、`check` | `out_of_scope_passes`、`scope_pending_none` |
| 遵守义务确认未履行，或三项禁止中任一项确认被违反，核验不通过（其他事实未定不影响） | `prohibitionBreached`、`check` | `noncompliance_fails`、`prohibition_breach_fails`、`multiple_violations_still_single_fail` |
| 确认属于适用范围、遵守义务确认履行且三项禁止均确认未违反，核验通过 | `check` | `compliant_passes`、`prohibitionBreached_negated_iff` |
| 确认属于适用范围、无确认违反但遵守义务或禁止项存在未定事实时返回 `none` 待核 | `check` | `check_none_iff`、`check_eq_some_false_iff`、`check_eq_some_true_iff` |
| 162 格回归：适用范围已确认（属于或不属于）时与原二值版本逐格一致；适用范围待核的 81 格一律返回 `none` | `check`、`checkBoolScope` | `check_agrees_with_bool_scope_162` |
| 三项禁止的强 Kleene 析取展开：任一项确认成立即整体成立 | `prohibitionBreached` | `prohibitionBreached_established_iff` |
| 边界回归：合规、违反健康/伦理/公共利益、未履行遵守义务、事实未定、不属适用范围、适用范围待核 | `boundary_examples` | `boundary_examples`、`multiple_violations_still_single_fail` |
| 第 1009 条四项结构化记录投影：遵守义务、不得危害人体健康、不得违背伦理道德、不得损害公共利益 | `art1009DutyModel`、`art1009NoHarmModel`、`art1009NoViolateEthicsModel`、`art1009NoHarmPublicModel` 及全条 `art1009FullTextModel` | `art1009DutyProjection`、`art1009NoHarmProjection`、`art1009NoViolateEthicsProjection`、`art1009NoHarmPublicProjection` |

“遵守法律、行政法规和国家有关规定”及三项禁止的事实均由外部认定；本模块只核验被条规定范围内的合规结构，不判定具体监管规范、伦理审查程序、行政责任或民事责任。
