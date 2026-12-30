# 刑事证人出庭与证言判断

模块 `CnLaw.Semantics.Procedural.CriminalProcedure.WitnessAppearance`，命名空间 `CnLaw.Semantics.CriminalProcedure.WitnessAppearance`。来源为[最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释](https://www.court.gov.cn/fabu/xiangqing/286491.html)，法释〔2021〕1号，2020年12月7日通过，2021年3月1日施行。使用仓内已有的 pending 键 `spc-criminal-procedure-2021`，并非全国法律登记或逐条机器投影。

| 条款 | 模型入口 | 含义和边界 |
| --- | --- | --- |
| 第249条第1款 | `notice`, `combined_notice_spec`, `notice_established`, `notice_negated`, `notice_source_exact` | `objection` 指公诉人、当事人或者辩护人、诉讼代理人对该证人证言的异议；与证言对定罪量刑有重大影响、法院认为证人有必要出庭结合，三项均满足时，人民法院应当通知证人出庭。无关第三人异议不能单独使该输入成立；仅涉及证人。 |
| 第251条 | `official`, `combined_official_spec`, `official_source_exact` | 是否为法定目的由外部认定；仅为依职权通知的可行路径。 |
| 第253条第1款 | `absence`, `combined_absence_spec`, `absence_source_exact` | 庭审期间身患严重疾病或行动极为不便、居所远且交通极不便、在国外且短期不能回国、其他确实无法出庭的客观原因，与无法出庭相结合；是法院可以准许的路径。 |
| 第253条第2款 | `video`, `combined_video_spec`, `video_source_exact` | 承接前款情形，可以视频等方式作证；不等于已经决定或实际采用。 |
| 第91条第1款 | `verified`, `combined_verified_spec`, `verified_established`, `verified_source_exact` | 当庭证言经控辩双方质证、法庭查证属实的，应当作为定案的根据。 |
| 第91条第2款 | `conflict`, `combined_trial_spec`, `combined_prior_spec`, `trial_established`, `prior_established`, `conflict_source_exact` | 矛盾且合理解释并有其他证据印证时应采信庭审证言；不能合理解释且庭前证言有其他证据印证时可以采信庭前证言。第一分句不预设印证对象。 |
| 第91条第3款 | `exclude`, `combined_exclude_spec`, `exclude_source_exact` | 通知、无正当理由、拒绝出庭或出庭后拒绝作证、法庭无法确认真实性共同构成特定不得定案路径。 |

`combined` 并列八项结果；`combined_*_spec` 分别锁定每项公式，`status_complete` 给出三态分类。已确认不符合某路径不等于法律禁止该行为，未定不等于否定。法院许可、实际通知、实际作证、证据取舍及个案事实均须独立判断。无法确认真实性须为法院已作的判断，调查尚未完成输入未定。第91条不同款可能同时涉及同一案件，模型不设优先顺序；第3款无正当理由与两类拒绝行为的语义范围应由法学复核。第253条与其他在线诉讼规则及版本效力须另行复核。

`seriousIllness` 和 `extremeMobilityDifficulty` 均指庭审期间的状态；庭审前曾有该状态不能单独使输入成立。法定主体是否异议或庭审期间状态尚未查明时，相关输入为未定；不能仅因无关第三人异议或既往病史就推断否定。`video` 使用与 `absence` 完全相同的事实路径，其他法定情形仍须分别认定。
