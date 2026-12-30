# 监护协议与法院指定（草稿）

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.GuardianshipDesignation`，命名空间同模块名。法源为《最高人民法院关于适用〈中华人民共和国民法典〉总则编若干问题的解释》（法释〔2022〕6号，2021年12月30日通过，自2022年3月1日起施行）第七至十条；来源身份使用语料库已登记的 `civil_code_general_interp`。文本见[最高人民法院公告](https://www.court.gov.cn/fabu/xiangqing/347221.html)。

- `willRule`：第七条两款，分别转介民法典第二十七、二十八条及第二十七条第一款；两项可并列。
- `agreementRule`：第八条两款，依次表示不支持免责、依法支持丧失能力时担任、支持跨顺序共同担任、支持后顺序担任。资格和第三十条条件须外部认定。
- `designationRule`：第九条两款，对所选候选方案，结合外部认定的真实意愿和最有利判断，标记适用时该切面是否成立；另标记多人更有利时可以多人。方案标识可代表单人或多人，不依据顺序自动选择。因素、资格和人数一般规则尚未完整建模，具体判断由法院认定。
- `challengeRule`：第十条两款，分别表示裁定驳回、判决撤销并另行指定、按变更监护关系处理；期间以外部依法计算的日数与三十日比较；计算未完成时为待核，不能直接使用自然日差。

各规则的 `*_established` 定理刻画各分量成立的条件；`later_candidate_distinguishes` 在给定外部认定下区分前位不利和后位更有利的方案，未证明所有后位候选均应优先。`within_thirty_days`、`after_thirty_days` 和 `unknown_period` 分别刻画依法计算日数不超过三十、超过三十及日数未知时的判断。`agreement_negated`、`will_negated`、`designation_negated`、`challenge_negated` 对任意输入分别刻画各输出的否定条件；结合成立充要条件及三态的穷尽性，可区分待核。`guardianship_sources` 分别固定四个规则的主法源与辅助法源的身份、版次、条及款，不代替对官方文本的核验。尚需第六条、因素和人数建模、正式期间计算，以及独立法学复核。不得将草稿视为已完成规范抽取或投影。
