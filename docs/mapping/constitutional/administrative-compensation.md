# 确认违法后的行政赔偿起诉与当事人

模块 `CnLaw.Semantics.Constitutional.StateCompensationProcedure.AdministrativeCompensation`，命名空间 `CnLaw.Semantics.StateCompensationProcedure.AdministrativeCompensation`。

[最高人民法院关于审理行政赔偿案件若干问题的规定](https://www.court.gov.cn/zixun/xiangqing/351941.html)，法释〔2022〕10号，2021年12月6日通过，公告落款为2022年3月20日，2022年5月1日施行；第8、9、10、13、18条。与[举证和损害赔偿专题](../procedural/administrative-compensation.md)共用待登记司法解释标识 `admin-compensation-spc-2022`，按通过日期标明版本，另记生效日期。模型使用公布版，不判断后续修订和个案时间适用。

`listedConfirmation` 列出第18条的两类确认依据；不命中仅表示所列依据不成立，并不等于行政行为合法或没有其他确认。`jointFiling` 和 `separateFiling` 分别给出第13条的一并视为路径与已确认且符合全部条件的单独起诉路径；先行处理与超过法定期限不予处理为择一，赔偿请求和损害事实、受案范围和管辖分别核定。单独起诉输出表示许可，不要求已经递交起诉；期限输入指拟起诉时是否处于法定期间，由外部判断。输出否定只表示本规则不成立，不表示赔偿实体权利不存在。

`jointParties` 和 `reviewParties` 对所查机关分别输出被告、第三人地位：共同侵权和复议加重损害各有独立前提。下述三种情形都以适用范围成立为前提，且所查机关须属于相应机关。第8条要求共同侵权并造成损害，第9条要求原行政行为致损且复议加重损害。适用范围否定时，两项身份均否定。在适用范围已成立时，坚持部分选诉的，被诉机关为被告，未诉机关为第三人；坚持与否不明时，未被诉机关的地位待核。未坚持选诉时共同被告规则适用，这是本稿对一般规则与例外关系的理解，须法学复核。所查机关的成员资格、是否被诉及选择状态需分别核定，输入组合并未强制个案一致性。诉讼地位不等于连带赔偿责任。第10条并列两种未核验解释：`applicationDefendant` 按申请、违法行为、因违法而发生诉讼和申请机关身份判断，不另设已实际执行；原 `enforcementDefendant` 保留为要求实际执行的备选。两者不是已获权威采纳的解释，申请后的未执行场景是否满足诉因条件须法学复核。

各输入为成立、否定、待核的事实状态，合取和析取采用强 Kleene 语义。`listed_spec`、`filing_spec`、`parties_spec`、`review_spec` 和 `enforcement_spec` 以输入直接刻画各输出的完整三态；`separate_filing_independent_of_filed` 和 `separate_no_defendant` 分别证明与已起诉事实无关及缺少明确被告时的边界；`exact_source_1` 至 `exact_source_6` 固定标识、版本、条款和引文。事实认定、裁量、其他法律路径及语料正式登记仍由外部处理。

`application_spec` 给出申请读法的全称三态规格，`application_exact_source` 将其锚定于原 `exact_source_6`；`enforcement_not_executed_disagree` 以 `Interpretation.DisagreeOn` 证明未执行且其余条件成立时结论相反，`enforcement_unknown_difference` 证明执行待核时分别成立和待核，`enforcement_agree_when_executed` 证明已执行时全三态一致。两候选状态均为 `unverified`，不宣称法律漏洞。`joint_unsued_insist`、`joint_unsued_unknown`、`review_unsued_insist`、`review_unsued_unknown` 分别证明两条规则中未被诉机关坚持选诉及坚持状态待核的身份。第13条的起诉路径与第18条列举确认依据各自独立，第18条不穷尽其他确认方式；期限和个案适用须依现行规范独立认定。

`enforcement_basis_identity` 将第十条实际模型的待登记法源、版别及条号与两候选共用依据相连，并固定规范种类、司法解释全称、文号及2022年5月1日生效日期；结束日期未录入不等于断定永不失效。`candidates_scope_and_basis` 对所有事实状态组合分别固定候选的适用域、依据、条号、未核验状态和实际判断，与法源引文和三态输出规格共同防止来源、路径或主体错接。
