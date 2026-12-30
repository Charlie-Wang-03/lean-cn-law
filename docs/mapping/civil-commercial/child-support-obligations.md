# 婚内子女抚养费及给付方式（候选草稿）

模块 `CnLaw.Semantics.CivilCommercial.Family.ChildSupportObligations`，命名空间 `CnLaw.Semantics.Family.ChildSupportObligations`。法源为[最高人民法院关于适用《中华人民共和国民法典》婚姻家庭编的解释（一）](https://www.court.gov.cn/fabu/xiangqing/282071.html)法释〔2020〕22号，2020年12月25日通过，2021年1月1日施行，采用公布初版第41、43、50、51、52、59条；未自动选择案件适用版本或判断跨时效力。

`recognition` 和 `recognitionSchoolSeparate` 并列第41条两种待复核读法，分别将非主观原因和不能维持正常生活适用于所有列举分支，或仅适用于后一个分支。`recognition_readings_disagree` 展示它们的可达分歧；这不是对法律的最终解释。`recognized` 是独立的外部认定，不能从“可以认定”直接推出。`claim` 要求婚姻存续、拒履、子女请求以及未成年或已认定不能独立生活的成年子女。年龄按整周岁输入。

`periodic`、`lump` 分别是已存在抚养费义务下的定期给付和有条件可一次性给付；`offset` 对无收入或下落不明允许考虑折抵，不保证财物存在或强制折抵。`agreement` 表示双方约定一方直接抚养并承担全部费用的协议类型，`agreementRejected` 同时要求明显不能保障费用及影响健康成长；未触发不等于必然支持。`surnameRefusal` 识别实际因改姓拒付的行为：成立表示两项事实成立，否定表示至少一项事实被否定，待核表示尚不能确定；未发生拒付不表示禁止规则不成立，`restoreSurname` 是擅改为继父或继母姓并引发纠纷时责令恢复原姓。事实和裁量均由外部确定。

输入三态为成立、否定、待核；输出否定仅指当前规则的该分支不成立，不是其他法律依据一律不支持。`*_spec` 是逐规则的全称定义等式；`claim_established`、`offset_established`、`agreementRejected_established` 分别刻画三项成立条件；`source_exact_1` 至 `source_exact_10` 绑定法源标识、版次、条款、款位及全文。各入口的 `*_positive_iff`、`*_negative_iff`、`*_unknown_iff` 分别给出成立、否定和待核的独立全称条件；这些等式只证字段自洽，不独立证明引文定位或效力。既有第49、53、58条模型和解释（二）第16、17条不由本稿替代，尤其第52条协议不当然排除解释（二）第16条但书请求，第17条的既往欠款主体另依其规则判断。解释（二）见[最高法原文](https://www.court.gov.cn/zixun/xiangqing/452771.html)。`civil_code_family_interp1` 是既有语料身份；本司法解释已列入仓库语料清单，模型使用已登记的语料身份；这不代表语义覆盖登记或 NormVerify 已完成。

本模型只固定原公布版文本，不含日期选择、后续条文变更或个案过渡规则。2025年施行的解释（二）另有第16、17条；其存在不能单独证明解释（一）相应条文被修改或废止。第41条的两个公式是候选文义，并非权威定性；旧复函未被本模型作为现行规则使用，其具体身份及现时效力须另核。已有版次登记不等于全部时期的有效性已确定。
