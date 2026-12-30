# 未届期股权转让：时间效力

模块 `CnLaw.Semantics.CivilCommercial.Company.CompanyEquityTransferTiming`，命名空间 `CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.CompanyEquityTransferTiming`。

`timingRule` 三个结果依次是进入原公司法等处理方向、按新法的受让人缴纳义务、按新法的转让人补充责任。第一个不是原法责任成立；后两项为否也不否定其他法律责任。`timing_components` 与 `timing_classification` 合并刻画全部输入及三态，复用 `art88TransferContributionLiability` 的第88条第1款实体结果；后两项可不同，例如受让人按期足缴。外部事实采用强 Kleene 三态，确定否定条件可决定合取结果。

分类中的 before / onDay / after 分别指转让行为严格早于、等于、晚于2024年7月1日；具体转让时点由外部认定。仅对批复施行后的新裁判给出前后路径；转让发生在2024年7月1日当天、批复施行前作出裁判或新公司法施行前终审后再审时，本模型的时间分类保持待核。某项结论的其他必要条件若已否定，该结论仍可被排除。后者不否认时间效力规定第七条的独立规则。原法具体责任、公平处理、程序适用和事实认定由法院判断。

[时间效力规定](https://www.court.gov.cn/zixun/xiangqing/436481.html)（法释〔2024〕7号，2024-06-27通过，2024-07-01施行）第4条总领及第（一）项、第7条、第8条；[批复](https://www.court.gov.cn/zixun/xiangqing/450831.html)（法释〔2024〕15号，2024-12-24通过并施行）无条号正文；[公司法](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html)（2023-12-29修订）第88条第1款。解释使用 pending 身份，不作全国法投影。后续批复仅排除与之不一致的此前司法解释；不认定整条或整部规定失效。

`public_components_spec` 用独立三态真值表对真实公开入口逐分量作全称约束；`reading_locked` 固定完整阅读记录及引用顺序。这里的转让时点不能用出资到期日或起诉日替代；是否逾期足额是独立事实，模型没有从转让日期推算到期日，也没有把起诉时间作为转让时间。`postReplyNewDecision` 是对批复已施行且属于新裁判的外部程序分类，并非从起诉日期自动推断；批复于2024年12月24日施行，具体程序适用须另行复核。司法解释两个身份均为 pending，尚无独立固定全文与投影认证，第四条第一项的 `1.1` 定位须在登记后复验。

`entity_facts_complete` 对所有输入固定实体桥接的四个字段：未届期与未足额事实原样传递，另两项保持待核；它不扩大本专题的责任结论。`retrial_source_complete` 独立固定再审范围自身的法源全称、版本、条款、位置和引文，与 `reading_locked` 固定的时际规则支持材料分别校验。两项均不增加输入前提。
