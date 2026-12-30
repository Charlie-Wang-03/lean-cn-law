# 森林资源流转：手续、竞争与救济（草稿）

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.ForestResourceTransfer`，命名空间 `CnLaw.Semantics.CivilCommercial.RuralLand.ForestResourceTransfer`。

法源：《最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释》第3条第1、2款和第7条第1款第1—3项、第2款，[2026年修正后全文](https://www.court.gov.cn/zixun/xiangqing/508041.html)，[2022年原始公布](https://www.court.gov.cn/zixun/xiangqing/362311.html)。2026修正自8月15日起施行，个案时间适用另核。法源以 pending 键标识，并非全国法编号或机器整条核验。

`procedureRule` 的三个结果依次为特定无效理由不予支持、解除请求依法支持、违约责任请求依法支持；不推定合同有效、权利取得或者违约。`competitionRule` 五个结果依次为登记、未登记且争议前合法占有使用并大量投入、无前两项且生效在先的候选条件，以及未取得者解除和违约责任请求的条件。`procedure_components` 和 `competition_components` 分别精确刻画各项成立条件；三态否定或未定不是对合同或权利作实体否定。

竞争规则目前逐人输入汇总事实，并不从全体受让人计算“均未登记”“无前两项”或并列与唯一取得，也未强制事实之间一致。相同条件多人时不能据此选择唯一胜者。请求、因果、合法性、投入大小、违约、法律适用以及具体救济均由外部认定。`procedureRule_sources`、`competitionRule_sources` 固定实际主辅法源的全名、版次、条款和原文；`procedure_all_statuses`、`competition_all_statuses` 全称约束八个实际输出的三态表达式。其本身不证明官方语料真实性，也不计算受让人集合。尚需建立候选集合及一致性约束、独立三态分类与例证后再审；不得声称已完整建模第7条。

第7条第1款引文以实际换行分隔总述和三项，未保留网页排版缩进；法源定理固定此分段文本，但其与官方文本的一致性仍须外部核验。
