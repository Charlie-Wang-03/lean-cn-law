# 一般保证债务诉讼时效起算

模块 `CnLaw.Semantics.CivilCommercial.Contracts.GuaranteeLimitationStart`，命名空间 `CnLaw.Semantics.Contracts.GuaranteeLimitationStart`。依据最高人民法院[担保制度解释](https://www.court.gov.cn/zixun/xiangqing/282721.html)（法释〔2020〕28号，2021年1月1日起施行）第二十八条。司法解释使用已登记的语料身份 `civil_code_security_interp`，不代表逐条机器核验已完成。

`rulingRule` 以指定裁定送达债权人日为候选日；`yearRule` 在一年内未作指定裁定、法定一年已届满且保证人未证明仍有可执行财产时计算公历周年；`provisoRule` 在及时起诉或仲裁、债权人证明但书情形及知悉条件成立时使用知道或应当知道日。`combined` 将三项并列，不决定竞合。`ruling_spec`、`year_spec` 和 `proviso_spec` 分别限定三个组合出口；`resolve_classification` 列明结果类型。事实未查明、日期缺失或无效时不能产生确定日期。

仅计算路径候选，不判断责任或诉讼时效届满。公历周年使用末日截取规则，闰日、节假日、跨版本适用和裁定送达与周年交错时的竞合均须独立法学复核；证据及裁定事实由外部认定。旧民诉法条号与现行条号对应亦待核。

| 条款 | 核验范围与边界 | 定理 |
| --- | --- | --- |
| 第28条第一款第一项、第二项及第二款 | 三条候选路径分别输出，日期和事实未明时保留待核；不判断竞合。 | `ruling_spec`、`year_spec`、`proviso_spec` |
| 结果形式 | 结果可以是排除、待核或具体日期，不据此判断实体责任。 | `resolve_classification` |

`yearElapsed` 是外部认定的法定一年是否已经届满，与收到申请书的公历周年计算分开；未届满时该时点的周年路径排除，事实未定时保留待核。这不意味着将来永远排除。公历计算不自动处理节假日顺延，也不自动裁定民法典期间规则在该起算节点的适用。

`ruling_outcomes`、`year_outcomes`、`proviso_outcomes` 对组合出口的每一项分别给出排除、待核与指定日期的逐事实充要条件；日期必须有效。四个来源锁定定理固定已登记的解释身份、通过日期、条款位置及原文，`combined_source_order` 固定总起之后依次引用第一项、第二项和第二款。条内位置仍需独立结构证据核验。

| 核验内容 | 定理 |
| --- | --- |
| 送达、周年与但书各自的三态事实条件 | `ruling_outcomes`、`year_outcomes`、`proviso_outcomes` |
| 法源原文及引用顺序 | `combined_source_locked`、`rulingRule_source_locked`、`yearRule_source_locked`、`provisoRule_source_locked`、`combined_source_order` |
