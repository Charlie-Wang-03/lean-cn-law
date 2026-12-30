# 专利侵权停止请求与公益替代

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCessationPublicInterest`，命名空间 `CnLaw.Semantics.PatentCessationPublicInterest`。

模型 `CnLaw.Semantics.PatentCessationPublicInterest` 对《最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）》第26条作条件性形式化。[最高人民法院知识产权法庭公布的2020年修正全文](https://ipc.court.gov.cn/zh-cn/news/view-6238.html)；原解释法释〔2016〕1号，2016年1月25日通过、2016年4月1日施行。[法释〔2020〕19号修改决定](https://www.court.gov.cn/xinshidai/xiangqing/282641.html)2020年12月23日通过，2021年1月1日施行。版次键 `2020-12-23` 指修正决定通过日，不是首次施行日。检索未发现后续修改废止，但不表示已穷尽，个案需另核适用时间。

该解释未在基线正式语料登记，`patent_infringement_interpretation_2` 为待登记键，沿用在审专题的键，不是全国法编号。此处不主张全国法条覆盖、司法解释原文入库或 NormVerify 整条覆盖。

`Facts` 的侵权、请求、国家利益、公共利益和法院选择由外部认定。`rule` 两个分量依次为本条支持停止与判付相应合理费用的条件性依据；`components` 和 `negated_components` 对每项成立及否定给出全称要件，`output_pair` 固定完整返回顺序。未认定不自动等于否定。公益成立本身不使法院必选替代；替代需法院选择，费用数额与支付方式未建模。输出的否定仅表示本模型不能提供该条效果，不等于法院对全部请求作出否定判决。

第25条合法来源及使用者已付合理对价的停止请求例外由既有 `PatentLawfulSource` 模型处理；本模型没有设置排除该例外的事实，也不裁定第25条与第26条同时适用时的先后关系。侵权成立、公益判断、费用合理性、其他责任及不同版本的个案适用均待外部认定和法学复核；证明不是个案裁判。
