# 施行前合同解除与非金钱债务履行不能

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.ContractTemporalRemedies`；命名空间 `CnLaw.Semantics.CivilCodeTimeEffect.ContractTemporalRemedies`。

《最高人民法院关于适用〈中华人民共和国民法典〉时间效力的若干规定》（法释〔2020〕15号，2020年12月14日通过，2021年1月1日施行）第十条、第十一条分别转介民法典第五百六十五条第二款和第五百八十条第二款。司法解释使用语料已登记的身份 `civil_code_time_effect`；这不代表已完成逐条机器投影。[司法解释公告](https://www.court.gov.cn/zixun/xiangqing/282051.html)；[民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)。

`article10` 判断施行前未通知而直接起诉、依法主张解除；不包括直接申请仲裁的过渡转介。`article11` 将三种除外情形并列，并要求该情形导致合同目的不能实现和当事人请求终止。两项还输入施行后尚未审结的一审或二审、施行前终审再审状态。输出仅为各条所规定转介的三态判断：不成立只表示未由本模型得出该条转介，待核并非否定。第五条再审限制和第二十八条第二款的案件范围需结合其他规则作独立法律判断。

`referral_source_positions` 固定两个模型及合并模型的法源身份、版次、条与款，包括民法典及程序辅助条款；它只核对模型记录的定位，不证明引文抽取或法律适用。`combined_established` 和 `combined_negated` 分别刻画两项输出成立和否定的全部输入条件；结合三态类型可确定待核状态。请求不等于确认、送达或法院、仲裁机构裁量后实际终止；违约责任不因此当然消失。具体事实、因果和法律认定由外部完成。当前草稿尚缺裁判和救济路径模型及完整法源绑定，不能作为完成的正式模型。

| 条款 | 核验范围 | 定理 |
|---|---|---|
| 时间效力规定第十、十一条 | 法源身份、版本与条款位置；两项转介各自成立及否定的全部模型条件；不判断实际解除或终止。 | `referral_source_positions`, `combined_established`, `combined_negated` |
