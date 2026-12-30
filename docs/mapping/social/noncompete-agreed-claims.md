# 已约定经济补偿时的竞业限制双向请求

模块 `CnLaw.Semantics.Social.Labor.NoncompeteAgreedClaims`，命名空间 `CnLaw.Semantics.Labor.NoncompeteAgreedClaims`。

[最高人民法院司法解释（一）全文](https://www.court.gov.cn/zixun/xiangqing/282121.html)（法释〔2020〕26号，2020年12月25日通过，12月29日公布，2021年1月1日施行）第37条规定，劳动合同或保密协议中约定竞业限制和经济补偿，在劳动合同解除时，除另有约定外，单位要求履行竞业限制，或者劳动者履行竞业限制后要求支付补偿，人民法院应予支持。第37条没有把“终止”写入其触发情形；相邻第36、38条则提及解除或者终止。

[司法解释（二）第21条](https://www.court.gov.cn/zixun/xiangqing/472691.html)（[全文第8页](https://www.ssf.gov.cn/portal/rootfiles/2025/09/01/1758444945387751-1758444945395746.pdf#page=8)）自2025年9月1日起施行，明文废止解释（一）第32条第1款，并规定此前解释与之不一致时以新解释为准；第13、15条另涉及限制的效力、合理范围及违约。第37条未被第21条明文废止，但这并不替代个案的时间及适用判断。

模型以已登记的语料身份 `labor_dispute_interp1` 绑定第37条第1款，不将司法解释冒充全国法律登记或整条核验覆盖。`claims` 对两方返回三态组合：已成立表示本模型的默认支持条件具备；否定仅表示不能依该默认规则推出支持，并非最终驳回；待核保留未知。约定存在、效力、内容及其对具体请求的影响由外部认定；不同请求可分别判断例外，模型不决定例外如何处理，也不决定补偿金额。

`claims_iff` 给出各分量全部要件，`both_iff` 给出同时支持的组合条件；`employer_independent` 和 `worker_independent` 说明对方请求或履行并非彼此的额外前提。`unknown_exception` 保留另有约定待核的情形，示例检验已履行、未履行、例外及身份错配。模型不是对事实或争议法律效力的认定。

| 条款 | 核验内容与边界 | 定理 |
| --- | --- | --- |
| 第37条 | 分别刻画双方请求的默认支持条件，以及同时满足的条件；双方请求路径相互独立，例外未定时保留待核。 | `claims_iff`、`both_iff`、`employer_independent`、`worker_independent`、`unknown_exception`、`claims_negated_iff`、`claims_undetermined_iff`、`restriction_unknown_witness`、`source_text_lock` |

`claims_negated_iff` 和 `claims_undetermined_iff` 对所有事实组合分别刻画两项实际输出的否定与待核，包括约定和例外待核；`restriction_unknown_witness` 防止将竞业约定待核偷换为未约定。`source_text_lock` 锁定原文，既有检查锁定法源身份、条款与版次。

[劳动合同法第23、24条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（2012年修正）规定补偿、人员范围及竞业限制最长期限，这些要件仍须另行判断。
