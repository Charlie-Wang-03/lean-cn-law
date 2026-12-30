# 夫妻共同房屋擅自处分与离婚赔偿

模块 `CnLaw.Semantics.CivilCommercial.Family.SpousalHomeDisposition`，命名空间 `CnLaw.Semantics.Family.SpousalHomeDisposition`。

[最高人民法院关于适用《中华人民共和国民法典》婚姻家庭编的解释（一）](https://www.court.gov.cn/fabu/xiangqing/282071.html)（法释〔2020〕22号，2020年12月25日通过，12月29日公布，自2021年1月1日起施行）第二十八条第1、2款。模型固定公布初版，个案跨时适用和后续变更须另核。

第1款规定，未经配偶同意出售夫妻共同房屋，第三人善意购买、支付合理对价并办理不动产登记时，另一方追回房屋的请求不予支持。模型分别核定对价合理与支付，不将待核当成否定；该结论不判定合同效力或其他请求。第2款规定，擅自处分共有房屋造成另一方损失，离婚时另一方请求赔偿损失的，应予支持；损失及因果关系须另证，不预定数额，也不以买受人善意或登记为额外要件。

`combined_established`、`combined_negated` 和 `combined_pending` 分别完整刻画组合结果各分量的三态；顺序为追回请求不予支持、赔偿请求应予支持。否定表示本款特定结论的条件未满足，并非相反裁判。两组事实独立输入，同案事实及其关联需要单独核实。`both_available`、`no_registration`、`no_payment`、`pending_good_faith`、`no_loss` 是抽象见证，不代替案件事实或法院裁断。

该解释使用语料标识 `civil_code_family_interp1`，不是全国法条登记；本专题不宣称《民法典》第311条的整条覆盖或逐条原文核验完成。对善意、损失及其他规范的竞合仍需法学复核，尤其应结合[婚姻家庭编解释（二）第七条](https://www.court.gov.cn/zixun/xiangqing/452771.html)及其适用条件另行判断。
