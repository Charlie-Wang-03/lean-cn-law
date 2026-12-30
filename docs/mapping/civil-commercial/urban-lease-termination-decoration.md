# 城镇房屋租赁解除或届满后的装修处理

模块 `CnLaw.Semantics.CivilCommercial.Contracts.UrbanLeaseTerminationDecoration`，命名空间 `CnLaw.Semantics.CivilCommercial.UrbanLeaseTerminationDecoration`。

法源为[最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释](https://www.court.gov.cn/zixun/xiangqing/282621.html)（法释〔2009〕11号，经法释〔2020〕17号修正，2021年1月1日施行），第八、九、十条。法源键 `.pending "urban_house_lease_interp"` 沿用仓内既有用法，不是全国法登记或正式语料登记。适用范围及跨时效力须另行判断。

模型以一项装修和已核定本解释适用为前提。第八条分别输出未附合物的拆除权限，以及实际拆除致损时的恢复义务；另有约定只影响前者默认路径，约定的具体效果另核。第九条以解除、已附合、无处理约定为共同条件：分别输出出租人违约导致解除时残值请求支持、承租人违约导致解除时该请求不支持、出租人同意利用时适当补偿、双方违约时依过错分担、不可归责双方且无法律另有规定时公平分担，以及法律另有规定的转介。利用补偿不以残值请求成立为条件。第十条在届满及无另有约定时输出该费用补偿请求不支持；有约定时只排除该默认路径。

`Facts` 中三种约定分别对应拆除、解除后附合物处理及届满补偿，不能互相替代。原因是外部认定的“导致解除”事实，四项独立输入：未查明不得推断其他原因；即使输入相互冲突，输出也并列保留，不由程序选定。`damage` 表示实际拆除造成房屋毁损。成立、否定、待核分别是对应路径成立、该路径条件不成立、证据不足；否定不等于相反实体结论。补偿额、利用价值、剩余租期残值、过错比例、公平原则及约定效力由外部认定，法律另有规定的内容和适用范围亦须另核。这里不处理合同无效时第七条现值损失。

`remove_exact`、`restore_exact`、`support_exact`、`reject_exact`、`reuseCompensation_exact`、`faultSharing_exact`、`fairSharing_exact`、`otherLawRoute_exact`、`expiryReject_exact` 分别对各输出给出全称成立与排除条件；`pending_iff` 配合这些规格刻画待核。`source_texts_exact` 绑定全部引文、条款位置、法源和版次。证明是模型内部性质，不代替法学复核。

| 条款 | 核验内容 | 定理 |
| --- | --- | --- |
| 第八条 | 未附合物的拆除与实际拆除致损后的恢复分别判断。 | `remove_exact`、`restore_exact` |
| 第九条第一项 | 出租人违约导致解除时的残值损失请求。 | `support_exact` |
| 第九条第二项 | 承租人违约导致解除时的请求与同意利用补偿分别判断。 | `reject_exact`、`reuseCompensation_exact` |
| 第九条第三项 | 双方违约导致解除时按过错分担。 | `faultSharing_exact` |
| 第九条第四项 | 不可归责双方时的公平分担及法律另有规定的转介分别判断。 | `fairSharing_exact`、`otherLawRoute_exact` |
| 第十条 | 届满时附合装修费用补偿请求的默认路径。 | `expiryReject_exact` |
| 法源关联 | 固定上述原文、条款位置、待登记身份与版本。 | `source_texts_exact` |
| 三态辅助证明 | 任意事实值未成立也未否定，当且仅当其待核。 | `pending_iff` |
