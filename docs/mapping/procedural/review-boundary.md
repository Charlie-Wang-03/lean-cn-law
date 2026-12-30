# 行政诉讼：重复处理、内部监督与实际影响

模块 `CnLaw.Semantics.Procedural.AdministrativeLitigation.ReviewBoundary`，命名空间 `CnLaw.Semantics.AdministrativeLitigation.ReviewBoundary`。

解释第一条第二款第（三）、（四）、（五）、（六）、（八）、（十）项分别输出排除信号；事实由审查者认定，不以文书名称代替。意见第十条第二句另查是否起诉、行为类型及是否设定权利义务；第十二条分别输出其立案条件信号，以及已有不予立案裁定时可以告知针对下级行为起诉的信号。第十条第一句的重复诉讼未建模。

`boundary_spec` 对九个字段给出全称等式；示例检查影响待核、重复处理、内部监督与告知。三态运算保留未知，已确定的否定条件可决定合取结果。各信号可同时成立；不能据此消解两份规范的适用关系，也不能由任一信号认定满足全部起诉条件。事实及其他条件由外部认定。

解释使用仓内既有 pending 标识；意见标识为临时 pending。法源正文、效力及衔接仍待正式复核。解释的主引文为第二款总领语，六项分别以 `2.3`、`2.4`、`2.5`、`2.6`、`2.8`、`2.10` 作为关联法源单独绑定；原文分别见[最高人民法院解释第一条](https://www.court.gov.cn/fabu/xiangqing/80342.html)和[意见第十、十二条](https://www.court.gov.cn/fabu/xiangqing/59772.html)。

`impact_independent_of_rights` 证明已起诉、层级监督和实际影响成立且未设定权利义务时，意见第十二条的局部立案条件信号仍成立；`no_suit_no_opinion12` 验证未起诉的否定分支。`interpretation_item_bindings` 固定六项位置与引文，不能代替外部法源核验。

[法释〔2026〕3号第八条及发布说明](https://www.court.gov.cn/zixun/xiangqing/498801.html)涉及超过起诉期限后的更正申请及特别规定例外，并提示区分重复处理与行政程序重开；本模型未处理这些条件，具体适用须另行审查。

`supporting_source_bindings` 逐项固定八条关联法源的规范名称、版本键、条号、款项路径及原文；主法源的原文与身份由 `source_identity` 固定。这些等式检验绑定，不能证明外部文本真实性或现行效力。
