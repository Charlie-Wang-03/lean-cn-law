# 民事证人未出庭和作证保证书

模块 `CnLaw.Semantics.Procedural.CivilProcedure.WitnessTestimony`，命名空间 `CnLaw.Semantics.CivilProcedure.WitnessTestimony`。

法源为[最高人民法院关于民事诉讼证据的若干规定](https://www.court.gov.cn/zixun/xiangqing/212721.html)（2019年修正，2020年5月1日施行）第68、71、76、77条，沿用 `spc-civil-evidence-2019` pending 键，不是正式登记的全国法号。第65条第2款仅作保证书内容转致的依据。第76条所引民诉法第73条为历史编号，[2023年修正民诉法](https://enipc.court.gov.cn/zh-cn/news/view-6231.html)对应第76条；该法既有模型不在此重复登记。

- `attendance` 和 `attendance_spec`：实际或视为出庭、双方同意且准许的路径、无正当理由未出庭证言的禁令分别判断。事实时点和证言相同，双方在场是视为出庭的必要条件；待核理由不作否。路径与禁令并列，许可和正当理由关系由法律人复核。
- `guarantee` 和 `guarantee_spec`：普通适用范围的签署宣读要求、正当不能宣读的书记员代读说明，以及明确拒签或拒读的不得作证和费用后果。仅在普通范围内判断后果；能力例外时后果待核，未签不等于拒签。拒绝后果不等于已经陈述的证言必被排除。
- `application` 和 `application_spec`：困难并申请替代方式时申请书记载义务，另列法定情形应当准许；不把应准许当作已经准许。
- `alternative` 和 `alternative_spec`：第77条字面上书面或视听方式签署，视听方式还宣读。与第71条能力例外和代读如何衔接未决，义务不代表履行或采信。

所有事实和法院判断由外部确定，三态的否定仅表示相应规则在给定范围内未触发，不意味着其他法律路径或证据采信。源码的引文是 pending 证据，尚未做正式语料投影及独立全文机器核验；后续修订、时际适用和在审重复由主会话核查。

`attendance_source_exact`、`guarantee_source_exact`、`application_source_exact`、`alternative_source_exact` 直接约束实际主法源的法律身份、版次键、条款和完整引文；前三项的 `*_supporting_exact` 约束全部实际关联法源及其顺序。它们是法源绑定证据，与上面的全称结果规格分开，不证明语料登记、时际效力或法律解释正确。输入未增加限制，待核事实仍保留三态。
