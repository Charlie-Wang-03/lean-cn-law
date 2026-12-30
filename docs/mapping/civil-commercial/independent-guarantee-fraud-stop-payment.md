# 独立保函欺诈止付（未完成候选）

模块 CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment，命名空间 CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment。

《最高人民法院关于审理独立保函纠纷案件若干问题的规定》法释〔2016〕24号，2016年12月1日施行；此处引用2020年12月23日修正本。`spc-fashi-2016-24` 是 pending 自定义键，不是全国法登记或 NormVerify 投影。版本效力和适用仍需独立复核。

- `fraud` 将第12条五项并列，各项构成事实和法律评价由外部认定。
- `application` 表达第13条申请主体、发现、阶段和管辖；不决定是否获准。
- `stop` 依次表达第14条第1款必要条件、第3款善意付款及同一开立人追偿保函的例外、第2款单纯违约，以及第20条实体判决条件。必要条件成立不自动获准；待核不等于不存在；不推定两个证明标准相同。
- `procedure` 的解除条件使用 `timelyLawfulFraudClaimOrArbitration`：必须是三十日内依法提起的独立保函欺诈纠纷诉讼或申请仲裁。逾期行为本身不能将这一事实置为成立；期限内行为时间待核时仍为待核。其他输出为受理后的书面裁定、止付后立即执行、收到复议申请后的审查询问。输出是规范触发状态，非法院实际行为。
- `review` 对第17条分别给出复议申请条件、复议期间不停止执行、收到复议后的审查询问；资格、异议、法院、期间和收到与否均为外部事实。`review_no_suspension_spec` 等绑定各输出；原 `procedure.reviewPending` 仍未参与原入口。
- `withinCount` 仅比较已经依法确定的计期序数，例子覆盖48、30、10及其下一单位；**未接入第16条程序入口**，也不计算日历、法定假日、期间起算日或顺延。因此不能声称期限已被完整形式化。第16条48小时自受理后起、30日自止付裁定作出后起；第17条申请复议十日自裁定书送达之日起，审查十日自收到复议申请后起；具体计期留待后续法学复核与实现。

`fraud_spec`、`application_spec`、`necessary_spec`、`exception_spec`、`breach_spec`、`judgment_spec` 及各程序分量定理约束现有结果。期内起诉事实为否、待核、是分别得到解除成立、待核、否定。各入口的主法源和援引法源现在有完整身份、版次、条款位置与引文的定理，援引顺序也固定；这些定理与结果的全称规格分开，不能证明引文与官方原文一致。全面变异检验未完成，不能替代独立法学复核或正式流水线。法院裁量、证据和法律事实由外部认定。

来源：[最高法院2016年公布文本](https://www.court.gov.cn/zixun/xiangqing/31291.html)；[2020年修正文本官方转载](https://www.quanzhou.gov.cn/zfb/xxgk/zfxxgkzl/fgwj/sfjs/202110/t20211022_2638134.htm)。另参见[最高法院2020年修正决定及重新公布全文](https://www.court.gov.cn/fabu/xiangqing/282631.html)；后续修订及具体案件的时间适用仍须复核。

`reviewCounted` 将依法确定的申请日序数接入 `review`。第一输出保留审查询问义务的触发状态（是否收到申请）；另列的第二输出只表示已收到申请且所给审查时点处于十日内。收到已成立时，第十一日的义务触发状态仍成立、期限状态为否定；日序数未知时义务触发状态仍成立、期限状态待核。期限状态不表示义务消灭或法院实际履行。模型不计算日期、起算日、假日或顺延。第十七条第二款是相关输出的援引来源；`review_counted_obligation_spec`、`review_counted_late_distinction`、`review_counted_unknown_distinction` 刻画上述区别。
