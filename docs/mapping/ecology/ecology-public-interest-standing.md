# 生态环境民事公益诉讼：社会组织资格（部分草稿）

模块 `CnLaw.Semantics.Ecology.EcologyCodeBook1.PublicInterestStanding`，命名空间 `CnLaw.Semantics.Ecology.EcologyCodeBook1.PublicInterestStanding`。

司法解释第二次修正版第2、3、4、5条及第8条第（三）项：[最高人民法院公布全文](https://www.court.gov.cn/fabu/xiangqing/508041.html)。法源键 `spc-eco-civil-public-interest-2015` 是待登记标识，不是全国法律登记。该版自2026-08-15施行；跨时适用另核。

`rules` 五个输出依次为列明登记路径、专门从事的列明路径、案件关联、第五条无违法记录的肯定路径、第八条第（三）项中两种完整报告书路径的材料组合。前三者的否定仅表示所建路径要件未满足，不能推断开放列举之外的组织或机关不具资格；第五条同理不反推最终资格。材料组合否定只排除所建的两种整体路径，不排除逐年混用等尚待核的其他可能。

`eventMatch` 分别考察时间、主体、业务、违法、关联和处罚；`known_penalty`、`clean_iff`、`clean_negated_iff` 区分已知符合条件的处罚和搜索不充分。`outputs`、`components_established`、`components_negated`、`output_pending` 固定组合输出及其状态分类；`sources_exact` 固定全部引用。事实和裁量均由外部认定，材料不等于事实。

本稿不计算公历五年、连续活动五年、报告逐年覆盖或端点，不作最终受理及救济结论。类别、机关细分、案件风险与其他受理条件未建模，不能用于正式判断；完整待办见交接记录。
