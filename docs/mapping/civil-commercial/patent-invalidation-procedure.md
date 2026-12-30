# 专利权利要求无效后的诉讼程序

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationProcedure`，命名空间 `CnLaw.Semantics.PatentInvalidationProcedure`。

依据《最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）》第2、3条及第4条，采用法释〔2020〕19号修正、自2021年1月1日起施行的文本。[最高法知识产权法庭全文](https://ipc.court.gov.cn/zh-cn/news/view-6238.html)。本解释尚未正式登记，`patent_infringement_interpretation_2` 只是待登记键，不是《专利法》编号或全国法投影。

- `dismissal` 针对每一权利要求判断诉讼主张及无效宣告，输出可裁驳依据，不决定法院是否裁驳。
- `refiling` 区分证据、撤销、生效与权利人身份。`limitation` 独立要求专利权人另诉及第二款所称生效撤销判决；`startDate_exact` 把有效送达日作为起点，不计算期限或届满日。
- `suspension` 前项要求明显违反与无法解释之间的因果、排除第4条情形以及因此请求无效，输出一般应中止的依据，例外由法院判断。后两项并列体现合理期限内未请求无效时，前述背景要件是否继续适用的两种待复核读法；不在此决定其法学正确性。
- `combined_established`、`combined_negated` 分别给每个组合输出的全称成立和否定条件；`status_pending` 补齐待核状态。否定仅表示本条依据未成立，不排除其他救济。

事实、期间合理性、第四条技术判断与法院裁量均由外部认定。跨期适用、后续废改、解释登记及条文投影仍须独立复核；本模型不处理专利法第26条不同版次的实质判断。
