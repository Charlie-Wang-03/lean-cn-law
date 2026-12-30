# 离职经济补偿协议的有效认定与撤销请求

[最高人民法院关于审理劳动争议案件适用法律问题的解释（一）](https://www.court.gov.cn/fabu/xiangqing/282121.html)第三十五条两款，法释〔2020〕26号，2020年12月25日通过、12月29日落款，2021年1月1日起施行；所引官网页面发布时间为2020年12月30日。[解释（二）第二十一条](https://www.court.gov.cn/zixun/xiangqing/472691.html)自2025年9月1日起明确废止解释（一）第三十二条第一款，并规定不一致时以解释（二）为准；此不等于已穷尽其他后续变化。个案时间适用须另核。

模块 `CnLaw.Semantics.Social.Labor.SeparationAgreement`，命名空间 `CnLaw.Semantics.Labor.SeparationAgreement`。法源以已登记语料键 `labor_dispute_interp1` 和语料版别日期定位，不是全国法登记，不声明全国法整条覆盖或 NormVerify 核验。

| 款 | 形式化含义 | 公开定理 |
|---|---|---|
| 第一款和第二款 | 第一款要求协议属于条款所述范围，不违反法律、行政法规强制性规定，且欺诈、胁迫、乘人之危分别不存在；第二款要求同一范围的协议存在重大误解或显失公平，且当事人请求撤销。第一款条件不成立不意味着协议无效；未请求不代表重大误解或显失公平事由不存在，但本模型第二款撤销请求支持条件为否定。 | `components`、`negated_components`、`pending_components`、`branches` |
| 第一款和第二款 | 检验模型记录的法源身份、版别、条款及原文。 | `source_checks`、`exact_quotations` |

`combined` 按第一款、第二款顺序给出各自状态；`components`、`negated_components` 全称列出每一分量的成立与否定条件，`pending_components` 根据三态穷尽刻画待核。事实和请求均须外部核定；待核不等于否定。`branches` 包含两项并行成立、胁迫成立但显失公平待核、未请求撤销三个例子。并行输出并非最终效力裁判；撤销权主体、期间、程序、最终后果和两款的时间先后均须另行审查。模型未把第一款的欺诈、胁迫、乘人之危自动转化为第二款的撤销事由，也未把强制性规定违法直接认定无效。
