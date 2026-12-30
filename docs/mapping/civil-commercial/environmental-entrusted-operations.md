## 环保设施委托运营与第三方治理共同侵权

模块 CnLaw.Semantics.CivilCommercial.Tort.EnvironmentalEntrustedOperations，命名空间 CnLaw.Semantics.Tort.EnvironmentalEntrustedOperations。

[最高人民法院关于审理生态环境侵权责任纠纷案件适用法律若干问题的解释](https://www.court.gov.cn/zixun/xiangqing/508041.html)原为法释〔2023〕5号，2023年9月1日施行。法释〔2026〕16号修改决定于2026年7月27日通过、8月15日施行，删除原第13条，现行第13条对应原第14条。本模型使用重新公布的第12条及第13条，不作为全国法主条登记。

第12条第1款以所属环保设施委托运营、合同履行中污染致他人损害及被侵权人请求为条件；第2款要求已依前款承担责任、第三方有过错并请求追偿。追偿数额不由模型确定。第13条分别判断指示违法排放、交付明显缺陷设施供运营并利用该设施违法排放、明显不合理价格交付污染物处置并违法排放，以及其他连带责任情形。兜底须有其他法律依据；明显程度、违法与共同侵权及因果等由审理者认定。模型把共同前提作为外部演绎假设，不将它说成解释第13条的逐字原文，也不代替时际适用判断。

`outcome_exact` 对三个输出给出完整三值表达式；`victim_iff`、`recourse_iff`、`joint_iff` 分别刻画成立要件。合取中明确排除一项会排除该分支，析取中任一分支成立即可成立；其他混合情况保留待核。否定仅说明本模型的相应条件不成立，不排除其他规范下的责任。

`disposal_without_facility` 说明第13条第3项不以第12条设施归属或委托运营为前提；`both_and_pending_recourse` 说明第12条第1款和第13条可以同时成立，而过错待核时追偿待核。`open_ground_pending`、`defect_pending`、`no_discharge_no_branch`、`no_performance_no_recourse` 固定兜底、明显程度、违法排放和承担责任后的边界；`locations` 固定解释键、版本与各款项位置。例子为假设事实，非真实裁判。

第13条引导语以整条路径 `0` 引用（引文只摘引导语），四项分别定位为第一款第1至4项 `1.1`、`1.2`、`1.3`、`1.4`。`locations` 锁定代码中这些位置；文字与位置是否符合官方文本须另行核验。

| 条款 | 模型与可证伪边界 | 定理 |
| --- | --- | --- |
| 第12、13条 | 三个结果的完整三值表达式 | `outcome_exact` |
| 第12条第1款 | 请求获支持的全部成立条件 | `victim_iff` |
| 第12条第2款 | 追偿获支持的全部成立条件；未承担责任时不支持追偿 | `recourse_iff`, `no_performance_no_recourse` |
| 第13条 | 共同前提与四项分支的成立条件 | `joint_iff` |
| 第13条第3项 | 处置污染物的情形不以设施归属为前提 | `disposal_without_facility` |
| 第13条第2、4项 | 缺陷或兜底待核、无违法排放的边界 | `defect_pending`, `open_ground_pending`, `no_discharge_no_branch` |
| 第12、13条 | 两项责任同时成立而追偿待核 | `both_and_pending_recourse` |
| 第12、13条 | 代码中来源版本和条款位置 | `locations` |
