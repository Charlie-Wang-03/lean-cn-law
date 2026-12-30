模块 CnLaw.Semantics.Procedural.CivilProcedure.AnnouncementServiceDates，命名空间 CnLaw.Semantics.CivilProcedure.AnnouncementServiceDates

# 公告多渠道发布的发出日

[最高人民法院关于适用《中华人民共和国民事诉讼法》的解释](https://www.court.gov.cn/fabu/xiangqing/353651.html)第 138 条（法释〔2015〕5号，2022 年第二次修正，自 2022 年 4 月 10 日施行）规定以最后张贴或刊登日为发出日；有特殊方式要求时依要求进行，住所地张贴应记录张贴过程。`cpl-spc-2022` 是待登记身份，并非全国法律正式编号或原文投影已完成的证明。

`issue_iff` 要求事件完整、日期核实并取非空事件集的最大日期。`combined_iff` 只刻画发出日为 `some d` 的四项组合；`combined_all` 对所有输入包括发出日为 `none` 给出组合等式。`recording_iff` 刻画条件履行的成立与否定，`recording_undetermined_iff` 刻画待核；住所张贴未核且记录未核或未履行，不能自动当作没有义务。记录缺失不直接决定送达效力。

`calendarEnd` 只在公历日期序号等于确定的发出日时调用通用期间内核：发出日缺失或与公历序号不匹配均返回外层 `none`；匹配后才计算，内部仍可能因无效日期返回未知。起算日是否计入、是否顺延均为外部输入。30 个自然日且不顺延时不读取日历，即使日历全缺失或冲突也可得到确定日期；无效日期仍未知。选择顺延时，从原始末日开始查日历：遇工作日确定该日，遇休假日逐日向后查；实际读到缺失或冲突分别返回对应未知，连续休假超出 60 次前进的搜索上界返回耗尽未决，日期无效也未决。外层 `none` 与内层未知不同。[《中华人民共和国民事诉讼法》（2023 年修正）](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)第 85 条的期间规则与第 95 条国内公告三十日如何衔接及其适用，仍须解释与个案核实；所算日期不是送达效力结论。第 139 条公告内容、第 140 条简易程序限制须另行判断，不因发出日确定而自动满足。本专题不声称完整覆盖上述相邻条文或已完成解释登记。

| 定理 | 核验内容 |
| --- | --- |
| `issue_iff` | 完整且核实的非空事件集取最后日期。 |
| `combined_iff`、`combined_all` | 前者仅限 `some d`，后者覆盖包括 `none` 在内的所有组合。 |
| `recording_iff`、`recording_undetermined_iff` | 记录条件履行的成立、否定和待核条件。 |
| `calendarEnd_iff`、`calendarEnd_none_iff` | 试算连接和外层缺失的充要条件。 |
| `calendarEnd_noRollover_schedule_independent` | 不顺延时结果不依赖日历。 |
| `calendarEnd_rollover_raw`、`calendarEnd_rollover_first_day` | 顺延委托内核及首个查询日的工作日、缺失、冲突分支。 |
| `candidateEnd_sources_exact`、`calendarEnd_sources_exact` | 分别固定解释及民诉法的身份、版本、条款与款项组合。 |
| `candidateEndModel_expected`、`calendarEndModel_expected` | 对所有输入，模型实际结果分别等于候选期限与日历函数的结果。 |
