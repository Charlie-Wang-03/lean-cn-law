## 未收到股东会通知，何时还能请求撤销决议？

模块 `CnLaw.Semantics.CivilCommercial.Company.ResolutionRemediesExactPeriod`，命名空间 `CnLaw.Semantics.CompanyLaw.ResolutionRemedies`。

《公司法》（2023 年修订，2024 年 7 月 1 日施行）第 26 条第 2 款。沿用 `art26ResolutionRevocable` 的法源，以 `omittedCalendarTiming` 衔接 `timing`。仅适用于已确认未被通知参加股东会的股东，不判断决议瑕疵、诉权主体或日内截止时刻。知悉日指经核定的知道或应当知道之日。

| 场景 | 结果 | 定理 |
|---|---|---|
| 日期非法或先后矛盾 | 非法日期返回未知，知悉早于决议或晚于请求表示事实矛盾 | `omittedCalendar_invalid`、`omittedCalendar_order` |
| 知悉日已查明 | 决议日起一年与知悉日起六十日均未超过，才在期内，末日可请求 | `omittedCalendar_known` |
| 知悉日未查明 | 一年上限已过则逾期，否则待补证 | `omittedCalendar_missing` |

期间按公历从次日计数，无对应日取月末。沿用旧接口允许事件当日请求。调用方传入 `StatutoryHolidayCalendar.classify` 和两个独立的末日顺延策略（先一年、后六十日）。未过原末日无需查历。已过时按所选策略计算，缺历或冲突不能据以推定逾期，另一期间已确定逾期则足以排除。未新增条文覆盖。

例如 2027-03-01 作出决议，2028-03-01 请求撤销。不顺延时，2027-12-31 知悉已逾期，2028-01-01 知悉正好赶上两个末日（`omittedCalendar_leap_crossing`）。若两个末日同为模拟休假日，次日请求须两项均顺延才在期内（`omittedCalendar_rollover`）。另见闰日夹至月末、缺历与冲突的检验 `omittedCalendar_february`、`omittedCalendar_missing_schedule` 和一般证明 `omittedCalendar_partial`。

原文核对另含第一款普通股东的六十日。三条抽取记录分别由 `ordinaryProjection`、`discoveryProjection` 和 `extinctionProjection` 核对。`resolutionLimit_sources` 证明第二款两段拼回原模型依据。全文 181 个实质字符均有映射，抽取引文只覆盖 95 个，第一款事由与轻微瑕疵但书未完整摘录。整条核验仍为部分通过。
