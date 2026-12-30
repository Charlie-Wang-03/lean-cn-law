## 《民法典》第 574 条第 2 款提存物领取权五年期间的精确公历入口

模块 `CnLaw.Semantics.CivilCommercial.Contracts.PerformanceDepositExactPeriod`，命名空间 `CnLaw.Semantics.PerformanceDepositExactPeriod`。

《中华人民共和国民法典》（`cn_03_001`，2020-05-28 通过，2021-01-01 施行）第 574 条第 2 款规定债权人领取提存物的权利自提存之日起五年内不行使而消灭。本模块不改动旧模块 `CnLaw.Semantics.PerformanceDeposit` 的 1826 日近似接口，新增不带固定日数默认值的精确入口：由 `TimePeriod.computePeriodEnd` 按公历五年（自提存日次日起算、到期月对应日或月末日届满）计算最后一日，并依第 203 条处理末日法定休假日顺延；日期非法或休假日历缺失时保持未知。

| 依据 | 输入与计算 | 可核验的定理 |
| --- | --- | --- |
| 第 574 条第 1 款但书 | 法条引句逐字绑定原文；拒绝领取义务仅当债务人已提出要求、债权人负有到期债务且既未履行债务也未提供担保时触发，“已提供担保未履行”“已履行未担保”两象限均不触发，判定与旧模块 `depositOfficeMustRefuse` 一致。 | `article574P1RefusalClauses_contrast` |
| 第 574 条第 2 款、第 203 条 | `depositClaimExactModel` 接收提存日、领取行使日与休假日历，按公历五年跨度与末日顺延判定 `.excludedStartOrPrior`、`.alive` 或 `.extinguished`；入口与定义一致。 | `depositClaimExactModel_adapter`、`depositClaimExactModel_sound` |
| 第 574 条第 2 款 | 任一已提供日期无效时返回 `.unknown .invalidDate`；日期合法、提存日与领取日均已知但五年期间计算返回任意未知原因时，公开入口原样传播该原因。 | `depositClaimExactModel_invalid_date`、`depositClaimExactModel_final_unknown` |
| 第 574 条第 2 款 | 提存日 `2023-03-11`、行使日 `2028-03-11` 的五年跨度为 1827 日，当日领取权仍存续；次日已消灭。旧模块 1826 日近似会提前一日认定消灭。本算例传入 `.noRollover`，仅比较未顺延的公历跨度，不适用第 203 条末日顺延（按默认 `.rolloverToNextWorkday`，届满日 `2028-03-11` 星期六顺延至 `2028-03-13`，`2028-03-12` 与 `2028-03-13` 均存续）。 | `depositClaimExactModel_leap_year_divergence` |
| 第 574 条第 2 款 | 提存日 `2097-01-01` 跨 2100 年非闰年，五年期间末日为 `2102-01-01`（共 1825 日）；`2102-01-02` 精确入口已消灭，但旧 1826 日近似因起算日加 1826 日正好为该日而误认存续。本算例传入 `.noRollover`，仅比较未顺延的公历跨度，不适用第 203 条末日顺延（按默认 `.rolloverToNextWorkday`，`2102-01-01` 星期日顺延需查 `2102-01-02`，该日期超出回归夹具 2000–2045 年范围，返回 `.unknown .missingHolidayData`）。 | `depositClaimExactModel_nonleap_century_divergence` |
| 第 574 条第 2 款、第 203 条 | 提存日 `2024-05-01` 的五年届满日 `2029-05-01` 在回归日历中为法定休假日，顺延至 `2029-05-02`：当日行使仍存续，次日已消灭。该回归日历仅将 `2029-05-01` 设为休假日、`2029-05-02` 为假设工作日；国务院第 795 号令自 2025 年 1 月 1 日起将 5 月 2 日也列为假日，实际适用应以当年官方放假安排为准。 | `depositClaimExactModel_may2029_rollover` |
| 第 574 条第 2 款、第 203 条 | 上述 2029 年算例在日历缺少 `2029-05-01` 时返回 `.unknown .missingHolidayData`，不静默回落到固定日数。 | `depositClaimExactModel_missing_calendar` |

旧模块 `CnLaw.Semantics.PerformanceDeposit` 保留原有日序近似字段、第 574 条第 1 款拒绝领取与第 2 款但书取回权接口；需要精确公历五年期间及末日节假日顺延时，应使用本模块的精确入口。为满足 NormVerify 对第 574 条整条原文覆盖的要求，本模块另以四个枚举投影分别绑定第 574 条第 1 款前句、第 1 款但书、第 2 款前句与第 2 款但书，供原文—规范要素逐句核验；精确期间的公开入口与定理仍只判定第 2 款前句五年期间，不改变拒绝领取与债务人取回权的旧模块接口。本分片未新增或修改法条原文，也未登记 `data/semantic_coverage` 覆盖分片。
