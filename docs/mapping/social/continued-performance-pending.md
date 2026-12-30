# 违法解除后继续履行与工资：事实待核

模块 `CnLaw.Semantics.Social.LaborContract.ContinuedPerformancePending`，命名空间 `CnLaw.Semantics.LaborContinuedPerformancePending`。

法源：[最高人民法院关于审理劳动争议案件适用法律问题的解释（二）](https://www.court.gov.cn/fabu/xiangqing/472691.html)，法释〔2025〕12号，2025年7月31日公布，9月1日施行。标识 `labor_dispute_interp2` 是司法解释已有语料键，不是全国法律登记。

| 条款 | 对应定义及证明 | 边界 |
| --- | --- | --- |
| 第16条各项 | `grounds`、`grounds_established`、`grounds_negated`、`grounds_direct_spec` | 六项及各自例外；结果成立仅表示法院可以认定，不代表已经认定不能履行。 |
| 第18条第1款 | `wage`、`wage_established`、`wage_negated`、`wage_direct_spec` | 违法、能够继续履行及工资请求均成立；法定期间和正常劳动工资标准由外部核定，未计算金额。否定仅指本款条件不齐。 |
| 第18条第2款 | `fault`、`fault_established`、`fault_negated`、`fault_direct_spec` | 双方对于解除、终止均有过错；各自承担相应责任的具体内容及与第一款关系留待裁判。 |

`combined` 并列返回三项，不从第16条推定第18条的实际履行能力；`pending_characterization` 和各成立、否定规格共同刻画待核。`source_exact` 对法源键、版次、位置和完整引文作精确断言。实际事实、裁量、期间、工资标准和时际适用均须外部认定；未对法律漏洞作定性。

事实字段 `expiredDuringProceedings` 表示合同在仲裁或诉讼过程中期满；程序外期满不是该复合事实。`dissolutionNeededForMergerOrDivision` 表示因合并或分立需要解散，不能由两事同时发生推定；关联未明时为待核。`combined_components` 逐分量绑定公开组合与三个入口；成立、否定的全称刻画配合三态穷尽确定待核。`combined_source_order` 固定主引用及辅助引用顺序。
