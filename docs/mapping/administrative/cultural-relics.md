---

## 文物保护法 · 发现报告、拣选移交与追缴

[文化和旅游部公布的《中华人民共和国文物保护法》](https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202503/t20250311_958788.html)（`cn_04_004`，2024年11月8日第二次修订，2025年3月1日起施行）。下列八条正文及标点与 `lexifina/china-law@8cfb75cf` 一致。
模块 `CnLaw.Semantics.Administrative.CulturalRelics.Discovery`，定理前缀 `CnLaw.Semantics.CulturalRelics.Discovery`。事实分成立、否定、待定。
第46条的报告客体、第76条的共同拣选单位和第91条的行为分支分别由 `reportObjectsMapping`、`sortingPartiesMapping`、`violationsMapping` 对照原文。`violationActions` 仅提取报告和交付动作，隐匿不报、拒不上交和违规移交的区别保留在本条模型中。时限、留用及疑似与严重程度的回归用匿名 `example` 检验。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 第46条第1、2款 | 建设工程、农业生产等活动中，单位或个人发现疑似文物也须保护现场并立即报告当地文物行政部门。文物属性未定时，国家所有及禁止哄抢、私分、藏匿的适用仍待定。 | `discovery_iff`, `discovery_status` |
| 第46条第1款 | 地方接报后赶赴现场以 86,400 秒为界，提出意见以 7 日为界。重要文物上报后，国务院文物行政部门自接报起 15 日内提出意见。三项均含界值，各测前后 1 秒或 1 日。 | `timely_iff` |
| 第76条 | 银行、冶炼厂、造纸厂、废旧物资回收单位与当地文物行政部门共同拣选掺杂在金银器和废旧物资中的文物。供银行研究所必需的历史货币可由中国人民银行留用。按实际合法留用排除移交，移交应获合理补偿。 | `jointSorting_iff`、`disposition_iff`、`jointSorting_status` |
| 第91条第（一）、（二）项 | 发现文物隐匿不报或拒不上交、违规未移交拣选文物，任一成立即追缴并警告。合法留用排除第二项。情节严重才罚款，严重性未定时仍可确定警告。 | `consequences_iff`、`sorting_fine_iff`、`lawful_retention_excludes_item_two`、`fine_bridge`、`consequences_status`、`sortingConsequences_status` |
| 第91条（补录） | 个人 500,000 至 5,000,000 分，单位 10,000,000 至 300,000,000 分，含两端，正额无交集。0 表示省略罚款，端点向外 1 分越界。 [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的命名空间 `CnLaw.Semantics.FixedFine.RelicTransfer`。 | `admissible_iff`、`edges1`、`edges2`、`common_positive_iff` |
| 第70、71条与第90条（补录） | 设立对方业态企业与实际跨业经营的列举差异，登记在第90条。 | [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `culturalRelics_art70_art90_establish_sanction_gap` |
| 第74条与第93条第（九）项（补录） | 购买记录义务与销售、拍卖罚则的列举差异，登记在第93条。 | [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `culturalRelics_art74_art93_purchase_record_gap` |

时限分项查询，输入已核定的整秒或法定日数，不推算起算日、顺延或“立即”。第76条的留用选择及第91条第一项中“发现文物”对拒不上交的限定待复核。仅未移交不足以断定违规。未建模第95条人员责任。既有线索 `175a9fddfda9`、`c699079bf8c2` 仅比较明列范围，不据此断言无法处罚。
