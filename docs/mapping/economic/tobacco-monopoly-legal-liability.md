---

## 烟草专卖法｜法律责任、行政救济与附则

[《中华人民共和国烟草专卖法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html)（`cn_05_010`，2015-04-24 第三次修正并施行）。[语义模块](../../../CnLaw/Semantics/Economic/TobaccoMonopoly/LegalLiabilityAndProcedures.lean) `CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures`，命名空间 `CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures`。

| 条款 | 模型与可核验结论 | 公开定理 |
| --- | --- | --- |
| 第 28 条 | 擅自收购烟叶由烟草主管部门处以罚款并按查获地省级主管部门出具上年度均价的 70%（精确整数分）必行收购；数量巨大的没收烟叶和违法所得。 | `art28_penalty_and_price_iff` |
| 第 29 条第 1、2 款 | 第 1 款无证或超量运输处以罚款并可裁量按 70% 收购，情节严重没收专卖品和违法所得；第 2 款承运人处罚以主观“明知”为必要前提（第 3 款见 `QuantityLimits`）。 | `art29p1_transport_penalty_iff`、`art29p2_carrier_scienter_iff` |
| 第 30 条 | 无证生产烟草制品责令关闭并必处罚款，无证生产四类辅助品责令停止生产且罚款为裁量“可以并处”，显性证出两款罚则不对称。 | `art30_product_vs_auxiliary_asymmetry` |
| 第 31 条 | 无批发证经营烟草制品批发业务，由烟草主管部门责令关闭或停止经营、没收违法所得并处罚款。 | `art31_unlicensed_wholesale_iff` |
| 第 32 条 | 无零售证经营烟草制品零售业务，由工商行政管理部门责令停止经营、没收违法所得并处罚款。 | `art32_unlicensed_retail_iff` |
| 第 33 条 | 工商行政管理部门分别处罚无注册商标产销（第 1 款）及假冒注册商标产销的停止侵权、赔偿损失与可并处罚款，构成犯罪追究刑责（第 2 款）。 | `art33_trademark_liability_iff` |
| 第 34 条 | 非经省级工商行政管理部门指定而印制烟草制品商标标识（违反第 20 条），由工商行政管理部门销毁标识、没收违法所得并处罚款。 | `art34_illegal_printing_iff` |
| 第 35 条 | 倒卖烟草专卖品按构成犯罪与情节轻微不构成犯罪（工商没收并可罚款）分流，第 2 款工作人员职务便利犯前款罪从重处罚。 | `art35_reselling_liability_iff` |
| 第 36 条 | 伪造、变造、买卖许可证件和准运证依刑法追究刑责，工作人员利用职务便利从重处罚。 | `art36_document_forgery_iff` |
| 第 37 条 | 走私烟草专卖品按构成走私罪与数额不大不构成走私罪（海关没收并可罚款）分流，工作人员利用职务便利从重处罚。 | `art37_smuggling_liability_iff` |
| 第 38 条 | 烟草主管部门检查权及阻碍履职的暴力威胁（刑责）与非暴力（公安机关依治安管理处罚法处罚）二分。 | `art38_inspection_obstruction_iff` |
| 第 39 条 | 法院与办案部门工作人员私分没收烟草制品追究刑责（第 1 款），购买则责令退还并可予行政处分（第 2 款）。 | `art39_confiscated_misconduct_iff` |
| 第 40 条 | 烟草主管部门和烟草公司工作人员渎职予行政处分，情节严重构成犯罪追究刑责。 | `art40_staff_malfeasance_iff` |
| 第 41 条 | 原文字面 15 日复议/直诉、60 日复议决定、15 日复议后起诉边界及逾期三不行为申请法院强制执行合取要件（与行政复议法 60 日张力见 `NationalZ3Discoveries`）。 | `art41_remedy_deadlines_and_enforcement_iff` |
| 第 42 条 | 国务院根据本法制定实施条例双要件。 | `art42_implementing_regulations_iff` |
| 第 43 条 | 1992-01-01 公历施行日精确边界及 1983-09-23《烟草专卖条例》同步废止。 | `art43_effective_and_repeal_boundary` |

### 逐条原文—规则机器核验（NormVerify）说明

本模块全部 16 条（15 条全条及第 29 条前两款）已接入独立核验登记 `scripts/norm_verify_registrations/cn_05_010.json`（核验 `CnLawNational.N.Economic.S010` 对应 33 条抽取记录中的 31 条忠实记录，保留全部 16 条 100% 逐字原文字符映射）：

- **完整核验**（10 条）：第 30 至 32、34、36 至 40、43 条全部通过逐字原文映射与类型化投影校验。
- **诚实标记为部分核验**（6 条，源于上游抽取层边界或主体、例外字段缺陷）：
  - 第 28 条、第 29 条第 1 款：上游抽取在事项字段省略了“查获地省级烟草专卖行政主管部门出具的”，带投影映射收窄至已抽取语句并将出具机关限定另作无投影字符映射。
  - 第 33 条第 2 款：上游抽取将司法刑事追责（“构成犯罪的，依法追究刑事责任”）并入“工商行政管理部门”主体，第 1 款正常投影核验，第 2 款仅保留原文字符映射。
  - 第 35 条第 1 款：上游抽取既将刑事追责并入“工商行政管理部门”主体，又将工商行政处罚的积极前提“情节轻微，不构成犯罪”误置于例外字段（`except`），第 2 款正常投影核验，第 1 款仅保留原文字符映射。
  - 第 41 条第 1 款：上游抽取引文截去前导 36 字主语条件且省略“也可以在”，已分别作无投影字符映射。
  - 第 42 条：上游抽取省略“根据本法”，已将带投影映射收窄至“国务院”与“制定实施条例”并单独映射“根据本法”。
