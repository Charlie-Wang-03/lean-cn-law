---

## 教育法 · 向学校收费、举办学校与违规招生

[教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)（`cn_04_024`）于 2021 年 4 月 29 日第三次修正，[修改决定](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)自 4 月 30 日施行。固定一家学校或其他教育机构，各项违法事实分别核查。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.SchoolAdmissions`。条件区分成立、否定和待核。金额以分计。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第74条 | 违反国家有关规定向学校或其他教育机构收取费用，由政府责令退还所收费用。 | `repayment_iff` |
| 第75条 | 违规举办机构，教育行政部门或其他有关行政部门予以撤销。有违法所得的，没收违法所得。 | `revocation_iff`、`confiscation_iff` |
| 第76条 | 违规招生时责令退回学生、退还所收费用，并给予机构警告。实际收费与否影响退费记录的核查。 | `admissions_iff`、`missing_action_iff`、`fee_record_matters` |
| 第76条 | 退费金额按所收费用核对。可选罚款的上限为违法所得的 5 倍，不能直接用收费额替代违法所得。 | `refund_iff`、`fine_iff`、`wrong_base_changes_result` |
| 第76条 | 情节严重时责令停止相关招生资格 1 年以上 3 年以下，直至撤销招生资格、吊销办学许可证。构成犯罪的依法追究刑事责任。 | `consequences_iff`、`suspension_iff` |
| 第74至76条 | 分别核对三项行为的违法性、当事人是否为直接负责的主管人员或其他直接责任人员以及相应处分条件，逐一核对条号。 | `violations_independent`、`personnel_iff`、`personnel_negated`、`responsibility_sources` |
