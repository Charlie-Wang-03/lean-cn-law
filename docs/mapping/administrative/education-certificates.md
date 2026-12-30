---

## 教育法 · 证书无效、撤销与假证责任

[教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)（`cn_04_024`）于 2021 年 4 月 29 日第三次修正，[修改决定](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)自 4 月 30 日施行。第 82 条所称证书限于学位证书、学历证书或者其他学业证书。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.CertificateConsequences`。每次核对同一份证书。证据不足且其他事实不能决定结果时保留待核。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第82条第1款 | 学校或其他教育机构违反教育法颁证，教育行政部门或者其他有关行政部门应宣布证书无效。 | `declaration_iff` |
| 第82条第1款 | 还须责令收回或没收该证书。已宣布无效、未没收、责令收回的记录缺失，处理是否齐备仍待核。 | `disposition_gap_iff`、`missing_recall_record` |
| 第82条第1款 | 有违法所得才没收违法所得。逐人核查应受处分的直接负责的主管人员和其他直接责任人员。 | `proceeds_iff`、`discipline_iff` |
| 第82条第1款 | 情节严重时进入资格处理范围。若责令停止相关招生资格，期限为一年至三年，两端均含。撤销招生资格、颁发证书资格另核。有所得与情节严重分别判断。 | `qualification_iff`、`suspension_bounds`、`separate_measures` |
| 第82条第2款 | 前款规定以外的组织或个人制造、销售或颁发假证。治安违法和犯罪构成分别外核，对应公安机关依法处罚和依法追究刑事责任。 | `supply_iff`、`supplier_consequences_iff` |
| 第82条第3款 | 因欺诈或其他不正当手段获证，由颁发机构撤证。该事实不能单独确定颁证机构是否违法。 | `revocation_iff`、`fraud_does_not_settle_issuance` |
| 第82条第3款 | 购买或使用假证，构成违反治安管理行为时，由公安机关依法给予治安管理处罚。 | `buyer_or_user_iff` |
| 第82条第1至3款 | 逐一核查九个模型的法律、版本、条号和款号。 | `certificate_sources` |
