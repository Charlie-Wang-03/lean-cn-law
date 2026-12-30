---

## 教育法 · 教育经费的用途、核拨与归还

[教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)（`cn_04_024`），2021 年 4 月 29 日第三次修正，[4 月 30 日施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)。按同一笔资金核对各项事实。两类限期分别以个案中核定的期限为准。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.EducationFunds`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第61条 | 国家财政性教育经费、社会组织和个人对教育的捐赠必须用于教育，禁止挪用和克扣。 | `earmark_iff` |
| 第71条第1款 | 违反国家有关规定且未按预算核拨，由同级人民政府限期核拨。依法处分直接责任人员还须情节严重。 | `allocation_iff`、`allocation_discipline_iff` |
| 第71条第2款 | 违反国家财政制度、财务制度，挪用或克扣教育经费，上级机关责令限期归还。对直接责任人员依法处分，犯罪构成另核。 | `return_iff`、`diversion_consequences_iff` |
| 第61、71条 | 即使教育捐赠被挪用，仍需认定制度违反。 | `gift_needs_separate_finding` |
| 第71条第1、2款 | 预算核拨处分中的严重情节要求不移用于挪用、克扣。 | `severity_is_not_shared` |
| 第71条第1、2款 | 分别核算两类记录。只计不晚于核查日且不晚于期限末日的有效金额，末日当天计入。 | `credit_entry`、`credit_empty`、`closing_day_counts`、`credit_excluded` |
| 第71条第1、2款 | 入账顺序不改变逾期款的排除。已届期、账目完整且金额不足才能确认缺口，迟延补足不改变按期履行判断。 | `excluded_anywhere`、`shortfall_iff`、`late_payment_preserves_shortfall` |
| 第61、71条 | 逐项核对用途、核拨、归还、处分和两项记账判断的法源。 | `funding_sources` |
