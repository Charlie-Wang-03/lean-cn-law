# 股东知情权：不正当目的与章程限制

模块 `CnLaw.Semantics.CivilCommercial.Company.InspectionPurposeBoundary`，命名空间 `CnLaw.Semantics.CompanyLaw.InspectionPurposeBoundary`。

[《最高人民法院关于适用〈中华人民共和国公司法〉若干问题的规定（四）》2020年修正全文](https://ayzy.hncourt.gov.cn/public/detail.php?id=17729)第八、九条：原解释法释〔2017〕16号，2016年12月5日通过、2017年8月25日公布、2017年9月1日施行；[法释〔2020〕18号](https://www.court.gov.cn/fabu/xiangqing/282631.html)于2020年12月23日通过、2021年1月1日施行。模型沿用基线的 `.pending "spc-company-interp4-2020"` 和版本键 `2021-01-01`，并非全国法登记或完整 NormVerify 证明。最新清理及跨时适用须另行核查；本专题不声称穷尽现行性。

第八条四项分别判断。竞争业务输入包含自营或为他人经营、公司主营业务和实质竞争；章程另有规定或全体股东另有约定只影响这一项。第二项的通报目的、查阅会计账簿一起作为输入，可能损害另列。第三项分别输入三年窗口、曾查阅公司账簿、向他人通报及损害公司合法利益；三年及事实因果和证据证明力由外部认定，未决定同日及闰年问题。其他情形须独立认定。第九条的实质剥夺和公司据此拒绝是另一输出；不支持这一拒绝理由不等于当然支持全部请求，也不排斥其他合法拒绝理由。公司类型及公司有证据证明的限定仅作用于第八条输出。

`established_components`、`negated_components` 按顺序全称刻画两项输出，`pending_components` 结合两者刻画待核状态；具体证据应由外部评价，待核不能当否定。`prior_harm_controls` 和 `exception_is_local` 检查损害、查账、证据未定及例外作用域。模型采用强三值联结作为演绎假设，不是对个案作法律裁断。解释原文引用旧公司法第三十三、九十七条；2023年修订的[公司法](https://cicc.court.gov.cn/html/1/380/385/12910.html)第五十七条、新旧衔接及会计凭证范围需独立法学复核，本模型不宣称覆盖新法整条。

| 条款 | 可核对的边界 | 定理 |
| --- | --- | --- |
| 第八、九条 | 分别刻画两个输出的成立、否定及待核，互不推断最终裁判。 | `established_components`、`negated_components`、`pending_components` |
| 第八条第三项 | 损害、查账事实待核分别影响该项。 | `prior_harm_controls` |
| 第八条第一项 | 章程例外仅影响竞争业务，其他情形仍可成立。 | `exception_is_local` |
| 法源 | 版本、条款、引文与辅助来源定位。 | `source_identity`、`source_mismatch`、`source_quotations`、`supporting_identity` |
