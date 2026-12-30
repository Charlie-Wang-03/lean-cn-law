---

## 可再生能源法 · 产业指导、技术支持与推广应用（第 10 至 18 条）

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 [`CnLaw.Semantics.Ecology.RenewableEnergy.IndustryAndGrid`](../../../CnLaw/Semantics/Ecology/RenewableEnergy/IndustryAndGrid.lean)，命名空间 `CnLaw.Semantics.Ecology.RenewableEnergy.IndustryAndGrid`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 10 条 | `art10CatalogRule` · `art10_catalog_iff` | 国务院能源主管部门须依据全国可再生能源开发利用规划制定并公布可再生能源产业发展指导目录。 |
| 第 11 条 | `art11StandardRule` · `art11_sector_standard_requires_national_gap`、`art11_national_standard_blocks_sector_override` | 仅当国家标准未作规定时，国务院有关部门方可制定相关行业标准并报国务院标准化行政主管部门备案；国家标准已覆盖的技术要求排除本款行业标准制定许可。 |
| 第 12 条 | `art12ResearchEducationRule` · `art12_education_requires_both_tracks` | 国家将科研与产业化纳入科技及高技术产业发展规划并安排资金支持；国务院教育行政部门须同时将可再生能源知识和技术纳入普通教育与职业教育课程。 |
| 第 13 条 | `art13GridAccessRule` · `art13_bidding_iff`、`art13_filing_only_no_mandatory_bidding` | 建设并网发电项目按法律和国务院规定取得许可或报送备案；仅当项目依法应当取得行政许可且多人申请同一项目许可时，才触发招标确定被许可人；仅需备案的项目不触发该法定强制招标。 |
| 第 14 条 | `art14FullAcquisitionRule` · `art14_acquisition_iff`、`art14_noncompliant_standard_negates_acquisition` | 发电项目同时满足按规划建设、依法许可或备案、位于电网覆盖范围内及符合并网技术标准四要件时，电网企业应当签订并网协议并全额收购上网电量；不符合并网技术标准直接排除全额收购义务；发电企业配合保障电网安全。 |
| 第 15 条 | `art15OffGridSupportRule` · `art15_offgrid_support_iff` | 仅在电网未覆盖地区建设并为当地生产和生活提供电力服务的可再生能源独立电力系统，符合本条国家扶持前提。 |
| 第 16 条 | `art16BiomassAccessRule` · `art16_biomass_duties_iff` | 符合城市管网入网技术标准的生物质燃气和热力，管网经营企业应当接收；石油销售企业应当按国务院能源主管部门或省级政府规定，将符合国家标准的生物液体燃料纳入销售体系。 |
| 第 17 条 | `art17SolarBuildingRule` · `art17_resident_install_iff`、`art17_contrary_agreement_bars_install` | 房地产开发企业须按建筑结合技术规范提供必备条件；已建成建筑物住户在不影响质量与安全且系统合标前提下可以安装，但当事人另有约定时直接排除法定安装许可。 |
| 第 18 条 | `art18RuralRule` · `art18_rural_fiscal_support_iff` | 县级以上地方能源主管部门会同有关部门制定农村可再生能源发展规划并因地制宜推广适用技术；县级以上人民政府应当对农村地区可再生能源利用项目提供财政支持。 |

本模块 9 条均已完成全文逐字映射并对全部忠实上游记录声明逐条原文—规则机器核验（NormVerify）投影。上游抽取注记：第 13 条第 3 款上游引文遗漏句首 22 字（“建设应当取得行政许可的可再生能源并网发电项目，”），本模块对遗漏段保留完整逐字词义映射而不声明投影；第 14 条第 2 款上游记录将仅属能源主管部门与国家电力监管机构两部门的年度督促落实职责错误并入含财政部门在内的三部门主体，本模块保留完整逐字词义映射而不声明投影（第 13、14 条相应保持诚实部分核验）。
