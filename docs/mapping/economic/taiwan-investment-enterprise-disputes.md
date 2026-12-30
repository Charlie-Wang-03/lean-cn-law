## 台湾同胞投资保护法 · 宗旨、企业设立、自治管理、争议解决与施行

[《中华人民共和国台湾同胞投资保护法》](http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html)（`cn_05_018`）于 1994 年 3 月 5 日公布施行，经 2016 年 9 月 3 日第一次修正、2019 年 12 月 28 日第二次修正（权威版别 `2019-12-28`，修正决定自 2020 年 1 月 1 日起施行）。本专题补齐第 1、3、7、8、9、11、12、13、14 条共 9 条实质规则，衔接既有 `Expropriation`（第 2、4 条）与 `Proceeds`（第 5、6、10 条）模块实现全法 14/14 条完整覆盖，且已纳入逐条原文—规则机器核验（NormVerify）登记 [`scripts/norm_verify_registrations/cn_05_018.json`](../../../scripts/norm_verify_registrations/cn_05_018.json)。

模块 [`CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes`](../../../CnLaw/Semantics/Economic/CrossStraitInvestment/EnterpriseAndDisputes.lean)，[专题证据分片](../../../data/semantic_coverage/taiwan-investment-enterprise-disputes.json)。

命名空间 `CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes`。

| 条款 | 可执行判断与边界 | 公开定理 |
|---|---|---|
| 第 1 条 | 措施须同时服务于保护和鼓励台湾同胞投资与促进海峡两岸经济发展两项宗旨，缺一即不完整契合；缺证保持 `.undetermined`。 | `art1_purpose_aligned_iff` |
| 第 3 条 | 第 1 款确立国家对台湾同胞投资者投资、投资收益及其他合法权益的依法保护义务；第 2 款确立台湾同胞投资遵守国家法律、法规的强制义务。 | `art3_protection_and_compliance_iff` |
| 第 7 条 | 第 1 款许可举办全部或部分由台湾同胞投资者投资的企业，或采用法律、行政法规或者国务院规定的其他投资形式；第 2 款要求举办台湾同胞投资企业同时符合国家产业政策并有利于国民经济发展（其他投资形式依对应法规另核，不直接套用第 2 款）。 | `art7_enterprise_iff` |
| 第 8 条 | 台湾同胞投资企业依法进行经营管理活动，其经营管理自主权不受干涉。 | `art8_autonomy_iff` |
| 第 9 条 | 在台湾同胞投资企业集中的地区可以依法成立台湾同胞投资企业协会，依法成立的协会合法权益受法律保护。 | `art9_association_iff` |
| 第 11 条 | 台湾同胞投资者可以委托亲友作为其投资的代理人。 | `art11_proxy_iff` |
| 第 12 条 | 台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定享受优惠待遇。 | `art12_preferential_iff` |
| 第 13 条 | 投资争议分三阶梯处理：存在合乎主体范围的投资争议可通过协商或调解解决；不愿协商调解或不成且存在合同仲裁条款或事后书面仲裁协议的，可提交仲裁；既无合同仲裁条款又无事后书面仲裁协议的，可向人民法院起诉。全称证出提交仲裁与提起诉讼互斥。 | `art13_dispute_resolution_iff`、`art13_arbitration_litigation_mutually_exclusive` |
| 第 14 条 | 区分原法 1994 年 3 月 5 日公布施行与 2019 年第二次修正决定 2020 年 1 月 1 日施行两道精确公历三态边界；非法公历日期返回 `.undetermined`。 | `art14_commencement_tri_state_iff`、`art14_commencement_boundary_witness` |

### 外部事实与逐条核验边界

产业政策符合性、企业集中地区认定、国务院优惠待遇项目、亲友代理授权范围与仲裁协议效力认定等均须结合外部事实与配套规范核定。全法 14 条已全部完成逐字映射（11 条完整核验；第 2、7、10 条因上游规范抽取分别省略“本法所称”术语作用域前缀、“（以下简称台湾同胞投资企业）”法定简称与“依法获得的”收益取得合法性限定，而将省略片段独立逐字映射并如实保留部分核验）。
