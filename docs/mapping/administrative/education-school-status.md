---

## 学校的手续、治理和法人资格

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 28、31、32 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。按同一机构、同一事项核查。未查明的事实保留待定。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.SchoolStatus`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第28条 | 对设立、变更、终止中每一项应办手续核对是否漏办。 | `missing_iff`、`any_omission_iff` |
| 第28条 | 注册属于必办事项时，办妥批准和备案也不能补足注册。 | `registration_still_needed` |
| 第31条第1款 | 举办者按照国家有关规定确定管理体制。 | `management_iff` |
| 第31条第2款 | 校长或主要行政负责人的中国国籍、境内定居和法定任职条件须同时具备，任命手续另核。 | `head_iff`、`appointment_iff` |
| 第31条第3款 | 通过合规组织形式保障教职工参与民主管理和监督。 | `participation_iff` |
| 第32条第1款 | 对适用事由，核对当日法人条件和截至查询日的发生情况，区分未发生和待核。 | `dated_route_iff`、`unresolved_route` |
| 第32条第1款 | 只有适用的批准设立或登记注册才计入。登记当日计入，不能直接取较早日期。 | `acquisition_iff`、`registration_day` |
| 第32条第2款 | 确定学校及其他教育机构在民事活动中依法享有权利、承担责任的适用范围。 | `civil_scope_iff` |
| 第32条第3款 | 机构中的国有资产属于国家，资产性质要单独查明。 | `state_asset_iff` |
| 第32条第4款 | 校办产业独立承担民事责任，须核实其性质和兴办关系。 | `industry_iff` |
| 第28、31、32条 | 逐项固定模型所引法律、版本、条和款。 | `school_sources` |
