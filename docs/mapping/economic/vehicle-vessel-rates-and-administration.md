## 《中华人民共和国车船税法》税额确定、征收管理、实施条例与施行废止（第2、11—13条）

模块 `CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration`，命名空间 `CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration`。

《中华人民共和国车船税法》（`cn_05_044`，2019年4月23日修正施行，版别 `2019-04-23`），全部引文逐字核对自仓内固定全文 `corpus/national/cn_05_044/articles/`。本分片补齐第11—13条以及第2条的三值规则与逐条机器核验投影，与既有 `TaxpayerAndFiling`（第1、3、6、8、9条及第10条第1款）、`ReliefAndFiling`（第4、5、7条及第10条第2款）以及既有第2条覆盖登记共同构成全法 13 条完整覆盖。

| 条款 | 规则与边界 | 定理 |
| --- | --- | --- |
| 第2条 | 车船适用税额依照本法所附《车船税税目税额表》执行；车辆具体适用税额由省、自治区、直辖市人民政府依照附表税额幅度和国务院规定确定；船舶具体适用税额由国务院在附表税额幅度内确定；机关错配直接否定。 | `scheduleComplianceValid_iff`、`specificRateDeterminationValid_cases` |
| 第11条 | 车船税的征收管理须同时依照本法和《中华人民共和国税收征收管理法》的规定执行。 | `taxAdministrationLawful_established_iff`、`taxAdministrationLawful_negated_iff` |
| 第12条 | 国务院根据本法制定实施条例，须同时满足国务院主体及根据本法两项要件。 | `implementingRegulationAuthorized_established_iff`、`implementingRegulationAuthorized_negated_iff` |
| 第13条 | 本法自2012年1月1日起施行，2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止；采用精确公历日期比较（非法日期失败关闭返回未核定），并保留第2款“附：”附表标识核验。2019年4月23日修正决定自修正公布当日施行，跨版适用另核。 | `art13_commencement_and_repeal_boundary`、`art13_concrete_2012_01_01_boundaries` |

**逐条原文—规则机器核验（NormVerify）与上游核验边界说明**：第1、2、3、5、7、8、9、11、12、13条均已绑定真实类型化投影。第4条因上游全国库抽取记录将主体虚构为“税务机关”且遗漏后句“具体办法由国务院规定，并报全国人民代表大会常务委员会备案”，仅保留完整逐字无投影映射；第6条与第10条第2款分别将投影严格限缩至已抽取的义务分句，未抽取的“为机动车车船税的扣缴义务人”与“公安机关交通管理部门核查后办理相关手续”单独保留无投影映射，不掩盖上游字段遗漏。
