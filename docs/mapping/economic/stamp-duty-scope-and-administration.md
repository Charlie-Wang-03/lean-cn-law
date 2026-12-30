## 印花税征税范围、计税依据与征收管理（全法补齐）

《中华人民共和国印花税法》（`cn_05_063`，2021 年 6 月 10 日通过，权威版别键 `2021-06-10`，自 `2022-07-01` 起施行；全文 SHA-256 `79fd305aabbc79f4d8d7c2d5e363246500eb99cc61f0b1c860b0aef5fa2c0cda`）。

模块 `CnLaw.Semantics.Economic.StampDuty.ScopeAndAdministration`，命名空间 `CnLaw.Semantics.Economic.StampDuty.ScopeAndAdministration`。本模块补齐第 2–5、15–20 条，与既有 `TaxpayerAndCalculation`（第 1、8–11 条）、`PriceAndVenue`（第 6、7、12–14 条）及基线 `StampTaxSchedules`（第 3 条单边征收登记）共同实现全法 **20/20 条**覆盖与逐条原文—规则机器核验。

| 条款与源码 | 核心规则、建模边界与证明范围 | 代表定理 |
| --- | --- | --- |
| [第2条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L65) | 明列合同、产权转移书据和营业账簿三类应税凭证大类，且须同时经所附《印花税税目税率表》列明方构成应税凭证。 | `art2_taxable_instrument_iff` |
| [第3条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L141) | 限定证券交易为在依法设立的证券交易所或国务院批准的其他全国性证券交易场所转让股票或以股票为基础的存托凭证；证券交易印花税仅对出让方征收，不对受让方征收（第 3 条覆盖登记保留在既有 `baseline.json` 不重复登记）。 | `art3_securities_trade_and_unilateral_levy_iff` |
| [第4条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L166) | 税目归类与适用税率须同时依照本法所附《印花税税目税率表》执行。 | `art4_schedule_governs_iff` |
| [第5条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L235) | 四类计税依据分流：合同与产权转移书据按所列金额扣除列明增值税（列明增值税高于所列金额或金额缺失返回 `none`），营业账簿为实收资本与资本公积之和，证券交易为成交金额。 | `art5_tax_base_exact_rules` |
| [第15条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L279) | 纳税义务发生时间与证券交易扣缴义务发生时间均为对应行为完成当日，采用公历日期校验，非法日期返回 `none`。 | `art15_obligation_same_day_iff` |
| [第16条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L348) | 按季、按年、按次计征 15 日申报期与证券按周 5 日解缴期（次日起算闭区间，含 2022-09-30 至 10-15/16、2022-07-03 至 07-08/09 与非法日期见证），证券解缴同时核验税款与银行结算利息。 | `art16_calendar_deadlines_and_interest_iff` |
| [第17条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L432) | 允许粘贴印花税票（须由国务院税务主管部门监制并在每枚税票骑缝处盖戳注销或画销）或税务机关依法开具其他完税凭证两种缴纳方式。 | `art17_payment_compliant_iff` |
| [第18条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L456) | 印花税由税务机关同时依照本法与《税收征收管理法》征收管理。 | `art18_administered_lawfully_iff` |
| [第19条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L495) | 纳税人、扣缴义务人和税务机关及其工作人员违反本法规定时同等触发转致法律责任。 | `art19_liability_uniform_across_all_three_actors` |
| [第20条](../../../CnLaw/Semantics/Economic/StampDuty/ScopeAndAdministration.lean#L525) | 精确公历 2022-07-01 施行边界与 1988-08-06《印花税暂行条例》同日同步废止联动，日期缺失或无效公历日返回待定。 | `art20_commencement_and_simultaneous_repeal_iff` |

### 全法 20 条逐条原文—规则机器核验（NormVerify）汇总

全法通过单法分片 [cn_05_063.json](../../../scripts/norm_verify_registrations/cn_05_063.json) 注册并生成独立核验叶模块 [NormVerify.lean](../../../CnLaw/Generated/Economic/S063/NormVerify.lean)（共 33 项编译期核验断言，含 2 项快照与全文哈希校验及 31/35 项忠实抽取记录的输入相关类型化投影回归；全法 20/20 条实质字符 100% 逐字映射，零确定性映射缺口）：

- **完整核验 15/20 条**：第 1、2、3、4、6、7、8、9、10、11、13、15、17、18、19 条（注：第 3 条第 2 款上游抽取将单边对出让方征收表述为出让方缴纳义务并保留「受让方不征收」例外，第 15 条第 1 款「时间为纳税人……」系系词「为」并非受事倒置，两项均忠实于法条原意）。
- **如实标记部分核验 5/20 条**（100% 逐字词项映射，不掩盖上游抽取边界或缺陷）：
  - **3 条上游文本抽取上限**：第 5 条（上游引文止于冒号省略四项编号细目，总起句已投影，四项细目按路径 `1.1`–`1.4` 逐字映射）、第 12 条（第 1 款上游触发 180 字符截断上限遗漏第（五）项后段及第（六）至（八）项，第 2 款遗漏「报全国人民代表大会常务委员会备案」，全部保留未投影逐字映射）、第 16 条（上游省略第 1 款与第 2 款首句计征周期总述句，三项期限记录已投影，两处首句作逐字映射）。
  - **2 条上游结构化字段遗漏**：第 14 条（第 1 款后段遗漏「具体办法由国务院税务主管部门规定」，仅留作未投影逐字映射；第 1 款前段与第 2 款已核验）与第 20 条（第 1 款后句遗漏「1988年8月6日国务院发布的」，仅留作未投影逐字映射；施行日与附表标记已核验）。
