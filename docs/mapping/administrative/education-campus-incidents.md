---

## 教育法 · 校园纠纷与设施危险

[教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)（`cn_04_024`）于 2021 年 4 月 29 日第三次修正，[4 月 30 日施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)。分开核对行为、因果关系、人员身份和依法应具备的其他条件。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.CampusIncidents`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第72条第1款 | 核查结伙斗殴或寻衅滋事导致教育教学秩序受扰，或造成校舍、场地或其他财产破坏的组合。治安管理处罚与刑事责任的其他条件分别外核。 | `incident_iff`、`incident_consequences_iff` |
| 第72条第2款 | 侵占学校或其他教育机构的校舍、场地或其他财产，依法承担民事责任。 | `occupation_iff` |
| 第73条 | 同一人明知该处校舍或教育教学设施有危险，未采取措施，因而造成人员伤亡或重大财产损失。另核该人的直接责任。 | `danger_iff` |
| 第73条 | 明列要件齐备仍须依法判断犯罪构成。单凭重大财产损失不能推定构成特定犯罪。 | `criminal_conditions_iff`、`property_loss_alone` |
| 第73条 | 至少有一处要件齐全才能肯定。排除全部危险记录对应的这一责任路径，须清单完整且每行均被排除。 | `one_record_required`、`exclusion_requires_complete` |
| 第73条 | 清单未证实完整又没有任何一行成立时待核。不准用此处的明知补足另一处的证据。 | `unconfirmed_inventory`、`separate_sites` |
| 第83条 | 违反教育法、侵犯教师、受教育者、学校或其他教育机构的合法权益，造成损失或损害，依法承担民事责任。 | `civil_liability_iff` |
| 第72、83条 | 已认定侵占场地时，第72条第2款的条件可以成立。另按第83条判断时仍要核损失或损害。 | `occupation_and_harm` |
| 第72、73、83条 | 逐一核查七个判断所引用的条、款、版本。 | `incident_sources` |
