## 缴库、层级监督与执法程序的适用边界

模块 `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`，命名空间 `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`。

[《中华人民共和国道路交通安全法》](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)（`cn_04_044`），2021-04-29 施行的第三次修正文本。

| 条款 | 适用条件、效果与对照 | 定理 |
| --- | --- | --- |
| 82(1) | 交管部门收缴的罚款及依法没收的违法所得逐笔核对。应缴额为正时，少一分仍有缺口，足额则无缺口，多记一分待核。缺任一金额或应缴为零也待核。 | `traffic_treasury_shortfall`, `traffic_treasury_missing`, `traffic_treasury_cent` |
| 84(3) | 上级交管部门应监督下级交管部门的执法活动。已经监督时，义务成立而未履行的判断为否。 | `traffic_supervision_duty` |
| 85(2) | 确认机关及线索类别后，收到检举或控告且事项属其职责，才触发及时查处义务。已收件但明确无职责，否定该项义务。职责待查则待核。 | `traffic_complaint_remit` |
| 87(2) | 主体已确认时，违法、轻微、未影响通行三项须齐备。违法待核但明确不轻微，可排除这条放行路径。 | `traffic_release_route` |
| 82 | `fineAccounting` 依法罚款须依适用规范分离决定与收缴，两类收入须全额入库。罚缴分离的法定例外由有关法律、行政法规另核，未知时不推定。缴库逐笔核实，与分离例外无关。 | `fine_accounting_results` |
| 84 | `oversightChannels` 区分接受行政监察、公安督察和上下级交管监督。前两款对象为交管部门或其交通警察。行政监察机关依法实施监督时核接受义务。公安机关督察部门依法监督的事项可单涉执行法律、法规或遵守纪律。 | `oversight_channels_results` |
| 85 | `publicOversight` 执行职务应接受社会和公民监督，检举控告权与收件查处分开。检举、控告均可针对不严格执法或违法违纪。收件输入限本款线索，不要求先查实。及时性由外部核定。 | `public_oversight_results` |
| 87 | `violationResponse` 违法触发及时纠正和依法处罚，轻微未影响通行时另核放行前步骤。主体限交管部门及其交通警察。处罚核事实和本法依据，轻微程序中的口头警告计入，不要求另罚。放行前指出违法与口头警告沿用主干判断。 | `violation_response_results` |

既有 EnforcementSafeguards 在职责（第85条）或违法（第87条）未获确认时保留待核。补充模型将其分别作为必要条件，任一必要条件明确为否即可排除组合。这两种处理范围待法学复核。主体未确认仍不作判断。

金额以分计，异常账目转核。未判断罚缴分离例外、移送义务、指控是否属实或具体处罚。
