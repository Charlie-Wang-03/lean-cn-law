## 从业人员的保险保障、拒绝权与事故救济

模块 `CnLaw.Semantics.Social.WorkerSafeguards.WorkplaceRights`，命名空间 `CnLaw.Semantics.WorkerSafeguards.WorkplaceRights`。

[《中华人民共和国安全生产法》](https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml)（`cn_06_016`）采用[2021-06-10 公布、2021-09-01 施行的修正文本](https://www.chinamine-safety.gov.cn/zfxxgk/fdzdgknr/zcfg/fl_01/202106/t20210616_388646.shtml)定位。[2026-11-06 公布施行的十五部法律修改决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)第二部分仅修改本法第 8 条第 1 款，与所引条文无关。2026-12-19 逐款核对应急管理部文本，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/安全生产法` 一致。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 51(1) | 单位依法参加工伤保险且为该从业人员缴费才满足两项要求。已知未缴费，即使参保情况不明也能判定未满足。 | `injury_cover_both` |
| 51(2) | 只查安全生产责任保险的强制投保缺口。国家规定的高危行业、领域内未投保才命中。未投保而归类不明时待核。 | `liability_cover_gap` |
| 52(1) | 劳动合同须载明劳动安全保障、职业危害防止和依法办理工伤保险三类事项。漏记保险即使已缴费也不齐全，记载齐全也可能未缴费。 | `worker_contract_contents`、`worker_record_and_payment` |
| 54(1) | 从业人员遇违章指挥或强令冒险作业，任一项成立即可拒绝。若一项已否、另一项未明，拒绝权待核。 | `unsafe_order_refusal` |
| 56(1) | 单位发生生产安全事故且未及时采取措施救治有关人员，才命中救治义务履行缺口。无需先查民事赔偿权。 | `accident_treatment_gap` |
| 56(2) | 从业人员因事故受损，还须依有关民事法律尚有赔偿权，才能据此提出赔偿要求。未把工伤保险实际给付设为前提。 | `residual_accident_claim` |
| 57(1) | 分别判断作业中的一般服从管理义务和第54条的具体拒绝权。作业中遇到强令冒险作业，两项同时成立。一般义务不能单独推出该指令必须执行。 | `management_refusal_components`、`on_shift_refusal` |
| 60(2) | 工会发现危及从业人员生命安全的情况即可建议单位组织撤离。建议尚未提出时，本句相应的立即处理义务尚未触发。提出后须立即处理，具体措施另核。 | `union_evacuation_stages`、`union_advice_pending` |

每次只查同一主体关系、事件与时点。主体不符或不明时结果未定。单项证据冲突按未定输入，已知事实足以决定合取或析取时仍可作答。否定仅限所问条件。高危归类、指令性质、及时性、损害因果和剩余民事赔偿权均须外部核定。

只查表中分句。第 52 条第 2 款的减免责协议、第 54 条的批评检举控告及不利待遇、第 57 条其他作业义务、第 60 条其他工会职权均未建模。不判合同效力、赔偿额、处罚或其他处置依据。

### 第 51 条两款之间的跨模型对照（参保缴费合规与强制安责险缺口）

本模块末尾新增 `CrossModelInsuranceBridge` 段纯定理，对照同一法条第 1 款工伤保险参保缴费模型 `injuryCover`（输出成立表示参保缴费要求满足）与第 2 款安全生产责任保险强制投保缺口模型 `liabilityGap`（输出成立表示强制投保缺口存在，极性方向与「合规」不同）。两款第 1 个输入参数都是单位主体适用门控，本段将其对齐为同一个输入 `u`；第 1 款的参保、缴费两槽 `(e, p)` 与第 2 款的高危归类、安责险投保两槽 `(h, i)` **保持各自独立传入，绝不跨款混用同一槽位**。本段不修改既有定义、模型或投影，不新增登记分片或生成文件。

- **保险种类与法律强度不同（术语相对性披露）**：第 1 款是全体生产经营单位的强制工伤保险义务；第 2 款对一般单位是「国家鼓励」投保安责险，仅「属于国家规定的高危行业、领域」才强制投保。因此 `liabilityGap` 输出 `.negated` 只表示本条所问的强制投保缺口条件不成立（例如非高危鼓励情形），不能据此断言第 2 款其他义务已履行，更不能代替第 1 款工伤保险判断；共享门控 `u` 的对齐也假设外部已确认两款针对同一主体关系事实，具体高危行业归类和参保、投保事实仍分别由外部核定。
- **归约与双侧充要**：`bridge_injury_cover_reduce`、`bridge_liability_gap_reduce` 给出两模型函数体的显式条件与强克莱尼合取展开；`bridge_injury_cover_established_and_negated_iff` 与 `bridge_liability_gap_established_and_negated_iff` 分别给出两个模型成立、否定的全称双充要（第 2 款否定充要含「非高危或已投保」析取）。
- **并列独立与组合边界**：`bridge_injury_established_and_gap_established_iff` 证明「第 1 款参保缴费合规且第 2 款存在强制投保缺口」可以同时成立（充要条件明确到五个槽位），说明已交工伤保险不能抵销高危行业安责险缺口；`bridge_injury_negated_and_gap_negated_iff` 与 `bridge_injury_established_and_gap_negated_iff` 分别给出「两输出同为否定」和「第 1 款成立且第 2 款缺口输出否定」的全称充要。
- **鼓励边界、德摩根与共享门控**：`bridge_non_high_risk_no_liability_gap` 证明主体确认但非高危时安责险缺口恒为 `.negated`（鼓励不升格为强制缺口）；`bridge_liability_gap_not_de_morgan` 证明缺口模型取强克莱尼 `.not` 后等价于「非高危或已投保」析取；`bridge_unconfirmed_gate_both_undetermined` 证明共享主体门控未确认时两模型恒同给 `.undetermined`（覆盖全部 243 组输入中门控未确认的部分）。下游按需要引用对应分量即可，不可把第 2 款缺口指标直接当成第 1 款合规或违法结论。
