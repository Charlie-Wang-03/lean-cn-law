## 矿区和水工工程中，谁承担管道防护增加的费用？

管道穿过开采区，矿企按要求采取预防措施。后来矿企未按约落实其他防护，导致地灾，管道因此需要搬迁。两笔新增费用可以同时成立。管道企业承担前一笔，矿企承担后一笔。若地灾与未依约防护无关，仅凭发生地灾不能将搬迁增费归给矿企。

[《中华人民共和国石油天然气管道保护法》全文](https://www.bjhr.gov.cn/zt/xzzfxxgs/ztqzfbm/bjhrcsglw/cgwzfyj/202606/t20260630_4739471.html)第46、47条，按[公布文本](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=1598)于2010-06-25通过，依第61条自2010-10-01施行。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20)列为2010年通过。核对至2026-12-26，未检得后续修改这两条的决定。四款与固定语料 `corpus/national/cn_05_043`（镜像 8cfb75cf）一致。

模块 `CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts`，命名空间 `CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts`。

| 条款 | 如何判断 | 定理 |
| --- | --- | --- |
| 第46条第1款 | 管道企业须与矿企协商确定方案。沿用同款通过矿区的背景，按安全防护要求需要矿企预建或采取其他措施，任一需要成立，管道企业即承担由此增加的费用。 | `plan_status`、`prevention_status` |
| 第46条第2款 | 先核未依约防护是否造成地灾，再核是否因此需要改建、搬迁或其他防护。两段因果均成立时，矿企承担由此增加的费用。地灾类型开放，不另要求协商记录。 | `response_status`、`mining_costs_distinct` |
| 第47条第1款 | 铁路、公路等建设工程修建防洪、分流等水工防护设施，可能影响管道保护时须事先通知管道企业并注意保护下游已建成的管道水工防护设施。 | `precautions_status`、`strict_notice`、`omission_status`、`notice_edges` |
| 第47条第2款 | 建设工程修建防洪、分流等水工防护设施，使上述下游设施功能受影响且因此需要新建、改建或扩建的，工程建设单位负担相应增费。已尽通知保护义务仍可能触发。 | `works_status`、`expansion_despite_care` |
| 第47条两款联查 | 同一工程只录一次修建事实。第一款单独核定工程范围，分别判断义务和漏项。第二款的增费和费用清单归属独立于该范围。 | `joint_inquiry_conditions`、`joint_inquiry_costs`、`joint_inquiry_scope_cases` |
| 第46条（联查第47条第2款） | 按证据状态列出管道企业、矿企和工程建设单位各自承担的全部匹配费用项目。协商方案和通知保护义务不列为费用。 | `cost_assignment` |

费用清单定理 `cost_assignment` 只在第46条登记。用 `costs.expected m h .established` 查已确认的费用项目及承担者，改用 `.undetermined` 查待核项。仅有风险且功能影响被排除时，即使施工方未通知，也不能据第47条第2款转嫁费用。

`Mining` 中的 `failedAgreement` 指矿企未按约定落实防护措施。履行情况不明时，该项待核。`causedDisaster` 判断该行为是否造成地灾，`requiresRebuild`、`requiresMove`、`requiresOther` 分别判断地灾是否导致改建、搬迁、其他防护的需要。

`Hydraulic.building` 两款共用，但主体口径不同：第47条第1款的主体限于「铁路、公路等建设工程」，第2款的主体为「建设工程」，范围更宽。录入 `building` 时按所适用那一款的主体范围认定；不得用第2款的宽主体认定第1款的通知保护义务。

同一适用工程的矿区和水工情形分别录入。证据冲突或不足的要件留待核定。通知时间减相关水工设施开始修建时间，用同一精度的整数差表示。“事先”取严格小于零，确证同时不满足，同日不明先后用 `.unresolved`。该起点是解释选择，未引入固定提前天数。约定内容、注意保护、因果及工程必要性由外部认定。不计算金额、不裁定重复费用或其他责任。

### 第47条两款怎样一起查？

`jointInquiry.expected h projectScope n care` 依次返回通知与保护义务、这两项要求中是否有漏项、工程建设单位是否承担下游工程增费。`h.building` 按第二款填写，`projectScope` 另记该工程是否属于第一款的“铁路、公路等建设工程”。法条列举之外的工程也可能在内，证据不足时保留待核。只在调用第一款两项判断时合取修建事实和工程范围。通知证据 `n` 和注意保护情况 `care` 用于核对漏项。查询增费及费用清单时沿用原 `h`。

例如，建设工程修建了分流设施，已查明可能影响管道保护，也查明下游既有设施功能因此受影响而需要扩建。确未通知但已注意保护。若第一款工程范围仍待核，义务和漏项都待核，第二款增费已成立。范围确认后，义务和漏项都成立。若另有依据排除，前两项都否定。三种情况下增费均成立。若能证实事先通知且已注意保护，即使范围待核，也可排除漏项。

### 复现四款五条抽取记录的预检

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_05_043 --articles 46 47 --file CnLaw/Semantics/Economic/PipelineProtection/ProtectionCosts.lean
```
