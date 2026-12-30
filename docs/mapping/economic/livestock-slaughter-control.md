## 农村自宰是否须定点，屠宰企业何时被责令关闭

[《中华人民共和国畜牧法》全文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0ccfd3dfa904c05833fbf9733c0f62d.html)（`cn_05_037`，2022-10-30 修订，第94条规定自 2023-03-01 施行）。模块和命名空间均为 `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl`。

设一非猪屠宰企业原具条件，县级以上地方人民政府农业农村主管部门发现运载工具不合规，已责令停业整顿并限期整改。设有效末日为日序20，其他条件均满足。第20日仍欠缺运载工具时尚未逾期，第21日仍欠缺则进入关闭分支。当地没有实行该类定点管理时，关闭仍成立。当地制度未查明时，吊证分支待定。若已补正，第90条的逾期仍不达标要件不成立。

第65条第1款的全款读法（`required true`）把农村地区个人自宰自食例外也用于生猪。[《生猪屠宰管理条例》第2条第2款](https://www.mee.gov.cn/zcwj/gwywj/202107/t20210722_849583.shtml)（国务院令第742号，2021-06-25 第四次修订，2021-08-01 施行）明确排除了这种情形。仅将例外用于紧邻非猪句的 `required false` 只作文句对照，不能据此对生猪转致处罚。条例第30条对生猪定点屠宰厂（场）另有规定，本模型未将其并入畜牧法第90条。

例如，省级办法已对某种非猪畜禽实行定点，农村地区个人未经定点自行屠宰。两种读法下，确认自食均不转致，确认非自食均转致，自食未查明则均待核。

未知种类时，地方规则输入须反映所有可能非猪种类，结果不一致则待定。第65条第2款规划履行不能代替地方定点办法。第89条仅转致，未推算罚种或金额。第90条限同一企业同次整改的持续缺陷，单凭复查时点不能确定期间一直未补正。补正后新发违法另核。输入有效末日，不自设天数。实际吊证还需核实证书与发证机关，处罚程序和救济另查。

| 法条与证明 | 判断边界 | 定理 |
| --- | --- | --- |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L48) | 全款读法下，生猪或适用地方定点办法，且例外至少一项被否定，才确定须定点。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.required_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L57) | 全款读法下，确认非猪且无适用制度，或农村、个人、自宰、自食四项均成立，即不须定点。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.required_negated_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L65) | 句法对照有两种肯定情形，一是生猪，二是地方已实行定点且例外至少一项不成立。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.adjacent_required_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L73) | 句法对照仅对确认非猪的情形排除义务，还须确认当地未实行定点或例外四项齐备。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.adjacent_negated_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L82) | 农村个人自宰自食生猪，两种例外读法结论相反。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.exception_disagreement` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L117) | 第2款的四原则、实际情况、制定与组织实施须一并核实。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.planning_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L126) | 一项原则、应考虑的实际情况、制定或组织实施明确未落实即可否定履行。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.planning_negated_iff` |
| [第67条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L162) | 五项齐备，含适应规模的供水、合规水质、设备与运载工具、两类人员及全部法定证明。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.meets_iff` |
| [第67条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L170) | 一个子条件明确不合即可否定齐备，缺证本身不足。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.deficiency_iff` |
| [第89条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L193) | 须定点且确定未经定点，才转致其他法律法规。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.referral_iff` |
| [第89条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L197) | 定点义务待定且未确认获定点，或义务明确而定点事实待定，结论待定。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.referral_pending` |
| [第89条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L205) | 已知非猪时，两种读法下第65条定点义务与第89条转致结果逐一相同，包括待核。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.nonpig_agreement` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L252) | 原具条件、法定机关发现、初查不合格共同触发停业整顿和限期整改。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.rectify_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L258) | 确认原不具条件、法定机关未发现或初查合格，均排除本条的整改触发。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.rectify_negated_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L264) | 复查日严格晚于已知有效末日才成立逾期。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.overdue_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L270) | 已知末日且复查日不晚于末日，才确定未逾期。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.overdue_negated_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L276) | 任意末日均含当日，次日逾期，缺失末日则待定。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.last_day_boundary` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L281) | 已责令整改、逾期仍不合格才在整改分支上触发关闭。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.closure_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L288) | 整改条件不成立、未下令、尚未逾期或复查合格，任一明确即可排除本次关闭。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.closure_negated_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L295) | 其余关闭要件成立，末日不明则关闭待定。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.missing_deadline` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L302) | 同案仍不合格，末日不能以逾期关闭，次日满足。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.closure_boundary` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L311) | 关闭且实行定点管理时，另由发证机关依法吊销定点屠宰证书。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.revocation_iff` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L317) | 关闭条件明确不成立，或确认非猪且无适用定点制度，即排除本条吊证。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.revocation_negated_iff` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L324) | 公开入口按单次定点与企业制度排列。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.designation_expected` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L328) | 公开入口按整改、逾期、关闭与吊证排列。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.enforcement_expected` |
| [第65条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L332) | 句法对照、规划、条件和转致入口绑定各自判断。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.other_expected` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L338) | 关闭成立及吊证否定由案件事实刻画。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.enforcement_public_conditions` |
| [第90条](../../../CnLaw/Semantics/Economic/AnimalHusbandry/SlaughterControl.lean#L354) | 主引和附引按条款及顺序固定。 | `CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl.rule_sources` |

可用以下命令复核。第67条保留引句和各项，逐项补回项号解码，只在引文对照时合行。

```sh
python3 -B scripts/normverify_scaffold.py inspect --law-id cn_05_037 --articles 65 67 89 90
lake build CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl
python3 -B scripts/normverify_fast.py --module CnLaw.Semantics.Economic.AnimalHusbandry.SlaughterControl
```
