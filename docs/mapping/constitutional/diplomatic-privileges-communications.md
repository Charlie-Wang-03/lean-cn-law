## 使馆用密码电信联系派遣国领事馆，还要核对哪些设备手续？

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Communications`，命名空间 `CnLaw.Semantics.DiplomaticPrivileges.Communications`。

[《中华人民共和国外交特权与豁免条例》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml)（`cn_02_011`）于 1986-09-05 通过、公布，依第29条当日施行。[全国人大现行有效法律目录第11项](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)列为1986年通过。2026-12-26 核对外交部所载第8、9条，与固定语料 `corpus/national/cn_02_011` 的1986-09-05版一致，未见该两条后续修订。

使馆为公务用密码电信联系派遣国领事馆，符合第8条。若只使用既有的通讯用无线电收发信机，方案结论随中国政府对该使用的同意状态变化。即使运进手续齐全，已知使用未获同意，方案仍缺手续。同意范围未查明时，结论未定。密码电信本身不能证明使用了这种设备。

| 条款与投影 | 判断 | 定理 |
| --- | --- | --- |
| 8.1 两句 `partnersProjection`、`mediaProjection` | 公务目的、所列派遣国相对方和明列或其他适当方法须同时成立。公务目的已确认而相对方未明时，只要方法未被否定，通讯依据仍待定。 | `communication_iff`、`partner_pending` |
| 8.1 两句 `partnersProjection`、`mediaProjection` | 公务目的被否定、相对方确认不在所列范围，或方法确认未列且不适当，都会否定通讯依据；否则未决因素可能使结果待定。外交信使、外交邮袋、明码和密码电信为明列方法，类别未明仍可能属于明列方法。 | `communication_failure_iff`、`communication_pending_iff` |
| 9.1 两句 `consentsProjection`、`importsProjection`；8、9 联读 | 对设置、使用、运进各项，明确不涉及或手续满足即可。分别查同意是否覆盖设置、使用，不预设文书数量。仅使用既有设备并以公务密码电信联系派遣国领事馆的方案，结果随使用同意状态变化。 | `radio_iff`、`existing_radio_use` |
| 9.1 两句 `consentsProjection`、`importsProjection` | 运进须按中国政府有关规定办理。对设置、使用、运进任一项，确定涉及且手续明确欠缺才构成该项否定；无明确否定且不能确认所有项均通过时结果待定。 | `radio_failure_iff`、`radio_pending_iff` |
| 8、9 联读 | `plan.expected` 直接绑定 `planBasis`，合取通讯依据和适用手续。任一明确失败优先，否则有待定则保留。跨条定理仅登记于第9条。 | `plan_iff`、`plan_failure_iff`、`plan_pending_iff`、`public_plan_iff`、`public_plan_failure_iff` |
| 8.1 两句，来源绑定 | 公开通讯模型的来源等于1986年版第8条第1款的完整两句；该定理证明来源相等，不代替通讯条件判断。 | `communication_source` |
| 9.1 两句，来源绑定；8、9 联读 | 设备模型来源等于1986年版第9条第1款的完整两句，公开方案的主来源等于该设备模型来源；第8条是方案的关联来源。 | `radio_plan_source` |

模型把“已确认在列举之外”和“尚不能归类”分开。前者对相对方意味着本条依据不成立，对通讯方法则还需判断是否适当。后者保留待定，若能独立确认方法适当，仍可通过方法核对。四个输入类别都不增列为法定机构或方法。

四句分别按第1款原文定位。主体均为使馆，第8条两项为许可，第9条两项为程序。第8条第2句承接使馆，抽取记录无独立前提。第9条第2句保留原文“上述设备”，前提按记录展开为“运进无线电收发信机”。其余前提按原记录，例外、时间、数量和地域字段均空。错换主体不匹配，未经词表识别的改写保留未定。

主体已确认为使馆。方法适当性、设备用途、同意范围和运进合规由外部核实。只评价这两条，未满足不推出普遍禁止。邮袋保护另见同法第10条既有模型。第26、27条的对等、条约与协议适用另核。

用 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_02_011 --articles 8,9` 对照四句，构建后用 `lake env lean CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Communications.lean` 复核定理和示例。

公开通讯模型的完整第8条来源由 `communication_source` 固定；设备模型及公开方案的第9条主来源由 `radio_plan_source` 固定。
