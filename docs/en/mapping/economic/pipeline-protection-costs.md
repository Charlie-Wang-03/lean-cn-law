## Who pays for additional pipeline protection at mines and hydraulic works?

A pipeline crosses a mining area. The mine operator takes a required precaution but fails to provide another agreed safeguard. That failure causes a geological disaster that makes relocation necessary. The pipeline operator bears the added prevention cost and the mine operator bears the added relocation cost. An unrelated disaster breaks the second chain.

[Pipeline Protection Law of the People’s Republic of China, full Chinese text](https://www.bjhr.gov.cn/zt/xzzfxxgs/ztqzfbm/bjhrcsglw/cgwzfyj/202606/t20260630_4739471.html), Articles 46 and 47. [Promulgation](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=1598) records adoption on 25 June 2010. Article 61 sets 1 October 2010 as the effective date. The [NPC catalogue](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20) lists the 2010 enactment. A search through 26 December 2026 found no subsequent amendment to these provisions. All four paragraphs match `corpus/national/cn_05_043` at mirror revision 8cfb75cf.

Module `CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts`, namespace `CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts`.

| Provision | Decision | Theorems |
| --- | --- | --- |
| 46(1) | When a pipeline construction project crosses a mining area, the pipeline operator must consult the mine operator to agree on a pipeline safety plan. If pipeline safety requirements call for the mine operator to build protective facilities in advance or take other protective measures, the pipeline operator must bear the resulting additional costs. | `plan_status`, `prevention_status` |
| 46(2) | If the mine operator’s failure to take agreed protective measures causes a geological disaster that in turn makes it necessary to alter or relocate the pipeline or take other measures to protect it, the mine operator must bear the resulting additional costs. Disaster types remain open. No separate consultation record is required as input. | `response_status`, `mining_costs_distinct` |
| 47(1) | When railway, highway or similar construction projects build flood control, diversion or similar hydraulic protection works that may affect pipeline protection, the party carrying out the project must notify the pipeline operator in advance and take care to protect completed downstream pipeline hydraulic safeguards. | `precautions_status`, `strict_notice`, `omission_status`, `notice_edges` |
| 47(2) | When construction projects build flood control, diversion or similar hydraulic protection works that affect those safeguards’ function and thereby require new works, alteration or expansion, the project owner bears the additional cost even after complying with both precautions. | `works_status`, `expansion_despite_care` |
| 47(1) and (2) | Record the construction once. Apply the separate project scope in paragraph 1 to the duty and any omission. That scope has no bearing on the additional cost in paragraph 2 or its entry in the cost list. | `joint_inquiry_conditions`, `joint_inquiry_costs`, `joint_inquiry_scope_cases` |
| 46 (also uses 47(2)) | For each evidence status, list all matching costs borne by the pipeline operator, mine operator and project owner. Exclude planning and precautionary duties. | `cost_assignment` |

The cost list theorem `cost_assignment` is registered once under Article 46. Query `costs.expected m h .established` for confirmed items and payers or use `.undetermined` for open items. If an impact on function is ruled out, omitted notice alone cannot shift costs under Article 47(2).

In `Mining`, `failedAgreement` means failure to take agreed protective measures. Inconclusive evidence on performance leaves this fact open. `causedDisaster` links that failure to the disaster. Each of `requiresRebuild`, `requiresMove` and `requiresOther` links the disaster to the corresponding need.

`Hydraulic.building` is shared by both paragraphs, but the subject scope differs: Article 47(1) covers railway, highway or similar construction projects, while Article 47(2) covers construction projects generally. Record `building` under the subject scope of the paragraph at issue; the wider 47(2) scope must not establish the 47(1) notification and care duty.

Enter mining and hydraulic facts separately for the same covered project. Leave conflicting or missing evidence unresolved. Subtract the start time of the relevant hydraulic work from the notice time in exact common units. This reading of advance notice requires a negative difference. Confirmed simultaneity fails. Same-day records without a known order give `.unresolved`. The reference event is an interpretive choice. No minimum day count is assumed. Agreement terms, care, causation and necessity require external findings. The model leaves valuation, duplicate claims and other liabilities open.

### How can both paragraphs of Article 47 be checked together?

`jointInquiry.expected h projectScope n care` returns three findings in order. Do the notice and care duties apply? Was either requirement missed? Does the project owner bear the additional cost of downstream works? Enter `h.building` under paragraph 2. Use `projectScope` to record separately whether the project falls within the railway, highway or similar projects covered by paragraph 1. The list is open. Leave that finding unresolved if evidence is insufficient. Combine the construction fact and project scope only for the first two findings. Notice evidence `n` and protective care `care` determine compliance. Use the original `h` for the additional cost and the cost list.

For example, a project builds diversion works. The potential impact on pipeline protection is established. The works also impair existing downstream safeguards and make expansion necessary. Care was taken but no notice was given. While the scope of paragraph 1 remains unresolved, both the duty and the omission are unresolved. If the project falls within that scope, both are established. If independent grounds exclude it, both are ruled out. The added cost under paragraph 2 is established in all three cases. If timely notice and care are both proven, an omission can be ruled out even while scope remains unresolved.

### Reproduce the preflight for four paragraphs and five records

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_05_043 --articles 46 47 --file CnLaw/Semantics/Economic/PipelineProtection/ProtectionCosts.lean
```
