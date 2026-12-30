---

## 缔结条约程序法 · 批准书与核准书的签署及对外手续

[《中华人民共和国缔结条约程序法》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276665.shtml)（1990年12月28日通过、公布并施行，`cn_02_020`）。
模块 `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`，命名空间 `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`。

在已选定适用款次的前提下，分别核对一份文书的签署和一次拟办手续。签署人、双多边属性、文书与对象的对应关系由外部核定。
`handling` 要求相应批准或核准已完成、由外交部办理且方式在该款列举内。
`signature` 单独核对签署及副署。任一核对通过均不能独立证明条约生效。

| 条款 | 文书与对外手续 | 公开定理 |
|---|---|---|
| 第七条第四款 | 条约和重要协定经批准后，双边与另一方互换批准书，多边向保存国或国际组织交存。主席签署且外交部长副署。 | `ratification_handling_iff`、`ratification_signature_iff`、`countersignature_boundary` |
| 第八条第二款 | 协定和其他具有条约性质的文件经核准后，双边可互换核准书或以外交照会相互通知业已核准，多边向有关保存国或国际组织交存。总理或外交部长可签署核准书。 | `approval_handling_iff`、`approval_signature_iff` |
| 两款对照 | 其他要素相符而完成状态或办理机关待核时保留待定。外交部长可单独签署核准书，不能代替主席签署批准书。单方发照会不足以成立相互通知。 | `pending_iff` |

两组匿名 `example` 分别核对照会方式和签署身份，仅检验上述列举。第十条的通知、生效条件及[《缔结条约管理办法》](https://xzfg.moj.gov.cn/law/download?LawID=1477&type=pdf)（国务院令第756号，2023年1月1日起施行）第二十八、二十九条的国内通知、声明及期限另行核对。
第八条第二款的 Lean 引文与仓内固定全国语料（`corpus/national/cn_02_020/articles/第008条.md`）及结构化规范快照（`CnLawNational.N.Constitutional.S020` 的 `i_16`）一致，作“交存核准书”；外交部网页版作“交存该核准书”，多一“该”字，不影响核准书交存规则与法学含义。

---

## 缔结条约程序法 · 谈判签署决定、批准、核准、备案登记与接受程序

模块 `CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling`，命名空间 `CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling`。

本模块承接 `Instruments`（第7条第4款、第8条第2款）与 `TreatyProcedureFull`（第1至4、6、10、11、13至21条），补齐本法第5、7（第1至3款）、8（第1款）、9、12条的全部三值（已查明、明确不符、待核）正面规则建模、边界定理与逐条原文—规则机器核验（NormVerify）投影，使全法 21 条均具备可执行规则模型。

| 条款 | 规范内容与关键边界 | 公开定理 |
|---|---|---|
| 第五条第一款 | 按中华人民共和国、中华人民共和国政府、中华人民共和国政府部门三类名义分别规定谈判签署决定与中方草案审核程序；保留政府名义“具体业务事项协定经国务院同意由部门审定草案”分支及部门名义“涉及重大问题或他部门职权报请国务院决定”分支；如实记录字面仅列“条约、协定”、未列“其他具有条约、协定性质的文件”的范围边界。 | `art5_omits_other_treaty_nature_literal`、`art5_para1_full_characterization`、`art5_para1_item2_specific_business_draft_iff` |
| 第五条第二款 | 经国务院审核决定的中方草案在谈判中需要作重要改动时，触发重新报请国务院审核决定义务；分开刻画义务是否触发与重报是否已履行，不因重报事实待核倒推义务未触发。 | `art5_para2_full_characterization` |
| 第七条第一至三款 | 全国人民代表大会常务委员会专属决定条约和重要协定的批准；第2款完整建模六类范围并保留第（六）项“其他须经批准的条约、协定”开放兜底；第3款分步刻画签署后报国务院审核、提请常委会决定批准与国家主席予以批准三环节。 | `art7_within_scope_iff`、`art7_para1_authority_iff`、`art7_para3_full_characterization` |
| 第八条第一款 | 仅适用于第7条第2款所列范围以外、经国务院规定或缔约各方议定须经核准的协定和其他具有条约性质的文件；签署后由外交部或国务院有关部门会同外交部报请国务院核准。属第7条第2款范围或范围待核时不得归入本款核准轨道。 | `art8_para1_full_characterization`、`art8_para1_art7_scope_exclusion_and_pending` |
| 第九条 | 无须全国人大常委会决定批准或国务院核准的协定签署后，部门名义协定由本部门送外交部登记，国家或政府名义协定由国务院有关部门报国务院备案；如实记录第9条字面仅列“协定”而未列“其他具有条约、协定性质的文件”的文本边界（全法域实务另查《缔结条约管理办法》第2、30条）。 | `art9_full_characterization`、`art9_omits_other_treaty_nature_literal` |
| 第十二条 | 第1款规定接受多边条约和协定一律由国务院决定；第2款要求多边条约或协定载有接受条款、经中国代表签署或无须签署、由外交部或有关部门会同外交部审查建议、国务院作出接受决定、外交部长签署接受书并由外交部办理手续；与第11条加入多边条约按第7条第2款分流常委会与国务院的规则形成对照。 | `art12_para1_authority_iff`、`art12_para2_full_characterization`、`art12_acceptance_asymmetry_vs_art11` |

### 全法逐条原文—规则机器核验（NormVerify）说明

本法 21 条（35 款、39 条抽取规范记录）已统一按 1990 年 12 月 28 日公布施行版接入逐条原文—规则机器核验（注册分片 `scripts/norm_verify_registrations/cn_02_020.json`，独立核验叶模块 `CnLaw/Generated/Constitutional/S020/NormVerify.lean`）：

- **全法实质字符映射与抽取记录核验**：全部 21 条的官方原文实质字符实现 100% 映射，全部 39 条抽取规范记录均通过类型化 `@[norm_projection]` 独立核验。
- **整条完备与上游截断上限**：第 1、2、3、8、9、10、12、13、14、15、16、17、18、19、20、21 条共 16 条达到整条机器核验完备；第 4、5、6、7、11 条共 5 条在仓内规范快照（`CnLawNational.N.Constitutional.S020`）中仅保留了冒号结尾的统领句引文而未录入其下属编号印刷分项原文，故整条状态按保守口径记为部分完成，但全部分项原文均已在语义模块中按精确款项路径逐字映射，待上游规范快照补全分项引文后即可自动晋级完备。

### 补登记原有研究

以下均来自全国法律语义体检首批成果（`CnLaw.Findings.NationalAudit.Constitutional`，合入于 PR #1716）。
登记每条定理只取一个主条号，完整关联见下表。含 `patched` 的两项是假设修补方案，三项原有线索的最终定性仍待法学专家复核。

| 线索与关联条款 | 原定理 |
|---|---|
| `bd55854f9038` 第2、5、6、8条，其他文件的谈判签署与委派 | `treaty_art5_art6_omits_other_treaty_nature_requiring_art8` |
| `26817f14d20f` 第2、8、9条，其他文件的备案或登记 | `treaty_art9_omits_other_treaty_nature_instrument`、`treaty_art9_patched_covers_other_treaty_nature` |
| `46e71bf5dfa6` 第3、7、11、12、19条，加入与接受的决定机关差异 | `treaty_art12_bypasses_npcsc_for_important_multilateral`、`treaty_art12_patched_matches_art11` |
