## 社会保险基金管理：分类建账、专款专用、财政专户、投资限制与信息披露

模块 CnLaw.Semantics.Social.WorkInjury.SocialInsuranceFundManagement，命名空间 CnLaw.Semantics.Social.WorkInjury.SocialInsuranceFundManagement。

[《中华人民共和国社会保险法》](https://www.gov.cn/zhengce/2010-10/28/content_2602273.htm)（`cn_06_020`）2018-12-29 修正（主席令第25号），第八章「社会保险基金」第64—70条。该法既有语义目录为 `CnLaw/Semantics/Social/UnemploymentInsurance` 与 `CnLaw/Semantics/Social/WorkInjury`，canonical directory 为 `WorkInjury`；本专题按 `scripts/article_dedup_index.py --lookup cn_06_020 --json` 的结论落入既有目录，不新建平行目录。

| 条文 | 判断与边界 | 证明 |
| --- | --- | --- |
| 第64条第1款 | 五类社会保险基金：基本养老、基本医疗、工伤、失业、生育保险基金。仅基本医疗保险基金与生育保险基金可以合并建账及核算；合并范围含其他险种（含三险以上混合）或非例外配对的，构成未分别建账、分账核算的违反；未合并不违反。社会保险基金执行国家统一的会计制度，未执行即违反，不自行拟定会计制度内容。建账核算与第66条预算编制使用相互独立的事实变量；医保或生育与工伤等非例外险种合并均仍违反。 | `art64_five_funds`、`art64_accounting_exception`、`art64_accounting_non_exception_pair`、`art64_accounting_work_injury_excluded`、`art64_accounting_three_funds`、`art64_accounting_unknown_exception`、`art64_accounting_not_combined`、`art64_unified_accounting_breach_iff`、`art64_unified_accounting_compliant_iff`、`art64_unified_accounting_unknown`、`art64_art66_independent_facts`、`fundCatalogTerms` |
| 第64条第2款 | 社会保险基金专款专用，任何组织和个人不得侵占或者挪用；未专款专用、侵占或者挪用任一成立即违反。 | `art64_special_use_violation_iff`、`art64_special_use_clean_iff` |
| 第64条第3款 | 基本养老保险基金逐步实行全国统筹，其他社会保险基金逐步实行省级统筹；具体时间、步骤由国务院规定，不判断是否已经达到，也不自设时间表。 | `art64_pooling_pension`、`art64_pooling_others` |
| 第65条第1款 | 社会保险基金通过预算实现收支平衡；未通过预算实现收支平衡即违反。 | `art65_budget_balance_breach_iff` |
| 第65条第2款 | 实际出现支付不足时，县级以上人民政府给予补贴；收支平衡规则与支付不足为不同事实，预算平衡不决定补贴义务，不设统一补贴比例或金额。 | `art65_subsidy_iff`、`art65_subsidy_negated_iff`、`art65_outputs_independent`、`art65_balance_and_shortfall_cases` |
| 第66条 | 按统筹层次设立预算；基本医疗保险基金与生育保险基金合并编制为例外，其他各项按社会保险项目分别编制；违反分别编制须项目不同、实际合并编制且不落入例外三者同时成立，待核不认定违反；按统筹层次设立预算事实待核时违反状态保持待核。 | `art66_perLevel_breach_iff`、`art66_perLevel_unknown_pending`、`art66_separate_breach_iff`、`art66_separate_no_breach_iff`、`art66_unknown_exception_pending` |
| 第66条与《预算法》第11条第2款衔接 | 以兼容性适配器组合既有预算法 `Budget.Compilation.insuranceReview`：例外不成立时与预算法一般规则完全一致；例外成立时仅项目差异维度不判混编，统筹层次维度继续核对；例外待核时保留待核（同层次异项目合编、预算平衡时为待核；跨层次且合编仍直接成立混编），不把一般规则初筛当作审完例外后的确定结论。不修改预算法模型，不宣布两法冲突。 | `art66_adapter_agrees_with_budget_law`、`art66_lawful_merge_exception`、`art66_exception_keeps_pooling_level_dimension`、`art66_exception_undetermined_status`、`art66_exception_unknown_cases`、`art66_balanced_but_improper_pooling`、`art66_lawful_merge_unbalanced` |
| 第67条 | 社会保险基金预算、决算草案的编制、审核和批准依照法律和国务院规定执行；三个环节均须合规，任一被否定即整体不满足。不重复《预算法》一般分层编制规则。 | `art67_procedure_established_iff`、`art67_procedure_negated_iff` |
| 第68条 | 社会保险基金应当存入财政专户，未存入即违反；具体管理办法由国务院规定，不自行编造配套办法内容。 | `art68_deposit_breach_iff`、`art68_deposit_compliant_iff` |
| 第69条第1款 | 在保证安全的前提下，按照国务院规定投资运营实现保值增值；三项同时成立方符合，安全前提被否定即不符合。 | `art69_lawful_investment_iff`、`art69_safety_negated_excludes` |
| 第69条第2款 | 禁止违规投资运营、用于平衡其他政府预算、用于兴建改建办公场所及支付人员经费等，并保留「违反法律、行政法规规定挪作其他用途」的开放兜底；任一成立即违反，不作封闭枚举。政府向基金补贴与基金用于平衡其他政府预算资金流向相反，不构成冲突。 | `art69_prohibition_established_iff`、`art69_prohibition_negated_iff`、`art69_catchall_preserved`、`art69_catchall_only`、`art69_investment_operation_eq`、`art65_art69_flow_distinct_and_compatible` |
| 第70条 | 社会保险经办机构公布参加社会保险情况以及基金收入、支出、结余、收益五项；五项须全部公布，非经办机构不承担本项义务；法律未设具体披露周期，本模块不自设。 | `art70_disclosure_established_iff`、`art70_non_agency_negated`、`art70_missing_item_negated`、`disclosureTerms` |

全部三态输入均为已核事实：待核不当作否定。第64条建账核算与第66条预算编制分用独立事实，避免两条规则共用一个布尔值。在仓库根目录运行 `lake env lean CnLaw/Semantics/Social/WorkInjury/SocialInsuranceFundManagement.lean` 可复核全部定理。