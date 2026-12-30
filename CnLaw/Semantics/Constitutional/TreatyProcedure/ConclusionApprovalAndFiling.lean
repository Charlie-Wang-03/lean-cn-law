import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments
import CnLaw.Semantics.Constitutional.TreatyProcedure.TreatyProcedureFull
import CnLaw.Findings.NationalAudit.Constitutional

/-!
# 《中华人民共和国缔结条约程序法》谈判签署决定、批准、核准、备案登记与接受程序（第5、7、8、9、12条）

对应全国目录 `cn_02_020`（1990年12月28日第七届全国人民代表大会常务委员会第十七次会议通过、
同日公布并自公布之日起施行）。全部引文逐字核对自仓内固定全文 `corpus/national/cn_02_020/articles/`。

本模块位于本法权威目录 `CnLaw/Semantics/Constitutional/TreatyProcedure/`，承接并补齐既有模块
`Instruments`（第7条第4款、第8条第2款）、`TreatyProcedureFull`（第1至4、6、10、11、13至21条）及
`CnLaw.Findings.NationalAudit.Constitutional`（第5、9、12条结构缺口发现）之外的全部正面规范建模，
使《缔结条约程序法》全法 21 条全部具备三值（`FactStatus`）可执行规则、全称刻画定理及逐条
`@[norm_projection]` 机器核验投影。

## 核心规则与显性边界证明
1. **第5条谈判和签署决定程序与草案重大改动重报**：
   - 第1款按三种缔约名义（中华人民共和国、中华人民共和国政府、中华人民共和国政府部门）分别规定建议、
     中方草案拟订、会商及审核决定程序，保留“具体业务事项协定经国务院同意由部门审定草案”及
     “涉及重大问题或其他部门职权报请国务院决定”分支；
   - 第2款规定经国务院审核决定的中方草案在谈判中需作重要改动时，必须重新报请国务院审核决定；
   - 依反隐藏冲突铁律，如实保留第5条字面仅列“条约、协定”（未列第2条、第8条所述“其他具有条约性质的文件”）之范围边界。
2. **第7条第1至3款批准权限、六类法定范围与二步批准程序**：
   - 第1款明定全国人民代表大会常务委员会决定条约和重要协定的批准；
   - 第2款完整建模六项法定范围，明确保留第（六）项“其他须经批准的条约、协定”开放兜底，不压缩为封闭清单；
   - 第3款建模签署后经外交部（或有关部门会同外交部）报请国务院审核 → 国务院提请全国人大常委会决定批准 →
     国家主席根据常委会决定予以批准的完整链条（与 `Instruments` 第7条第4款互换/交存批准书衔接）。
3. **第8条第1款国务院核准范围与前置报请程序**：
   - 限定于第7条第2款范围以外的协定和其他具有条约性质的文件，且须满足国务院规定须经核准或缔约各方议定须经核准、
     签署后经外交部（或有关部门会同外交部）报请国务院核准（与 `Instruments` 第8条第2款衔接）。
4. **第9条无须批准或核准协定的登记与备案分流**：
   - 仅当协定签署后且既无须全国人大常委会批准、亦无须国务院核准时适用；
   - 部门名义协定由本部门送外交部登记（例外分支），国家/政府名义协定由国务院有关部门报国务院备案（一般分支）；
   - 如实刻画第9条字面仅列“协定”而未列“其他具有条约、协定性质的文件”的文本边界。
5. **第12条接受多边条约和协定的国务院单轨决定与外长签署**：
   - 第1款一律由国务院决定接受多边条约和协定（与第11条按第7条第2款划分常委会/国务院双轨形成鲜明对照）；
   - 第2款要求多边条约或协定载有接受条款、经中国代表签署或者无须签署、由外交部或有关部门会同外交部审查建议、
     报请国务院作出接受决定、接受书由外交部长签署并由外交部办理具体手续。
-/

namespace CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Constitutional.ForeignRelationsTreaties.TreatyProcedureFull

@[legal_auxiliary "三值逻辑合取否定充要条件，不涉及具体法律判断"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取成立充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取否定充要条件，不涉及具体法律判断"]
private theorem fs_or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑取反成立充要条件，不涉及具体法律判断"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑取反否定充要条件，不涉及具体法律判断"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑列表全合取否定充要条件，不涉及具体法律判断"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    simp only [FactStatus.all, fs_and_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
      fs_all_eq_negated_iff]

@[legal_auxiliary "三值逻辑列表全析取成立充要条件，不涉及具体法律判断"]
private theorem fs_any_eq_established_iff : ∀ (xs : List FactStatus),
    FactStatus.any xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [FactStatus.any]
  | x :: xs => by
    simp only [FactStatus.any, fs_or_eq_established_iff, List.mem_cons, exists_eq_or_imp,
      fs_any_eq_established_iff]

@[legal_auxiliary "三值逻辑列表全析取否定充要条件，不涉及具体法律判断"]
private theorem fs_any_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.any xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.any]
  | x :: xs => by
    simp only [FactStatus.any, fs_or_eq_negated_iff, List.mem_cons, forall_eq_or_imp,
      fs_any_eq_negated_iff]

/-! ## 第5条：谈判和签署条约、协定的决定程序及中方草案重大改动重报 -/

/-- 第5条第1款审核决定主体枚举。 -/
@[legal_model, legal_non_action] inductive Art5DecisionAuthority where
  | stateCouncil
  | relevantDepartment
  | concludingDepartment
  | otherAuthority
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第5条第1款未授权作出谈判签署或草案审核决定的其他主体，用于验证越权边界"]
  Art5DecisionAuthority.otherAuthority

/-- 第5条第1款各分项涉及的拟订、会商、本部门决定、报请与审核动作。 -/
@[legal_model, legal_action] inductive Art5ProcedureAction where
  | proposeAndDraft
  | consultMFA
  | deptDecideWithinCompetence
  | submitToStateCouncil
  | reviewAndDecide
  deriving DecidableEq, Repr

@[legal_model] def art5DecisionAuthorities : LegalModel (List Art5DecisionAuthority) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 5, "1"⟩,
       "谈判和签署条约、协定的决定程序如下：\n（一）以中华人民共和国名义谈判和签署条约、协定，由外交部或者国务院有关部门会同外交部提出建议并拟订条约、协定的中方草案，报请国务院审核决定；\n（二）以中华人民共和国政府名义谈判和签署条约、协定，由外交部提出建议并拟订条约、协定的中方草案，或者由国务院有关部门提出建议并拟订条约、协定的中方草案，同外交部会商后，报请国务院审核决定。属于具体业务事项的协定，经国务院同意，协定的中方草案由国务院有关部门审核决定，必要时同外交部会商；\n（三）以中华人民共和国政府部门名义谈判和签署属于本部门职权范围内事项的协定，由本部门决定或者本部门同外交部会商后决定；涉及重大问题或者涉及国务院其他有关部门职权范围的，由本部门或者本部门同国务院其他有关部门会商后，报请国务院决定。协定的中方草案由本部门审核决定，必要时同外交部会商。"⟩
      "第5条第1款按缔约名义和事项性质，在国务院、国务院有关部门与本部门之间分配谈判签署及中方草案的审核决定权限。"
      "本款字面适用于“条约、协定”（部门名义项仅列“协定”），未明文列明第2条及第8条所述“其他具有条约、协定性质的文件”。")
    [("报请国务院审核决定；", .stateCouncil),
     ("协定的中方草案由国务院有关部门审核决定", .relevantDepartment),
     ("协定的中方草案由本部门审核决定", .concludingDepartment)]

@[legal_model] def art5DecisionAuthorityMapping :
    LegalModel.EnumerationMapping art5DecisionAuthorities :=
  art5DecisionAuthorities.mapAtoms
    [("报请国务院审核决定；", .stateCouncil),
     ("协定的中方草案由国务院有关部门审核决定", .relevantDepartment),
     ("协定的中方草案由本部门审核决定", .concludingDepartment)]

@[legal_model] def art5ProcedureActions : LegalModel (List Art5ProcedureAction) :=
  LegalModel.ofAtoms
    (Reading.literal
      art5DecisionAuthorities.reading.source
      "第5条第1款明列提出建议并拟订中方草案、同外交部会商、本部门职权范围内决定、报请国务院及审核决定五项程序动作。"
      "各动作的必选或可选地位依缔约名义及是否涉及重大问题或他部门职权区分。")
    [("由外交部提出建议并拟订条约、协定的中方草案", .proposeAndDraft),
     ("同外交部会商后，报请国务院审核决定", .consultMFA),
     ("由本部门决定或者本部门同外交部会商后决定", .deptDecideWithinCompetence),
     ("报请国务院决定", .submitToStateCouncil),
     ("由国务院有关部门审核决定", .reviewAndDecide)]

@[legal_model] def art5ProcedureActionMapping :
    LegalModel.EnumerationMapping art5ProcedureActions :=
  art5ProcedureActions.mapAtoms
    [("由外交部提出建议并拟订条约、协定的中方草案", .proposeAndDraft),
     ("同外交部会商后，报请国务院审核决定", .consultMFA),
     ("由本部门决定或者本部门同外交部会商后决定", .deptDecideWithinCompetence),
     ("报请国务院决定", .submitToStateCouncil),
     ("由国务院有关部门审核决定", .reviewAndDecide)]

@[legal_model] def art5ProcedureActionConcepts :
    LegalModel (Art5ProcedureAction → List Shared.ActionVocabulary.Action) :=
  art5ProcedureActions.withExpected
    (fun
      | .proposeAndDraft => [.submit, .draft]
      | .consultMFA => [.deliberate]
      | .deptDecideWithinCompetence => [.decide]
      | .submitToStateCouncil => [.submit]
      | .reviewAndDecide => [.examine, .decide])
    "将第5条第1款五项谈判签署前程序动作映射至共享动作词汇。"
    "具体名义分流与必经会商前提由 art5Para1Evaluate 判定。"

/-- 第5条第1款谈判和签署决定程序输入。 -/
@[legal_model] structure Art5Para1Facts where
  docCategory : TreatyDocCategory
  concludingName : ConcludingName
  proposedByMFAOrJointWithMFA : FactStatus
  proposedByDeptWithMFAConsultation : FactStatus
  isSpecificBusinessAgreement : FactStatus
  stateCouncilConsentedDeptDraftReview : FactStatus
  withinDeptCompetence : FactStatus
  involvesMajorOrOtherDeptMatter : FactStatus
  consultedOtherDeptsWhenNeeded : FactStatus
  decisionAuthority : Art5DecisionAuthority
  draftReviewAuthority : Art5DecisionAuthority
  deriving DecidableEq, Repr

/-- 第5条第1款分项输出：
- `coveredByArt5LiteralText`：文书与名义是否落入第5条字面范围（如实排除“其他具有条约、协定性质的文件”及部门名义“条约”）；
- `negotiationAndSigningDecisionValid`：谈判与签署决定主体及前置报请/会商程序是否合规；
- `chineseDraftReviewValid`：中方草案审核决定主体及前置条件是否合规。 -/
@[legal_model] structure Art5Para1Outcome where
  coveredByArt5LiteralText : FactStatus
  negotiationAndSigningDecisionValid : FactStatus
  chineseDraftReviewValid : FactStatus
  deriving DecidableEq, Repr

/-- 第5条第1款规则：
- （一）中华人民共和国名义（条约/协定）：外交部或有关部门会同外交部建议并拟订中方草案，报请国务院审核决定；
- （二）中华人民共和国政府名义（条约/协定）：外交部拟订或有关部门拟订并同外交部会商后，报请国务院审核决定；
  其中属于具体业务事项的协定，经国务院同意，中方草案可由国务院有关部门审核决定；
- （三）中华人民共和国政府部门名义（限于本部门职权范围内事项的协定）：不涉及重大问题或其他部门职权时由本部门决定；
  涉及重大问题或其他部门职权时须经本部门或会商他部门后报请国务院决定；中方草案由本部门审核决定；
- 字面未涵盖“其他具有条约、协定性质的文件”或非法定名义，返回 `.negated`（不隐藏范围缺口）。 -/
@[legal_model] def art5Para1Evaluate (f : Art5Para1Facts) : Art5Para1Outcome :=
  let authIs (a : Art5DecisionAuthority) (expected : Art5DecisionAuthority) : FactStatus :=
    FactStatus.ofBool (a == expected)
  match f.docCategory, f.concludingName with
  | .otherTreatyNatureDoc, _ => ⟨.negated, .negated, .negated⟩
  | _, .otherName => ⟨.negated, .negated, .negated⟩
  | .treaty, .prcGovernmentDepartment => ⟨.negated, .negated, .negated⟩
  | _, .prc =>
      let ok := FactStatus.all
        [f.proposedByMFAOrJointWithMFA,
         authIs f.decisionAuthority .stateCouncil]
      let draftOk := FactStatus.all
        [f.proposedByMFAOrJointWithMFA,
         authIs f.draftReviewAuthority .stateCouncil]
      ⟨.established, ok, draftOk⟩
  | _, .prcGovernment =>
      let proposalOk := f.proposedByMFAOrJointWithMFA.or f.proposedByDeptWithMFAConsultation
      let decOk := FactStatus.all
        [proposalOk, authIs f.decisionAuthority .stateCouncil]
      let deptDraftAllowed :=
        match f.docCategory with
        | .agreement =>
            FactStatus.all
              [f.isSpecificBusinessAgreement,
               f.stateCouncilConsentedDeptDraftReview,
               authIs f.draftReviewAuthority .relevantDepartment]
        | _ => .negated
      let scDraftOk := FactStatus.all [proposalOk, authIs f.draftReviewAuthority .stateCouncil]
      ⟨.established, decOk, scDraftOk.or deptDraftAllowed⟩
  | .agreement, .prcGovernmentDepartment =>
      let escalatedDec := FactStatus.all
        [f.involvesMajorOrOtherDeptMatter,
         f.consultedOtherDeptsWhenNeeded,
         authIs f.decisionAuthority .stateCouncil]
      let localDec := FactStatus.all
        [f.involvesMajorOrOtherDeptMatter.not,
         authIs f.decisionAuthority .concludingDepartment]
      let decOk := f.withinDeptCompetence.and (localDec.or escalatedDec)
      let draftOk := f.withinDeptCompetence.and (authIs f.draftReviewAuthority .concludingDepartment)
      ⟨.established, decOk, draftOk⟩

@[legal_model] def art5Para1Model : LegalModel (Art5Para1Facts → Art5Para1Outcome) :=
  art5DecisionAuthorities.withExpected art5Para1Evaluate
    "第5条第1款严格依缔约名义划分谈判签署决定与中方草案审核权限，并如实保留字面未列明“其他具有条约、协定性质的文件”的文本边界。"
    "不替代第6条代表委派与全权证书规定，亦不借部门规章隐性改写1990年法律字面范围。"

/-- 第5条第2款中方草案经谈判作重要改动重报输入。 -/
@[legal_model] structure Art5Para2Facts where
  draftReviewedByStateCouncil : FactStatus
  requiresImportantModificationAfterNegotiation : FactStatus
  resubmittedToStateCouncilForDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第5条第2款双分量输出：
- `resubmissionDutyTriggered`：是否触发重新报请国务院审核决定之义务；
- `resubmissionCompliant`：义务触发后是否已履行重新报请国务院审核决定义务。 -/
@[legal_model] structure Art5Para2Outcome where
  resubmissionDutyTriggered : FactStatus
  resubmissionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Para2Evaluate (f : Art5Para2Facts) : Art5Para2Outcome :=
  let triggered := f.draftReviewedByStateCouncil.and f.requiresImportantModificationAfterNegotiation
  { resubmissionDutyTriggered := triggered
    resubmissionCompliant := triggered.and f.resubmittedToStateCouncilForDecision }

@[legal_model] def art5Para2Model : LegalModel (Art5Para2Facts → Art5Para2Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 5, "2"⟩,
     "经国务院审核决定的条约、协定的中方草案，经谈判需要作重要改动的，重新报请国务院审核决定。"⟩
    "经国务院审核决定的中方草案在谈判中需要作重要改动时，触发重新报请国务院审核决定之义务；是否触发与是否已重报分立判定。"
    "不界定何种修改构成“重要改动”，该程度判断留作外部核定事实。"
    art5Para2Evaluate
    (externalFacts := ["中方草案是否已经国务院审核决定、谈判中是否需要作重要改动、是否已重新报请国务院审核决定。"])

/-- 第5条第1款反隐藏冲突定理：第2条与第8条覆盖的“其他具有条约、协定性质的文件”在第5条第1款字面未被列入，
与 `CnLaw.Findings.NationalAudit.Constitutional.treatyArt5Art6CoversLiteral` 结论一致。 -/
theorem art5_omits_other_treaty_nature_literal (f : Art5Para1Facts)
    (hOther : f.docCategory = .otherTreatyNatureDoc) :
    (art5Para1Evaluate f).coveredByArt5LiteralText = .negated ∧
    (art5Para1Evaluate f).negotiationAndSigningDecisionValid = .negated ∧
    (art5Para1Evaluate f).chineseDraftReviewValid = .negated ∧
    CnLaw.Findings.NationalAudit.Constitutional.treatyArt5Art6CoversLiteral .otherTreatyNature = false := by
  cases f with
  | mk dc nm _ _ _ _ _ _ _ _ _ =>
    dsimp at hOther
    subst hOther
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第5条第1款三类名义全称三态刻画定理：分别刻画国家名义、政府名义（含具体业务协定草案授权）及部门名义（含重大/跨部门上报国务院）的肯定与否定边界。 -/
theorem art5_para1_full_characterization (f : Art5Para1Facts) :
    ((art5Para1Evaluate f).coveredByArt5LiteralText = .established ↔
      (f.docCategory = .treaty ∨ f.docCategory = .agreement) ∧
      (f.concludingName = .prc ∨ f.concludingName = .prcGovernment ∨
        (f.docCategory = .agreement ∧ f.concludingName = .prcGovernmentDepartment))) ∧
    ((art5Para1Evaluate f).coveredByArt5LiteralText = .negated ↔
      f.docCategory = .otherTreatyNatureDoc ∨ f.concludingName = .otherName ∨
      (f.docCategory = .treaty ∧ f.concludingName = .prcGovernmentDepartment)) ∧
    (f.docCategory = .agreement → f.concludingName = .prc →
      ((art5Para1Evaluate f).negotiationAndSigningDecisionValid = .established ↔
        f.proposedByMFAOrJointWithMFA = .established ∧ f.decisionAuthority = .stateCouncil) ∧
      ((art5Para1Evaluate f).negotiationAndSigningDecisionValid = .negated ↔
        f.proposedByMFAOrJointWithMFA = .negated ∨ f.decisionAuthority ≠ .stateCouncil) ∧
      ((art5Para1Evaluate f).chineseDraftReviewValid = .established ↔
        f.proposedByMFAOrJointWithMFA = .established ∧ f.draftReviewAuthority = .stateCouncil) ∧
      ((art5Para1Evaluate f).chineseDraftReviewValid = .negated ↔
        f.proposedByMFAOrJointWithMFA = .negated ∨ f.draftReviewAuthority ≠ .stateCouncil)) ∧
    (f.docCategory = .agreement → f.concludingName = .prcGovernmentDepartment →
      ((art5Para1Evaluate f).negotiationAndSigningDecisionValid = .established ↔
        f.withinDeptCompetence = .established ∧
        ((f.involvesMajorOrOtherDeptMatter = .negated ∧ f.decisionAuthority = .concludingDepartment) ∨
         (f.involvesMajorOrOtherDeptMatter = .established ∧ f.consultedOtherDeptsWhenNeeded = .established ∧
          f.decisionAuthority = .stateCouncil))) ∧
      ((art5Para1Evaluate f).chineseDraftReviewValid = .established ↔
        f.withinDeptCompetence = .established ∧ f.draftReviewAuthority = .concludingDepartment) ∧
      ((art5Para1Evaluate f).chineseDraftReviewValid = .negated ↔
        f.withinDeptCompetence = .negated ∨ f.draftReviewAuthority ≠ .concludingDepartment)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases f with
    | mk dc nm _ _ _ _ _ _ _ _ _ => cases dc <;> cases nm <;> simp [art5Para1Evaluate]
  · cases f with
    | mk dc nm _ _ _ _ _ _ _ _ _ => cases dc <;> cases nm <;> simp [art5Para1Evaluate]
  · intro hDc hNm
    cases f with
    | mk dc nm mfa _ _ _ _ _ _ decA drA =>
      dsimp at hDc hNm; subst hDc; subst hNm
      cases mfa <;> cases decA <;> cases drA <;> (dsimp [art5Para1Evaluate]; decide)
  · intro hDc hNm
    cases f with
    | mk dc nm _ _ _ _ comp maj cons decA drA =>
      dsimp at hDc hNm; subst hDc; subst hNm
      cases comp <;> cases maj <;> cases cons <;> cases decA <;> cases drA <;>
        (dsimp [art5Para1Evaluate]; decide)

/-- 第5条第1款第（二）项具体业务事项协定草案授权边界定理：政府名义具体业务事项协定经国务院同意可由有关部门审定草案；
非具体业务协定或未经国务院同意时，部门不得绕过国务院单独审定中方草案。 -/
theorem art5_para1_item2_specific_business_draft_iff (f : Art5Para1Facts)
    (hDc : f.docCategory = .agreement) (hNm : f.concludingName = .prcGovernment) :
    ((art5Para1Evaluate f).negotiationAndSigningDecisionValid = .established ↔
      (f.proposedByMFAOrJointWithMFA = .established ∨ f.proposedByDeptWithMFAConsultation = .established) ∧
      f.decisionAuthority = .stateCouncil) ∧
    ((art5Para1Evaluate f).chineseDraftReviewValid = .established ↔
      ((f.proposedByMFAOrJointWithMFA = .established ∨ f.proposedByDeptWithMFAConsultation = .established) ∧
        f.draftReviewAuthority = .stateCouncil) ∨
      (f.isSpecificBusinessAgreement = .established ∧
       f.stateCouncilConsentedDeptDraftReview = .established ∧
       f.draftReviewAuthority = .relevantDepartment)) ∧
    ((art5Para1Evaluate f).chineseDraftReviewValid = .negated ↔
      ((f.proposedByMFAOrJointWithMFA = .negated ∧ f.proposedByDeptWithMFAConsultation = .negated) ∨
        f.draftReviewAuthority ≠ .stateCouncil) ∧
      (f.isSpecificBusinessAgreement = .negated ∨
       f.stateCouncilConsentedDeptDraftReview = .negated ∨
       f.draftReviewAuthority ≠ .relevantDepartment)) := by
  cases f with
  | mk dc nm mfa dept biz scOk _ _ _ decA drA =>
    dsimp at hDc hNm; subst hDc; subst hNm
    refine ⟨?_, ?_, ?_⟩
    · cases mfa <;> cases dept <;> cases decA <;> (dsimp [art5Para1Evaluate]; decide)
    · cases mfa <;> cases dept <;> cases biz <;> cases scOk <;> cases drA <;>
        (dsimp [art5Para1Evaluate]; decide)
    · cases mfa <;> cases dept <;> cases biz <;> cases scOk <;> cases drA <;>
        (dsimp [art5Para1Evaluate]; decide)

/-- 第5条第2款双分量完整三态刻画：分别锁死重报义务触发与重报义务履行，不因未查明重报事实反推未触发。 -/
theorem art5_para2_full_characterization (f : Art5Para2Facts) :
    ((art5Para2Evaluate f).resubmissionDutyTriggered = .established ↔
      f.draftReviewedByStateCouncil = .established ∧
      f.requiresImportantModificationAfterNegotiation = .established) ∧
    ((art5Para2Evaluate f).resubmissionDutyTriggered = .negated ↔
      f.draftReviewedByStateCouncil = .negated ∨
      f.requiresImportantModificationAfterNegotiation = .negated) ∧
    ((art5Para2Evaluate f).resubmissionCompliant = .established ↔
      f.draftReviewedByStateCouncil = .established ∧
      f.requiresImportantModificationAfterNegotiation = .established ∧
      f.resubmittedToStateCouncilForDecision = .established) ∧
    ((art5Para2Evaluate f).resubmissionCompliant = .negated ↔
      f.draftReviewedByStateCouncil = .negated ∨
      f.requiresImportantModificationAfterNegotiation = .negated ∨
      f.resubmittedToStateCouncilForDecision = .negated) := by
  cases f with
  | mk rev imp resub =>
    cases rev <;> cases imp <;> cases resub <;> decide

/-! ## 第7条第1至3款：全国人大常委会批准决定权、六类法定范围与签署后批准程序 -/

/-- 第7条第2款明列的六类须经全国人大常委会决定批准的条约和重要协定类别（含第6项开放兜底）。 -/
@[legal_model, legal_non_action] inductive Art7RatificationCategory where
  | politicalTreaty
  | territoryAndBoundary
  | judicialAssistanceAndExtradition
  | differsFromPRCLaw
  | partiesAgreedRatification
  | otherRequiringRatification
  deriving DecidableEq, Repr

@[legal_model] def art7Categories : LegalModel (List Art7RatificationCategory) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 7, "2"⟩,
       "前款规定的条约和重要协定是指：\n（一）友好合作条约、和平条约等政治性条约；\n（二）有关领土和划定边界的条约、协定；\n（三）有关司法协助、引渡的条约、协定；\n（四）同中华人民共和国法律有不同规定的条约、协定；\n（五）缔约各方议定须经批准的条约、协定；\n（六）其他须经批准的条约、协定。"⟩
      "第7条第2款列举五类具体条约、重要协定及第（六）项开放兜底“其他须经批准的条约、协定”。"
      "第（六）项构成开放兜底条款，是否属于其他须经批准的情形须由外部法学与立法实务核定，不得强行封闭。")
    [("友好合作条约、和平条约等政治性条约", .politicalTreaty),
     ("有关领土和划定边界的条约、协定", .territoryAndBoundary),
     ("有关司法协助、引渡的条约、协定", .judicialAssistanceAndExtradition),
     ("同中华人民共和国法律有不同规定的条约、协定", .differsFromPRCLaw),
     ("缔约各方议定须经批准的条约、协定", .partiesAgreedRatification),
     ("其他须经批准的条约、协定", .otherRequiringRatification)]

@[legal_model] def art7CategoryMapping : LegalModel.EnumerationMapping art7Categories :=
  art7Categories.mapAtoms
    [("友好合作条约、和平条约等政治性条约", .politicalTreaty),
     ("有关领土和划定边界的条约、协定", .territoryAndBoundary),
     ("有关司法协助、引渡的条约、协定", .judicialAssistanceAndExtradition),
     ("同中华人民共和国法律有不同规定的条约、协定", .differsFromPRCLaw),
     ("缔约各方议定须经批准的条约、协定", .partiesAgreedRatification),
     ("其他须经批准的条约、协定", .otherRequiringRatification)]

/-- 第7条第1款与第2款批准决定权归属审查输入。 -/
@[legal_model] structure Art7AuthorityFacts where
  organ : Art3TreatyOrgan
  matchesCategory : Art7RatificationCategory → FactStatus

/-- 第7条第2款六项类别的强克莱尼析取（含第6项开放兜底，任一项成立即落入须经批准范围）。 -/
@[legal_model] def art7WithinScope (m : Art7RatificationCategory → FactStatus) : FactStatus :=
  FactStatus.any
    [m .politicalTreaty,
     m .territoryAndBoundary,
     m .judicialAssistanceAndExtradition,
     m .differsFromPRCLaw,
     m .partiesAgreedRatification,
     m .otherRequiringRatification]

/-- 第7条第1、2款：属于第7条第2款所列六类之一时，批准决定权专属全国人大常委会。 -/
@[legal_model] def art7RatificationDecisionAuthorized (f : Art7AuthorityFacts) : FactStatus :=
  let isNPCSC : FactStatus :=
    match f.organ with
    | .npcStandingCommittee => .established
    | _ => .negated
  isNPCSC.and (art7WithinScope f.matchesCategory)

@[legal_model] def art7Para1Model : LegalModel (Art7AuthorityFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 7, "1"⟩,
     "条约和重要协定的批准由全国人民代表大会常务委员会决定。"⟩
    "条约和重要协定的批准决定权专属全国人民代表大会常务委员会；须经批准范围由第7条第2款六项开放列举确定。"
    "仅判定决定批准机关的适格性与范围触发，不含批准书签署及对外互换交存（见 Instruments 第7条第4款）。"
    art7RatificationDecisionAuthorized
    (methods := [.literal, .systematic])
    (supporting := [art7Categories.asRelatedSupport "第7条第2款界定须经全国人大常委会批准的六类条约和重要协定。"])
    (externalFacts := ["作出批准决定机关身份、条约或协定是否符合第7条第2款六项情形之一。"])

/-- 第7条第3款签署后报审、提请决定批准与主席批准二步程序输入。 -/
@[legal_model] structure Art7Para3Facts where
  signed : FactStatus
  submittedByMFAOrJointWithMFA : FactStatus
  reviewedByStateCouncil : FactStatus
  submittedByStateCouncilToNPCSC : FactStatus
  npcscDecidedRatification : FactStatus
  presidentRatifiedPursuantToDecision : FactStatus
  deriving DecidableEq, Repr

/-- 第7条第3款分步输出：区分报请审核决定阶段与国家主席最终批准完成。 -/
@[legal_model] structure Art7Para3Outcome where
  npcscDecisionStageReady : FactStatus
  ratificationCompleted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7Para3Evaluate (f : Art7Para3Facts) : Art7Para3Outcome :=
  let stage := FactStatus.all
    [f.signed, f.submittedByMFAOrJointWithMFA, f.reviewedByStateCouncil,
     f.submittedByStateCouncilToNPCSC, f.npcscDecidedRatification]
  { npcscDecisionStageReady := stage
    ratificationCompleted := stage.and f.presidentRatifiedPursuantToDecision }

@[legal_model] def art7Para3Model : LegalModel (Art7Para3Facts → Art7Para3Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 7, "3"⟩,
     "条约和重要协定签署后，由外交部或者国务院有关部门会同外交部，报请国务院审核；由国务院提请全国人民代表大会常务委员会决定批准；中华人民共和国主席根据全国人民代表大会常务委员会的决定予以批准。"⟩
    "条约和重要协定签署后的批准须依次完成报请国务院审核、提请全国人大常委会决定批准、国家主席根据常委会决定予以批准三环节。"
    "仅刻画第7条第3款国内批准流程；批准后互换或交存批准书及主席签署、外长副署由 Instruments 独立核对。"
    art7Para3Evaluate
    (externalFacts := ["条约或重要协定是否已签署、各机关审核提请决定与主席批准事实。"])

theorem art7_within_scope_iff (m : Art7RatificationCategory → FactStatus) :
    (art7WithinScope m = .established ↔
      m .politicalTreaty = .established ∨
      m .territoryAndBoundary = .established ∨
      m .judicialAssistanceAndExtradition = .established ∨
      m .differsFromPRCLaw = .established ∨
      m .partiesAgreedRatification = .established ∨
      m .otherRequiringRatification = .established) ∧
    (art7WithinScope m = .negated ↔
      m .politicalTreaty = .negated ∧
      m .territoryAndBoundary = .negated ∧
      m .judicialAssistanceAndExtradition = .negated ∧
      m .differsFromPRCLaw = .negated ∧
      m .partiesAgreedRatification = .negated ∧
      m .otherRequiringRatification = .negated) := by
  constructor
  · simp only [art7WithinScope, fs_any_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art7WithinScope, fs_any_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

theorem art7_para1_authority_iff (f : Art7AuthorityFacts) :
    (art7RatificationDecisionAuthorized f = .established ↔
      f.organ = .npcStandingCommittee ∧ art7WithinScope f.matchesCategory = .established) ∧
    (art7RatificationDecisionAuthorized f = .negated ↔
      f.organ ≠ .npcStandingCommittee ∨ art7WithinScope f.matchesCategory = .negated) := by
  cases f with
  | mk org m =>
    dsimp [art7RatificationDecisionAuthorized]
    generalize art7WithinScope m = s
    cases org <;> cases s <;> decide

theorem art7_para3_full_characterization (f : Art7Para3Facts) :
    ((art7Para3Evaluate f).npcscDecisionStageReady = .established ↔
      f.signed = .established ∧
      f.submittedByMFAOrJointWithMFA = .established ∧
      f.reviewedByStateCouncil = .established ∧
      f.submittedByStateCouncilToNPCSC = .established ∧
      f.npcscDecidedRatification = .established) ∧
    ((art7Para3Evaluate f).npcscDecisionStageReady = .negated ↔
      f.signed = .negated ∨
      f.submittedByMFAOrJointWithMFA = .negated ∨
      f.reviewedByStateCouncil = .negated ∨
      f.submittedByStateCouncilToNPCSC = .negated ∨
      f.npcscDecidedRatification = .negated) ∧
    ((art7Para3Evaluate f).ratificationCompleted = .established ↔
      f.signed = .established ∧
      f.submittedByMFAOrJointWithMFA = .established ∧
      f.reviewedByStateCouncil = .established ∧
      f.submittedByStateCouncilToNPCSC = .established ∧
      f.npcscDecidedRatification = .established ∧
      f.presidentRatifiedPursuantToDecision = .established) ∧
    ((art7Para3Evaluate f).ratificationCompleted = .negated ↔
      f.signed = .negated ∨
      f.submittedByMFAOrJointWithMFA = .negated ∨
      f.reviewedByStateCouncil = .negated ∨
      f.submittedByStateCouncilToNPCSC = .negated ∨
      f.npcscDecidedRatification = .negated ∨
      f.presidentRatifiedPursuantToDecision = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [art7Para3Evaluate, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · simp only [art7Para3Evaluate, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · simp only [art7Para3Evaluate, FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_assoc]
  · simp only [art7Para3Evaluate, fs_and_eq_negated_iff, fs_all_eq_negated_iff,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]

/-! ## 第8条第1款：第7条第2款范围以外的协定和其他具有条约性质文件的国务院核准程序 -/

/-- 第8条第1款国务院核准审查输入。 -/
@[legal_model] structure Art8Para1Facts where
  docCategory : TreatyDocCategory
  withinArt7Para2Scope : FactStatus
  stateCouncilPrescribedApproval : FactStatus
  partiesAgreedApproval : FactStatus
  signed : FactStatus
  submittedByMFAOrJointWithMFA : FactStatus
  approvedByStateCouncil : FactStatus
  deriving DecidableEq, Repr

/-- 第8条第1款分步输出：
- `requiresStateCouncilApproval`：是否属于第8条第1款须报请国务院核准的对象（须排除第7条第2款范围及普通“条约”）；
- `approvalSubmissionCompliant`：签署后经外交部（或有关部门会同外交部）报请并由国务院核准是否齐备。 -/
@[legal_model] structure Art8Para1Outcome where
  requiresStateCouncilApproval : FactStatus
  approvalSubmissionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8Para1Evaluate (f : Art8Para1Facts) : Art8Para1Outcome :=
  let eligibleDoc : FactStatus :=
    match f.docCategory with
    | .agreement | .otherTreatyNatureDoc => .established
    | .treaty => .negated
  let req := FactStatus.all
    [eligibleDoc,
     f.withinArt7Para2Scope.not,
     f.stateCouncilPrescribedApproval.or f.partiesAgreedApproval]
  let compliant := FactStatus.all
    [req, f.signed, f.submittedByMFAOrJointWithMFA, f.approvedByStateCouncil]
  { requiresStateCouncilApproval := req
    approvalSubmissionCompliant := compliant }

@[legal_model] def art8Para1Model : LegalModel (Art8Para1Facts → Art8Para1Outcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 8, "1"⟩,
     "本法第七条第二款所列范围以外的国务院规定须经核准或者缔约各方议定须经核准的协定和其他具有条约性质的文件签署后，由外交部或者国务院有关部门会同外交部，报请国务院核准。"⟩
    "第8条第1款仅适用于第7条第2款范围以外、经国务院规定或缔约各方议定须经核准的协定和其他具有条约性质的文件；签署后经外交部或有关部门会同外交部报请国务院核准。"
    "属第7条第2款范围的重要协定不得降格走第8条核准程序；核准后对外手续与核准书签署见 Instruments 第8条第2款。"
    art8Para1Evaluate
    (externalFacts := ["文书类别、是否落入第7条第2款范围、国务院规定或缔约方议定核准情况、签署及报请核准事实。"])

theorem art8_para1_full_characterization (f : Art8Para1Facts) :
    ((art8Para1Evaluate f).requiresStateCouncilApproval = .established ↔
      (f.docCategory = .agreement ∨ f.docCategory = .otherTreatyNatureDoc) ∧
      f.withinArt7Para2Scope = .negated ∧
      (f.stateCouncilPrescribedApproval = .established ∨ f.partiesAgreedApproval = .established)) ∧
    ((art8Para1Evaluate f).requiresStateCouncilApproval = .negated ↔
      f.docCategory = .treaty ∨
      f.withinArt7Para2Scope = .established ∨
      (f.stateCouncilPrescribedApproval = .negated ∧ f.partiesAgreedApproval = .negated)) ∧
    ((art8Para1Evaluate f).approvalSubmissionCompliant = .established ↔
      (f.docCategory = .agreement ∨ f.docCategory = .otherTreatyNatureDoc) ∧
      f.withinArt7Para2Scope = .negated ∧
      (f.stateCouncilPrescribedApproval = .established ∨ f.partiesAgreedApproval = .established) ∧
      f.signed = .established ∧
      f.submittedByMFAOrJointWithMFA = .established ∧
      f.approvedByStateCouncil = .established) ∧
    ((art8Para1Evaluate f).approvalSubmissionCompliant = .negated ↔
      f.docCategory = .treaty ∨
      f.withinArt7Para2Scope = .established ∨
      (f.stateCouncilPrescribedApproval = .negated ∧ f.partiesAgreedApproval = .negated) ∨
      f.signed = .negated ∨
      f.submittedByMFAOrJointWithMFA = .negated ∨
      f.approvedByStateCouncil = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art8Para1Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_not_eq_established_iff, fs_or_eq_established_iff]
    cases f.docCategory <;> simp
  · unfold art8Para1Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_not_eq_negated_iff, fs_or_eq_negated_iff]
    cases f.docCategory <;> simp
  · unfold art8Para1Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_not_eq_established_iff, fs_or_eq_established_iff, and_assoc]
    cases f.docCategory <;> simp
  · unfold art8Para1Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_not_eq_negated_iff, fs_or_eq_negated_iff, or_assoc]
    cases f.docCategory <;> simp

/-- 第8条第1款边界定理：落入第7条第2款范围的协定即使缔约各方议定核准，亦排除出第8条国务院核准轨道；
若是否属于第7条第2款范围尚未查明，且其余触发条件成立，则保持 `.undetermined` 不得塌缩为否定。 -/
theorem art8_para1_art7_scope_exclusion_and_pending
    (scP paP sig sub app : FactStatus) :
    (art8Para1Evaluate ⟨.agreement, .established, scP, paP, sig, sub, app⟩).requiresStateCouncilApproval = .negated ∧
    (art8Para1Evaluate ⟨.otherTreatyNatureDoc, .undetermined, .established, .negated, sig, sub, app⟩).requiresStateCouncilApproval = .undetermined := by
  cases scP <;> cases paP <;> cases sig <;> cases sub <;> cases app <;> decide

/-! ## 第9条：无须批准或核准协定的登记与备案分流（含“其他具有条约性质文件”文本边界） -/

/-- 第9条明列的两种事后登记备案程序渠道。 -/
@[legal_model, legal_non_action] inductive Art9PostSignChannel where
  | deptToMfaRegistration
  | relevantDeptToStateCouncilFiling
  | outsideArt9LiteralScope
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于刻画第9条字面仅列“协定”而未列明“其他具有条约、协定性质的文件”或非法定名义的范围边界"]
  Art9PostSignChannel.outsideArt9LiteralScope

@[legal_model] def art9Channels : LegalModel (List Art9PostSignChannel) :=
  LegalModel.ofAtoms
    (Reading.literal
      ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 9, "1"⟩,
       "无须全国人民代表大会常务委员会决定批准或者国务院核准的协定签署后，除以中华人民共和国政府部门名义缔结的协定由本部门送外交部登记外，其他协定由国务院有关部门报国务院备案。"⟩
      "第9条区分部门名义协定由本部门送外交部登记（例外）与其他无须批准核准协定由国务院有关部门报国务院备案（一般）两类渠道。"
      "第9条字面仅写“协定”，未列明第2条所涵括的“其他具有条约、协定性质的文件”；全法域实务另查《缔结条约管理办法》第2条与第30条。")
    [("由本部门送外交部登记", .deptToMfaRegistration),
     ("由国务院有关部门报国务院备案", .relevantDeptToStateCouncilFiling)]

@[legal_model] def art9ChannelMapping : LegalModel.EnumerationMapping art9Channels :=
  art9Channels.mapAtoms
    [("由本部门送外交部登记", .deptToMfaRegistration),
     ("由国务院有关部门报国务院备案", .relevantDeptToStateCouncilFiling)]

/-- 第9条登记备案审查输入。 -/
@[legal_model] structure Art9Facts where
  docCategory : TreatyDocCategory
  concludingName : ConcludingName
  requiresNPCSCRatification : FactStatus
  requiresStateCouncilApproval : FactStatus
  signed : FactStatus
  chosenChannel : Art9PostSignChannel
  submittedByProperBody : FactStatus
  deriving DecidableEq, Repr

/-- 第9条双分量输出：
- `art9Triggered`：是否落入第9条字面适用的无须批准或核准的已签署协定范围；
- `channelCompliant`：所选登记/备案渠道及报送主体是否符合第9条分流规则。 -/
@[legal_model] structure Art9Outcome where
  art9Triggered : FactStatus
  channelCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art9Evaluate (f : Art9Facts) : Art9Outcome :=
  let literalCovered : FactStatus :=
    match f.docCategory, f.concludingName with
    | .agreement, .prc => .established
    | .agreement, .prcGovernment => .established
    | .agreement, .prcGovernmentDepartment => .established
    | _, _ => .negated
  let triggered := FactStatus.all
    [literalCovered,
     f.requiresNPCSCRatification.not,
     f.requiresStateCouncilApproval.not,
     f.signed]
  let expectedChannelMatch : FactStatus :=
    match f.concludingName, f.chosenChannel with
    | .prcGovernmentDepartment, .deptToMfaRegistration => .established
    | .prc, .relevantDeptToStateCouncilFiling => .established
    | .prcGovernment, .relevantDeptToStateCouncilFiling => .established
    | _, _ => .negated
  { art9Triggered := triggered
    channelCompliant := FactStatus.all [triggered, expectedChannelMatch, f.submittedByProperBody] }

@[legal_model] def art9Model : LegalModel (Art9Facts → Art9Outcome) :=
  art9Channels.withExpected art9Evaluate
    "无须批准或核准的协定签署后，以政府部门名义缔结的由本部门送外交部登记，以国家或政府名义缔结的由国务院有关部门报国务院备案；字面不涵括非协定文书。"
    "不得因第9条字面未列明“其他具有条约、协定性质的文件”而隐性将其归入备案或登记；跨条缺口留交法学复核。"

theorem art9_full_characterization (f : Art9Facts) :
    ((art9Evaluate f).art9Triggered = .established ↔
      f.docCategory = .agreement ∧
      f.concludingName ≠ .otherName ∧
      f.requiresNPCSCRatification = .negated ∧
      f.requiresStateCouncilApproval = .negated ∧
      f.signed = .established) ∧
    ((art9Evaluate f).art9Triggered = .negated ↔
      f.docCategory ≠ .agreement ∨
      f.concludingName = .otherName ∨
      f.requiresNPCSCRatification = .established ∨
      f.requiresStateCouncilApproval = .established ∨
      f.signed = .negated) ∧
    ((art9Evaluate f).channelCompliant = .established ↔
      f.docCategory = .agreement ∧
      f.requiresNPCSCRatification = .negated ∧
      f.requiresStateCouncilApproval = .negated ∧
      f.signed = .established ∧
      f.submittedByProperBody = .established ∧
      ((f.concludingName = .prcGovernmentDepartment ∧ f.chosenChannel = .deptToMfaRegistration) ∨
       ((f.concludingName = .prc ∨ f.concludingName = .prcGovernment) ∧
        f.chosenChannel = .relevantDeptToStateCouncilFiling))) ∧
    ((art9Evaluate f).channelCompliant = .negated ↔
      f.docCategory ≠ .agreement ∨
      f.concludingName = .otherName ∨
      f.requiresNPCSCRatification = .established ∨
      f.requiresStateCouncilApproval = .established ∨
      f.signed = .negated ∨
      f.submittedByProperBody = .negated ∨
      (f.concludingName = .prcGovernmentDepartment ∧ f.chosenChannel ≠ .deptToMfaRegistration) ∨
      ((f.concludingName = .prc ∨ f.concludingName = .prcGovernment) ∧
       f.chosenChannel ≠ .relevantDeptToStateCouncilFiling)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold art9Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_not_eq_established_iff]
    cases f.docCategory <;> cases f.concludingName <;> simp
  · unfold art9Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_not_eq_negated_iff]
    cases f.docCategory <;> cases f.concludingName <;> simp
  · unfold art9Evaluate
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_not_eq_established_iff, and_assoc]
    cases f.docCategory <;> cases f.concludingName <;> cases f.chosenChannel <;> simp
  · unfold art9Evaluate
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_not_eq_negated_iff, or_assoc]
    cases f.docCategory <;> cases f.concludingName <;> cases f.chosenChannel <;> simp

/-- 第9条反隐藏冲突定理：第2条涵括的“其他具有条约、协定性质的文件”在既无须批准亦无须核准时，
在第9条字面不被纳入登记或备案范围，与 `CnLaw.Findings.NationalAudit.Constitutional.treatyArt9CoversLiteral` 一致。 -/
theorem art9_omits_other_treaty_nature_literal (nm : ConcludingName) (ch : Art9PostSignChannel)
    (sub : FactStatus) :
    art2InScope ⟨.bilateral, .otherTreatyNatureDoc, .established⟩ = .established ∧
    (art9Evaluate ⟨.otherTreatyNatureDoc, nm, .negated, .negated, .established, ch, sub⟩).art9Triggered = .negated ∧
    (art9Evaluate ⟨.otherTreatyNatureDoc, nm, .negated, .negated, .established, ch, sub⟩).channelCompliant = .negated ∧
    CnLaw.Findings.NationalAudit.Constitutional.treatyArt9CoversLiteral .otherTreatyNature .neitherRequired = false := by
  cases nm <;> cases ch <;> cases sub <;> decide

/-! ## 第12条：接受多边条约和协定的国务院决定与程序（及与第11条加入双轨对照） -/

/-- 第12条第1款接受决定权审查输入。 -/
@[legal_model] structure Art12AuthorityFacts where
  isMultilateral : FactStatus
  organ : Art3TreatyOrgan
  deriving DecidableEq, Repr

/-- 第12条第1款：接受多边条约和协定，由国务院决定（字面不按第7条第2款分流全国人大常委会）。 -/
@[legal_model] def art12AuthorityValid (f : Art12AuthorityFacts) : FactStatus :=
  let isSC : FactStatus :=
    match f.organ with
    | .stateCouncil => .established
    | _ => .negated
  f.isMultilateral.and isSC

@[legal_model] def art12Para1Model : LegalModel (Art12AuthorityFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 12, "1"⟩,
     "接受多边条约和协定，由国务院决定。"⟩
    "第12条第1款将接受多边条约和协定的决定权统一配置给国务院，未设第11条第2款第（一）项的全国人大常委会分流条款。"
    "此文本不对称仅忠实记录1990年法律原文，是否构成应予修补的立法瑕疵留交法学复核。"
    art12AuthorityValid
    (externalFacts := ["条约或协定是否属多边、作出接受决定的机关是否为国务院。"])

/-- 第12条第2款接受程序审查输入。 -/
@[legal_model] structure Art12ProcedureFacts where
  isMultilateral : FactStatus
  hasAcceptanceClause : FactStatus
  signedByChineseRep : FactStatus
  signatureNotRequired : FactStatus
  reviewedAndProposedByMFAOrJoint : FactStatus
  stateCouncilDecidedAcceptance : FactStatus
  instrumentSigner : CredentialSigner
  handledByMFA : FactStatus
  deriving DecidableEq, Repr

/-- 第12条第2款规则：多边条约或协定载有接受条款、经中国代表签署或者无须签署、
由外交部或有关部门会同外交部审查建议、报请国务院作出接受决定、接受书由外交部长签署且具体手续由外交部办理。 -/
@[legal_model] def art12ProcedureValid (f : Art12ProcedureFacts) : FactStatus :=
  let signerIsFM : FactStatus :=
    match f.instrumentSigner with
    | .foreignMinister => .established
    | _ => .negated
  let signOrExempt := f.signedByChineseRep.or f.signatureNotRequired
  FactStatus.all
    [f.isMultilateral,
     f.hasAcceptanceClause,
     signOrExempt,
     f.reviewedAndProposedByMFAOrJoint,
     f.stateCouncilDecidedAcceptance,
     signerIsFM,
     f.handledByMFA]

@[legal_model] def art12Para2Model : LegalModel (Art12ProcedureFacts → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_02_020", "1990-12-28", .ordinary 12, "2"⟩,
     "经中国代表签署的或者无须签署的载有接受条款的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出接受的决定。接受书由外交部长签署，具体手续由外交部办理。"⟩
    "第12条第2款要求同时具备多边、载有接受条款、经中国代表签署或无须签署、外交部或会同审查建议、国务院决定接受、外交部长签署接受书及外交部办理具体手续。"
    "接受书专属外交部长签署（区别于第7条第4款批准书与第8条第2款核准书）；本款未要求全国人大常委会审议。"
    art12ProcedureValid
    (externalFacts := ["是否多边、是否载有接受条款、签署或免签事实、审查建议、国务院决定、签署人身份与办理机关。"])

theorem art12_para1_authority_iff (f : Art12AuthorityFacts) :
    (art12AuthorityValid f = .established ↔
      f.isMultilateral = .established ∧ f.organ = .stateCouncil) ∧
    (art12AuthorityValid f = .negated ↔
      f.isMultilateral = .negated ∨ f.organ ≠ .stateCouncil) := by
  cases f with
  | mk m org =>
    cases m <;> cases org <;> decide

theorem art12_para2_full_characterization (f : Art12ProcedureFacts) :
    (art12ProcedureValid f = .established ↔
      f.isMultilateral = .established ∧
      f.hasAcceptanceClause = .established ∧
      (f.signedByChineseRep = .established ∨ f.signatureNotRequired = .established) ∧
      f.reviewedAndProposedByMFAOrJoint = .established ∧
      f.stateCouncilDecidedAcceptance = .established ∧
      f.instrumentSigner = .foreignMinister ∧
      f.handledByMFA = .established) ∧
    (art12ProcedureValid f = .negated ↔
      f.isMultilateral = .negated ∨
      f.hasAcceptanceClause = .negated ∨
      (f.signedByChineseRep = .negated ∧ f.signatureNotRequired = .negated) ∨
      f.reviewedAndProposedByMFAOrJoint = .negated ∨
      f.stateCouncilDecidedAcceptance = .negated ∨
      f.instrumentSigner ≠ .foreignMinister ∨
      f.handledByMFA = .negated) := by
  constructor
  · unfold art12ProcedureValid
    simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, fs_or_eq_established_iff]
    cases f.instrumentSigner <;> simp
  · unfold art12ProcedureValid
    simp only [fs_all_eq_negated_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, fs_or_eq_negated_iff]
    cases f.instrumentSigner <;> simp

/-- 第12条 vs 第11条反隐藏冲突定理：对于落入第7条第2款范围的重要多边条约，
第11条加入程序须经全国人大常委会决定（无常委会决定返回 `.negated`），而第12条接受程序仅凭国务院决定即可成立，
与 `CnLaw.Findings.NationalAudit.Constitutional.treaty_art12_bypasses_npcsc_for_important_multilateral` 结论相互印证。 -/
theorem art12_acceptance_asymmetry_vs_art11 :
    art11AccessionValid
      ⟨.established, .established, .established, .established, .negated, .established,
       .foreignMinister, .established⟩ = .negated ∧
    art12AuthorityValid ⟨.established, .stateCouncil⟩ = .established ∧
    art12ProcedureValid
      ⟨.established, .established, .established, .negated, .established, .established,
       .foreignMinister, .established⟩ = .established ∧
    CnLaw.Findings.NationalAudit.Constitutional.treatyArt12AcceptanceBodyLiteral true ≠
      CnLaw.Findings.NationalAudit.Constitutional.treatyArt11AccessionBody true := by
  decide

/-! ## 匿名边界与三态回归 -/

example :
    (art5Para2Evaluate ⟨.established, .established, .undetermined⟩).resubmissionDutyTriggered = .established ∧
    (art5Para2Evaluate ⟨.established, .established, .undetermined⟩).resubmissionCompliant = .undetermined ∧
    (art7Para3Evaluate ⟨.established, .established, .established, .established, .established, .undetermined⟩).npcscDecisionStageReady = .established ∧
    (art7Para3Evaluate ⟨.established, .established, .established, .established, .established, .undetermined⟩).ratificationCompleted = .undetermined ∧
    (art9Evaluate ⟨.agreement, .prcGovernmentDepartment, .negated, .negated, .established, .relevantDeptToStateCouncilFiling, .established⟩).channelCompliant = .negated ∧
    (art9Evaluate ⟨.agreement, .prcGovernmentDepartment, .negated, .negated, .established, .deptToMfaRegistration, .established⟩).channelCompliant = .established ∧
    art12ProcedureValid ⟨.established, .established, .negated, .established, .established, .established, .premier, .established⟩ = .negated := by
  decide

/-! ## 逐条原文—规则机器核验投影（第5、7条第1–3款、第8条第1款、第9条、第12条） -/

/-- 第5、7（第1–3款）、8（第1款）、9、12条逐款逐项规范条目枚举。 -/
@[legal_model, legal_non_action] inductive ConclusionNormClause where
  | art5p1Lead
  | art5p1Item1
  | art5p1Item2
  | art5p1Item3
  | art5p2ImportantDraftRevision
  | art7p1RatificationAuthority
  | art7p2ScopeLead
  | art7p2Item1
  | art7p2Item2
  | art7p2Item3
  | art7p2Item4
  | art7p2Item5
  | art7p2Item6
  | art7p3RatificationProcedure
  | art8p1ApprovalProcedure
  | art9p1FilingAndRegistration
  | art12p1AcceptanceAuthority
  | art12p2AcceptanceProcedure
  deriving DecidableEq, Repr

/-! ### 第5条投影与印刷分项逐字映射 -/

@[legal_model] def art5p1LeadModel : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 5) "1"
    "谈判和签署条约、协定的决定程序如下：").literalModel
    "第5条第1款统领句引出按三种名义划分的谈判和签署决定程序。"
    "上游抽取快照仅保留本统领句引文，第（一）至（三）项原文逐项映射见下方 1.1–1.3。"
    [.art5p1Lead]

@[legal_model] def art5p1LeadMapping : LegalModel.EnumerationMapping art5p1LeadModel :=
  art5p1LeadModel.mapSingleExplicit "谈判和签署条约、协定的决定程序如下" [.art5p1Lead]

@[norm_projection] def art5p1LeadProjection :
    LegalModel.EnumerationProjection art5p1LeadModel :=
  art5p1LeadMapping.statement .procedure "外交部、国务院有关部门"
    (decode := art5p1LeadMapping.decodeExact
      "谈判和签署条约、协定的决定程序"
      "谈判和签署条约、协定的决定程序如下")
    (wrongActors := ["全国人民代表大会常务委员会"])

@[legal_model] def art5p1Item1Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 5) "1.1"
    "（一）以中华人民共和国名义谈判和签署条约、协定，由外交部或者国务院有关部门会同外交部提出建议并拟订条约、协定的中方草案，报请国务院审核决定；").literalModel
    "第5条第1款第（一）项规定以中华人民共和国名义谈判签署条约、协定的决定程序。"
    "对应路径 1.1 完整原文。"
    [.art5p1Item1]

@[legal_model] def art5p1Item1Mapping : LegalModel.EnumerationMapping art5p1Item1Model :=
  art5p1Item1Model.mapSingleExplicit
    "以中华人民共和国名义谈判和签署条约、协定，由外交部或者国务院有关部门会同外交部提出建议并拟订条约、协定的中方草案，报请国务院审核决定"
    [.art5p1Item1]

@[legal_model] def art5p1Item2Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 5) "1.2"
    "（二）以中华人民共和国政府名义谈判和签署条约、协定，由外交部提出建议并拟订条约、协定的中方草案，或者由国务院有关部门提出建议并拟订条约、协定的中方草案，同外交部会商后，报请国务院审核决定。属于具体业务事项的协定，经国务院同意，协定的中方草案由国务院有关部门审核决定，必要时同外交部会商；").literalModel
    "第5条第1款第（二）项规定以中华人民共和国政府名义谈判签署条约、协定及具体业务协定草案审定程序。"
    "对应路径 1.2 完整原文。"
    [.art5p1Item2]

@[legal_model] def art5p1Item2Mapping : LegalModel.EnumerationMapping art5p1Item2Model :=
  art5p1Item2Model.mapSingleExplicit
    "以中华人民共和国政府名义谈判和签署条约、协定，由外交部提出建议并拟订条约、协定的中方草案，或者由国务院有关部门提出建议并拟订条约、协定的中方草案，同外交部会商后，报请国务院审核决定。属于具体业务事项的协定，经国务院同意，协定的中方草案由国务院有关部门审核决定，必要时同外交部会商"
    [.art5p1Item2]

@[legal_model] def art5p1Item3Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 5) "1.3"
    "（三）以中华人民共和国政府部门名义谈判和签署属于本部门职权范围内事项的协定，由本部门决定或者本部门同外交部会商后决定；涉及重大问题或者涉及国务院其他有关部门职权范围的，由本部门或者本部门同国务院其他有关部门会商后，报请国务院决定。协定的中方草案由本部门审核决定，必要时同外交部会商。").literalModel
    "第5条第1款第（三）项规定以政府部门名义谈判签署协定及重大/跨部门上报国务院程序。"
    "对应路径 1.3 完整原文。"
    [.art5p1Item3]

@[legal_model] def art5p1Item3Mapping : LegalModel.EnumerationMapping art5p1Item3Model :=
  art5p1Item3Model.mapSingleExplicit
    "以中华人民共和国政府部门名义谈判和签署属于本部门职权范围内事项的协定，由本部门决定或者本部门同外交部会商后决定；涉及重大问题或者涉及国务院其他有关部门职权范围的，由本部门或者本部门同国务院其他有关部门会商后，报请国务院决定。协定的中方草案由本部门审核决定，必要时同外交部会商"
    [.art5p1Item3]

@[legal_model] def art5p2ClauseModel : LegalModel (List ConclusionNormClause) :=
  art5Para2Model.withExpected [.art5p2ImportantDraftRevision]

@[legal_model] def art5p2ClauseMapping : LegalModel.EnumerationMapping art5p2ClauseModel :=
  art5p2ClauseModel.mapSingleExplicit
    "经国务院审核决定的条约、协定的中方草案，经谈判需要作重要改动的，重新报请国务院审核决定"
    [.art5p2ImportantDraftRevision]

@[norm_projection] def art5p2ClauseProjection :
    LegalModel.EnumerationProjection art5p2ClauseModel :=
  art5p2ClauseMapping.statement .procedure "国务院"
    (decode := art5p2ClauseMapping.decodeExact
      "对经审核决定的条约、协定中方草案，经谈判需要作重要改动的，重新报请国务院审核决定"
      "经国务院审核决定的条约、协定的中方草案，经谈判需要作重要改动的，重新报请国务院审核决定")
    (prerequisites := ["经国务院审核决定的条约、协定的中方草案", "经谈判需要作重要改动"])
    (wrongActors := ["外交部"])

/-! ### 第7条第1至3款投影与印刷分项逐字映射 -/

@[legal_model] def art7p1ClauseModel : LegalModel (List ConclusionNormClause) :=
  art7Para1Model.withExpected [.art7p1RatificationAuthority]

@[legal_model] def art7p1ClauseMapping : LegalModel.EnumerationMapping art7p1ClauseModel :=
  art7p1ClauseModel.mapSingleExplicit
    "条约和重要协定的批准由全国人民代表大会常务委员会决定"
    [.art7p1RatificationAuthority]

@[norm_projection] def art7p1ClauseProjection :
    LegalModel.EnumerationProjection art7p1ClauseModel :=
  art7p1ClauseMapping.statement .authority "全国人民代表大会常务委员会"
    (decode := art7p1ClauseMapping.decodeExact
      "决定条约和重要协定的批准"
      "条约和重要协定的批准由全国人民代表大会常务委员会决定")
    (wrongActors := ["国务院"])

@[legal_model] def art7p2LeadModel : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2"
    "前款规定的条约和重要协定是指：").literalModel
    "第7条第2款统领句界定前款须经全国人大常委会批准的条约和重要协定范围。"
    "上游抽取快照将六项内容合并入 what 字段而引文仅截留本统领句；各印刷项原文另见 2.1–2.6。"
    [.art7p2ScopeLead]

@[legal_model] def art7p2LeadMapping : LegalModel.EnumerationMapping art7p2LeadModel :=
  art7p2LeadModel.mapSingleExplicit "前款规定的条约和重要协定是指" [.art7p2ScopeLead]

@[norm_projection] def art7p2LeadProjection :
    LegalModel.EnumerationProjection art7p2LeadModel :=
  art7p2LeadMapping.statement .composition "全国人民代表大会常务委员会"
    (decode := art7p2LeadMapping.decodeExact
      "前款规定的条约和重要协定是指：（一）友好合作条约、和平条约等政治性条约；（二）有关领土和划定边界的条约、协定；（三）有关司法协助、引渡的条约、协定；（四）同中华人民共和国法律有不同规定的条约、协定；（五）缔约各方议定须经批准的条约、协定；（六）其他须经批准的条约、协定"
      "前款规定的条约和重要协定是指")
    (territorialScope := some "须经全国人民代表大会常务委员会批准的条约和重要协定的范围")
    (wrongActors := ["国务院"])

@[legal_model] def art7p2Item1Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.1"
    "（一）友好合作条约、和平条约等政治性条约；").literalModel
    "第7条第2款第（一）项政治性条约。" "对应路径 2.1。" [.art7p2Item1]
@[legal_model] def art7p2Item1Mapping : LegalModel.EnumerationMapping art7p2Item1Model :=
  art7p2Item1Model.mapSingleExplicit "友好合作条约、和平条约等政治性条约" [.art7p2Item1]

@[legal_model] def art7p2Item2Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.2"
    "（二）有关领土和划定边界的条约、协定；").literalModel
    "第7条第2款第（二）项领土与划界条约、协定。" "对应路径 2.2。" [.art7p2Item2]
@[legal_model] def art7p2Item2Mapping : LegalModel.EnumerationMapping art7p2Item2Model :=
  art7p2Item2Model.mapSingleExplicit "有关领土和划定边界的条约、协定" [.art7p2Item2]

@[legal_model] def art7p2Item3Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.3"
    "（三）有关司法协助、引渡的条约、协定；").literalModel
    "第7条第2款第（三）项司法协助与引渡条约、协定。" "对应路径 2.3。" [.art7p2Item3]
@[legal_model] def art7p2Item3Mapping : LegalModel.EnumerationMapping art7p2Item3Model :=
  art7p2Item3Model.mapSingleExplicit "有关司法协助、引渡的条约、协定" [.art7p2Item3]

@[legal_model] def art7p2Item4Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.4"
    "（四）同中华人民共和国法律有不同规定的条约、协定；").literalModel
    "第7条第2款第（四）项同我国法律有不同规定的条约、协定。" "对应路径 2.4。" [.art7p2Item4]
@[legal_model] def art7p2Item4Mapping : LegalModel.EnumerationMapping art7p2Item4Model :=
  art7p2Item4Model.mapSingleExplicit "同中华人民共和国法律有不同规定的条约、协定" [.art7p2Item4]

@[legal_model] def art7p2Item5Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.5"
    "（五）缔约各方议定须经批准的条约、协定；").literalModel
    "第7条第2款第（五）项缔约各方议定须经批准的条约、协定。" "对应路径 2.5。" [.art7p2Item5]
@[legal_model] def art7p2Item5Mapping : LegalModel.EnumerationMapping art7p2Item5Model :=
  art7p2Item5Model.mapSingleExplicit "缔约各方议定须经批准的条约、协定" [.art7p2Item5]

@[legal_model] def art7p2Item6Model : LegalModel (List ConclusionNormClause) :=
  (SourceText.inEdition ⟨"cn_02_020", "1990-12-28"⟩ (.ordinary 7) "2.6"
    "（六）其他须经批准的条约、协定。").literalModel
    "第7条第2款第（六）项其他须经批准的条约、协定开放兜底项。" "对应路径 2.6。" [.art7p2Item6]
@[legal_model] def art7p2Item6Mapping : LegalModel.EnumerationMapping art7p2Item6Model :=
  art7p2Item6Model.mapSingleExplicit "其他须经批准的条约、协定" [.art7p2Item6]

@[legal_model] def art7p3ClauseModel : LegalModel (List ConclusionNormClause) :=
  art7Para3Model.withExpected [.art7p3RatificationProcedure]

@[legal_model] def art7p3ClauseMapping : LegalModel.EnumerationMapping art7p3ClauseModel :=
  art7p3ClauseModel.mapSingleExplicit
    "条约和重要协定签署后，由外交部或者国务院有关部门会同外交部，报请国务院审核；由国务院提请全国人民代表大会常务委员会决定批准；中华人民共和国主席根据全国人民代表大会常务委员会的决定予以批准"
    [.art7p3RatificationProcedure]

@[norm_projection] def art7p3ClauseProjection :
    LegalModel.EnumerationProjection art7p3ClauseModel :=
  art7p3ClauseMapping.statement .procedure "外交部、国务院有关部门、国务院、全国人民代表大会常务委员会、中华人民共和国主席"
    (decode := art7p3ClauseMapping.decodeExact
      "条约和重要协定签署后的审核、决定批准、批准程序"
      "条约和重要协定签署后，由外交部或者国务院有关部门会同外交部，报请国务院审核；由国务院提请全国人民代表大会常务委员会决定批准；中华人民共和国主席根据全国人民代表大会常务委员会的决定予以批准")
    (prerequisites := ["条约和重要协定签署后"])
    (wrongActors := ["外交部"])

/-! ### 第8条第1款、第9条、第12条投影 -/

@[legal_model] def art8p1ClauseModel : LegalModel (List ConclusionNormClause) :=
  art8Para1Model.withExpected [.art8p1ApprovalProcedure]

@[legal_model] def art8p1ClauseMapping : LegalModel.EnumerationMapping art8p1ClauseModel :=
  art8p1ClauseModel.mapSingleExplicit
    "本法第七条第二款所列范围以外的国务院规定须经核准或者缔约各方议定须经核准的协定和其他具有条约性质的文件签署后，由外交部或者国务院有关部门会同外交部，报请国务院核准"
    [.art8p1ApprovalProcedure]

@[norm_projection] def art8p1ClauseProjection :
    LegalModel.EnumerationProjection art8p1ClauseModel :=
  art8p1ClauseMapping.statement .procedure "外交部、国务院有关部门、国务院"
    (decode := art8p1ClauseMapping.decodeExact
      "第七条第二款所列范围以外的国务院规定须经核准或者缔约各方议定须经核准的协定和其他具有条约性质的文件签署后，报请国务院核准"
      "本法第七条第二款所列范围以外的国务院规定须经核准或者缔约各方议定须经核准的协定和其他具有条约性质的文件签署后，由外交部或者国务院有关部门会同外交部，报请国务院核准")
    (prerequisites := [
      "本法第七条第二款所列范围以外",
      "国务院规定须经核准或者缔约各方议定须经核准",
      "协定和其他具有条约性质的文件签署后"])
    (wrongActors := ["全国人民代表大会常务委员会"])

@[legal_model] def art9p1ClauseModel : LegalModel (List ConclusionNormClause) :=
  art9Model.withExpected [.art9p1FilingAndRegistration]

@[legal_model] def art9p1ClauseMapping : LegalModel.EnumerationMapping art9p1ClauseModel :=
  art9p1ClauseModel.mapSingleExplicit
    "无须全国人民代表大会常务委员会决定批准或者国务院核准的协定签署后，除以中华人民共和国政府部门名义缔结的协定由本部门送外交部登记外，其他协定由国务院有关部门报国务院备案"
    [.art9p1FilingAndRegistration]

@[norm_projection] def art9p1ClauseProjection :
    LegalModel.EnumerationProjection art9p1ClauseModel :=
  art9p1ClauseMapping.statement .procedure "国务院有关部门、本部门"
    (decode := art9p1ClauseMapping.decodeExact
      "无须全国人民代表大会常务委员会决定批准或者国务院核准的协定签署后，除以政府部门名义缔结的协定由本部门送外交部登记外，其他协定由国务院有关部门报国务院备案"
      "无须全国人民代表大会常务委员会决定批准或者国务院核准的协定签署后，除以中华人民共和国政府部门名义缔结的协定由本部门送外交部登记外，其他协定由国务院有关部门报国务院备案")
    (prerequisites := ["无须全国人民代表大会常务委员会决定批准或者国务院核准的协定签署后"])
    (exceptions := ["以中华人民共和国政府部门名义缔结的协定由本部门送外交部登记"])
    (wrongActors := ["全国人民代表大会常务委员会"])

@[legal_model] def art12p1ClauseModel : LegalModel (List ConclusionNormClause) :=
  art12Para1Model.withExpected [.art12p1AcceptanceAuthority]

@[legal_model] def art12p1ClauseMapping : LegalModel.EnumerationMapping art12p1ClauseModel :=
  art12p1ClauseModel.mapSingleExplicit "接受多边条约和协定，由国务院决定" [.art12p1AcceptanceAuthority]

@[norm_projection] def art12p1ClauseProjection :
    LegalModel.EnumerationProjection art12p1ClauseModel :=
  art12p1ClauseMapping.statement .authority "国务院"
    (decode := art12p1ClauseMapping.decodeExact
      "决定接受多边条约和协定"
      "接受多边条约和协定，由国务院决定")
    (wrongActors := ["全国人民代表大会常务委员会"])

@[legal_model] def art12p2ClauseModel : LegalModel (List ConclusionNormClause) :=
  art12Para2Model.withExpected [.art12p2AcceptanceProcedure]

@[legal_model] def art12p2ClauseMapping : LegalModel.EnumerationMapping art12p2ClauseModel :=
  art12p2ClauseModel.mapSingleExplicit
    "经中国代表签署的或者无须签署的载有接受条款的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出接受的决定。接受书由外交部长签署，具体手续由外交部办理"
    [.art12p2AcceptanceProcedure]

@[norm_projection] def art12p2ClauseProjection :
    LegalModel.EnumerationProjection art12p2ClauseModel :=
  art12p2ClauseMapping.statement .procedure "外交部、国务院有关部门、国务院、外交部长"
    (decode := art12p2ClauseMapping.decodeExact
      "经中国代表签署的或者无须签署的载有接受条款的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出接受的决定；接受书由外交部长签署，具体手续由外交部办理"
      "经中国代表签署的或者无须签署的载有接受条款的多边条约、协定，由外交部或者国务院有关部门会同外交部审查后，提出建议，报请国务院作出接受的决定。接受书由外交部长签署，具体手续由外交部办理")
    (prerequisites := ["经中国代表签署的或者无须签署的载有接受条款的多边条约、协定"])
    (wrongActors := ["全国人民代表大会常务委员会"])

end CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling
