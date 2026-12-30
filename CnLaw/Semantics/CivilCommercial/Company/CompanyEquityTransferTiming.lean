import CnLaw.Semantics.CivilCommercial.Company.LlcEquityTransfer
import CnLaw.Kernel.LegalModel.Builders

namespace CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.CompanyEquityTransferTiming
open CnLaw CnLaw.Organization
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.LlcEquityTransfer

@[legal_model, legal_non_action] inductive TransferTime where
  | before | onDay | after | unknown
  deriving DecidableEq, Repr
@[legal_model, legal_non_action] inductive Proceeding where
  | postReplyNewDecision | beforeReply | finalBeforeCompanyLawRetrial | unknown
  deriving DecidableEq, Repr
attribute [legal_auxiliary "转让发生在临界当日的待核输入，批复只明示之前和之后"] TransferTime.onDay
attribute [legal_auxiliary "转让日期尚未查明的输入状态"] TransferTime.unknown
attribute [legal_auxiliary "批复公布施行后的新裁判是模型的程序时间切分，不是原文明列类别"] Proceeding.postReplyNewDecision
attribute [legal_auxiliary "批复公布施行前的程序状态用于保留待核边界，不是原文明列类别"] Proceeding.beforeReply
attribute [legal_auxiliary "程序状态尚未查明的输入状态"] Proceeding.unknown

@[legal_model] structure Facts where
  time : TransferTime
  proceeding : Proceeding
  unmaturedTransfer : FactStatus
  defaulted : FactStatus

@[legal_model]
def newLawTiming (f : Facts) : FactStatus :=
  match f.proceeding, f.time with
  | .postReplyNewDecision, .before => .negated
  | .postReplyNewDecision, .after => .established
  | _, _ => .undetermined
@[legal_auxiliary "对接已有第八十八条实体模型"]
def entityFacts (f : Facts) : Art88Facts :=
  ⟨f.unmaturedTransfer, f.defaulted, .undetermined, .undetermined⟩

@[legal_model] def timingRule : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "company_law_art88_reply" "最高人民法院关于《中华人民共和国公司法》第八十八条第一款不溯及适用的批复", "2024-12-24", .body, "1"⟩
                 quotation := "2024年7月1日起施行的《中华人民共和国公司法》第八十八条第一款仅适用于2024年7月1日之后发生的未届出资期限的股权转让行为。对于2024年7月1日之前股东未届出资期限转让股权引发的出资责任纠纷，人民法院应当根据原公司法等有关法律的规定精神公平公正处理。" }
     methods := [.literal]
     conclusion := "批复施行后的新裁判分别给出原法处理方向、新法受让人义务及转让人补充责任。"
     scopeNote := "当日、批复前和既判再审待核；否定不排除其他责任。"
     supporting := [
       { source := { provision := ⟨.pending "company_law_art88_reply" "最高人民法院关于《中华人民共和国公司法》第八十八条第一款不溯及适用的批复", "2024-12-24", .body, "2"⟩, quotation := "本批复公布施行后，最高人民法院以前发布的司法解释与本批复规定不一致的，不再适用。" }, role := .relatedProvision, scopeNote := "仅限不一致范围。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 4, "1"⟩, quotation := "公司法施行前的法律事实引起的民事纠纷案件，当时的法律、司法解释没有规定而公司法作出规定的下列情形，适用公司法的规定：" }, role := .relatedProvision, scopeNote := "第四条总领。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 4, "1.1"⟩, quotation := "股东转让未届出资期限的股权，受让人未按期足额缴纳出资的，关于转让人、受让人出资责任的认定，适用公司法第八十八条第一款的规定；" }, role := .relatedProvision, scopeNote := "第四条第一项原文。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 7, "1"⟩, quotation := "公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的，适用当时的法律、司法解释的规定。" }, role := .relatedProvision, scopeNote := "既判再审特别规则。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 8, "1"⟩, quotation := "本规定自2024年7月1日起施行。" }, role := .relatedProvision, scopeNote := "生效日。" },
       { source := art88TransferContributionLiability.reading.source, role := .relatedProvision, scopeNote := "公司法第88条第1款，2023年修订版。" }]
     externalFacts := ["转让行为时间、程序状态、未届期及缴纳事实须外部认定；原法责任由法院判断。"] },
   fun f =>
     let entity := art88TransferContributionLiability.expected (entityFacts f)
     ((newLawTiming f).not.and f.unmaturedTransfer,
       (newLawTiming f).and entity.transfereePrimaryDutyUnmatured,
       (newLawTiming f).and entity.transferorSupplementaryLiabilityUnmatured)⟩


@[legal_model] def transferTimeScope : LegalModel (List TransferTime) :=
  LegalModel.ofAtoms timingRule.reading
    [("2024年7月1日之前", .before), ("2024年7月1日之后", .after)]

@[legal_model] def transferTimeMapping : LegalModel.EnumerationMapping transferTimeScope :=
  transferTimeScope.mapAtoms
    [("2024年7月1日之前", .before), ("2024年7月1日之后", .after)]

@[legal_model] def retrialScope : LegalModel (List Proceeding) :=
  LegalModel.ofAtoms
    { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 7, "1"⟩
                  quotation := "公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的，适用当时的法律、司法解释的规定。" }
      methods := [.literal]
      conclusion := "公司法施行前已经终审并进入再审的民事纠纷适用当时法律和司法解释。"
      scopeNote := "该类别仅表示第七条的再审程序，不预断与批复的关系。" }
    [("公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的", .finalBeforeCompanyLawRetrial)]

@[legal_model] def retrialMapping : LegalModel.EnumerationMapping retrialScope :=
  retrialScope.mapAtoms
    [("公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的", .finalBeforeCompanyLawRetrial)]


-- The bridge preserves both supplied facts and leaves both unrelated facts unknown.
theorem entity_facts_complete (f : Facts) :
    entityFacts f = ⟨f.unmaturedTransfer, f.defaulted, .undetermined, .undetermined⟩ := by
  rfl

-- This source is distinct from the supporting copy in timingRule.reading.
theorem retrial_source_complete : retrialScope.reading.source =
    { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 7, "1"⟩
      quotation := "公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的，适用当时的法律、司法解释的规定。" } := by
  rfl

-- Independent specification: explicit truth tables, not calls to the implementation.
@[legal_auxiliary "独立三态合取规格，供公开结果逐分量验证"]
def specAnd : FactStatus → FactStatus → FactStatus
  | .negated, _ | _, .negated => .negated
  | .established, .established => .established
  | _, _ => .undetermined

@[legal_auxiliary "独立的批复时际规格"]
def specTime : Proceeding → TransferTime → FactStatus
  | .postReplyNewDecision, .before => .negated
  | .postReplyNewDecision, .after => .established
  | _, _ => .undetermined

@[legal_auxiliary "独立三态否定规格"]
def specNot : FactStatus → FactStatus
  | .established => .negated
  | .negated => .established
  | .undetermined => .undetermined

-- These equalities bind the actual public entry point, not a parallel model.
theorem public_components_spec (f : Facts) :
    (timingRule.expected f).1 = specAnd (specNot (specTime f.proceeding f.time)) f.unmaturedTransfer ∧
    (timingRule.expected f).2.1 = specAnd (specTime f.proceeding f.time) f.unmaturedTransfer ∧
    (timingRule.expected f).2.2 = specAnd (specTime f.proceeding f.time) (specAnd f.unmaturedTransfer f.defaulted) := by
  cases f with
  | mk t p u d => cases t <;> cases p <;> cases u <;> cases d <;> decide

theorem timing_components (f : Facts) :
    (timingRule.expected f).1 = (newLawTiming f).not.and f.unmaturedTransfer ∧
    (timingRule.expected f).2.1 = (newLawTiming f).and f.unmaturedTransfer ∧
    (timingRule.expected f).2.2 = (newLawTiming f).and (f.unmaturedTransfer.and f.defaulted) := by
  exact ⟨rfl, rfl, rfl⟩

theorem timing_classification (f : Facts) : newLawTiming f =
    (match f.proceeding, f.time with
    | .postReplyNewDecision, .before => .negated
    | .postReplyNewDecision, .after => .established
    | _, _ => .undetermined) := by rfl

-- Lock the complete reading, including all sources, quotations and their order.
theorem reading_locked : timingRule.reading =
  { source := { provision := ⟨.pending "company_law_art88_reply" "最高人民法院关于《中华人民共和国公司法》第八十八条第一款不溯及适用的批复", "2024-12-24", .body, "1"⟩, quotation := "2024年7月1日起施行的《中华人民共和国公司法》第八十八条第一款仅适用于2024年7月1日之后发生的未届出资期限的股权转让行为。对于2024年7月1日之前股东未届出资期限转让股权引发的出资责任纠纷，人民法院应当根据原公司法等有关法律的规定精神公平公正处理。" }, methods := [.literal], conclusion := "批复施行后的新裁判分别给出原法处理方向、新法受让人义务及转让人补充责任。", scopeNote := "当日、批复前和既判再审待核；否定不排除其他责任。", supporting := [
       { source := { provision := ⟨.pending "company_law_art88_reply" "最高人民法院关于《中华人民共和国公司法》第八十八条第一款不溯及适用的批复", "2024-12-24", .body, "2"⟩, quotation := "本批复公布施行后，最高人民法院以前发布的司法解释与本批复规定不一致的，不再适用。" }, role := .relatedProvision, scopeNote := "仅限不一致范围。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 4, "1"⟩, quotation := "公司法施行前的法律事实引起的民事纠纷案件，当时的法律、司法解释没有规定而公司法作出规定的下列情形，适用公司法的规定：" }, role := .relatedProvision, scopeNote := "第四条总领。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 4, "1.1"⟩, quotation := "股东转让未届出资期限的股权，受让人未按期足额缴纳出资的，关于转让人、受让人出资责任的认定，适用公司法第八十八条第一款的规定；" }, role := .relatedProvision, scopeNote := "第四条第一项原文。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 7, "1"⟩, quotation := "公司法施行前已经终审的民事纠纷案件，当事人申请再审或者人民法院按照审判监督程序决定再审的，适用当时的法律、司法解释的规定。" }, role := .relatedProvision, scopeNote := "既判再审特别规则。" },
       { source := { provision := ⟨.pending "company_law_time_effect" "最高人民法院关于适用《中华人民共和国公司法》时间效力的若干规定", "2024-06-27", .ordinary 8, "1"⟩, quotation := "本规定自2024年7月1日起施行。" }, role := .relatedProvision, scopeNote := "生效日。" },
       { source := LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 88) "1" "股东转让已认缴出资但未届出资期限的股权的，由受让人承担缴纳该出资的义务；受让人未按期足额缴纳出资的，转让人对受让人未按期缴纳的出资承担补充责任。", role := .relatedProvision, scopeNote := "公司法第88条第1款，2023年修订版。" }], externalFacts := ["转让行为时间、程序状态、未届期及缴纳事实须外部认定；原法责任由法院判断。"] } := by rfl

theorem source_identity :
    timingRule.reading.source.provision.law = .pending "company_law_art88_reply" "最高人民法院关于《中华人民共和国公司法》第八十八条第一款不溯及适用的批复" ∧
    timingRule.reading.source.provision.article = .body ∧
    timingRule.reading.source.provision.paragraph = "1" := by decide

example : timingRule.expected ⟨.before, .postReplyNewDecision, .established, .established⟩ = (.established, .negated, .negated) := by decide
example : timingRule.expected ⟨.after, .postReplyNewDecision, .established, .established⟩ = (.negated, .established, .established) := by decide
example : timingRule.expected ⟨.after, .postReplyNewDecision, .established, .negated⟩ = (.negated, .established, .negated) := by decide
example : timingRule.expected ⟨.onDay, .postReplyNewDecision, .established, .established⟩ = (.undetermined, .undetermined, .undetermined) := by decide
example : timingRule.expected ⟨.after, .beforeReply, .established, .established⟩ = (.undetermined, .undetermined, .undetermined) := by decide
end CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.CompanyEquityTransferTiming
