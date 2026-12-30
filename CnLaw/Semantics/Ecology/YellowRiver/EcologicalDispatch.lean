import CnLaw.Semantics.Ecology.YellowRiver.EcologicalProtection
import CnLaw.Semantics.Administrative.FixedFines.Ecology

/-!
# 《中华人民共和国黄河保护法》第37条与第111条 · 生态用水调度

[生态环境部公布的全文](https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml)
2022-10-30 通过，依第122条自 2023-04-01 施行。仅用于已核适用该版的同一工程。
第121条第1至3项的水体分类须另核，干流含入海流路，重要支流不能仅凭未列名排除。
前两款投影区分指标确定、备案与方案职责。仅第三款的规程内容进入第111条。
实际下泄量、改正期限、是否曾受警告均不替代未纳入事实。只核全国法拟案要件，
不处理地方裁量基准、一般减免、程序或执行。排除拟案不等于排除责任。
-/

namespace CnLaw.Semantics.YellowRiver.EcologicalDispatch

open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine
open CnLaw.Semantics.Ecology.YellowRiverProtectionDisjoint.EcologicalProtection

/-- 各记录所需核对的事实维度。 -/
@[legal_model, legal_non_action] inductive DutyFact where
  | centralOpinions | provincialOpinions | waterFiling | ecologyFiling
  | scientificBasis | resourceConditions | climate | ecologicalNeeds | livingAndProduction
  | planCompetence | planPreparation | planImplementation
  | coveredWaters | waterProject | inclusion
  deriving DecidableEq, Repr

@[legal_model] def central : LegalModel (List DutyFact) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 37) "1"
    "国务院水行政主管部门确定黄河干流、重要支流控制断面生态流量和重要湖泊生态水位的管控指标，应当征求并研究国务院生态环境、自然资源等主管部门的意见。").literalModel
    "中央确定干流、重要支流控制断面和重要湖泊指标时须征求并研究意见。"
    "按本款原文区分义务，不据此认定处罚机关权限。"
    [.centralOpinions]

@[legal_model] def centralTerms : LegalModel.EnumerationMapping central :=
  central.mapSingleExplicit "国务院水行政主管部门确定黄河干流、重要支流控制断面生态流量和重要湖泊生态水位的管控指标，应当征求并研究国务院生态环境、自然资源等主管部门的意见。"
    [.centralOpinions]

@[norm_projection] def centralProjection : LegalModel.EnumerationProjection central :=
  centralTerms.statement .duty "国务院水行政主管部门"
    (decode := centralTerms.decodeWrapped "国务院水行政主管部门" "。")
    (prerequisites := ["确定黄河干流、重要支流控制断面生态流量和重要湖泊生态水位的管控指标"])

@[legal_model] def province : LegalModel (List DutyFact) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 37) "1"
    "黄河流域省级人民政府水行政主管部门确定其他河流生态流量和其他湖泊生态水位的管控指标，应当征求并研究同级人民政府生态环境、自然资源等主管部门的意见，报黄河流域管理机构、黄河流域生态环境监督管理机构备案。").literalModel
    "省级确定其他河湖指标时须征求并研究意见，并向两个机构备案。"
    "按本款原文区分义务，不据此认定处罚机关权限。"
    [.provincialOpinions, .waterFiling, .ecologyFiling]

@[legal_model] def provinceTerms : LegalModel.EnumerationMapping province :=
  province.mapSingleExplicit "黄河流域省级人民政府水行政主管部门确定其他河流生态流量和其他湖泊生态水位的管控指标，应当征求并研究同级人民政府生态环境、自然资源等主管部门的意见，报黄河流域管理机构、黄河流域生态环境监督管理机构备案。"
    [.provincialOpinions, .waterFiling, .ecologyFiling]

@[norm_projection] def provinceProjection : LegalModel.EnumerationProjection province :=
  provinceTerms.statement .duty "黄河流域省级人民政府水行政主管部门"
    (decode := provinceTerms.decodeWrapped "黄河流域省级人民政府水行政主管部门" "。")
    (prerequisites := ["确定其他河流生态流量和其他湖泊生态水位的管控指标"])

@[legal_model] def science : LegalModel (List DutyFact) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 37) "1"
    "确定生态流量和生态水位的管控指标，应当进行科学论证，综合考虑水资源条件、气候状况、生态环境保护要求、生活生产用水状况等因素。").literalModel
    "两级均须科学论证并综合考虑所列因素，等字保留其他因素。"
    "按本款原文区分义务，不据此认定处罚机关权限。"
    [.scientificBasis, .resourceConditions, .climate, .ecologicalNeeds, .livingAndProduction]

@[legal_model] def scienceTerms : LegalModel.EnumerationMapping science :=
  science.mapSingleExplicit "确定生态流量和生态水位的管控指标，应当进行科学论证，综合考虑水资源条件、气候状况、生态环境保护要求、生活生产用水状况等因素。"
    [.scientificBasis, .resourceConditions, .climate, .ecologicalNeeds, .livingAndProduction]

@[norm_projection] def scienceProjection : LegalModel.EnumerationProjection science :=
  scienceTerms.statement .duty "确定生态流量和生态水位的管控指标的部门"
    (decode := scienceTerms.decodeWrapped "确定生态流量和生态水位的管控指标，" "。")
    (prerequisites := ["确定生态流量和生态水位的管控指标"])

@[legal_model] def plan : LegalModel (List DutyFact) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 37) "2"
    "黄河流域管理机构和黄河流域省级人民政府水行政主管部门按照职责分工，组织编制和实施生态流量和生态水位保障实施方案。").literalModel
    "两类机关按职责组织编制并实施保障方案。"
    "按本款原文区分义务，不据此认定处罚机关权限。"
    [.planCompetence, .planPreparation, .planImplementation]

@[legal_model] def planTerms : LegalModel.EnumerationMapping plan :=
  plan.mapSingleExplicit "黄河流域管理机构和黄河流域省级人民政府水行政主管部门按照职责分工，组织编制和实施生态流量和生态水位保障实施方案。"
    [.planCompetence, .planPreparation, .planImplementation]

@[norm_projection] def planProjection : LegalModel.EnumerationProjection plan :=
  planTerms.statement .duty "黄河流域管理机构和黄河流域省级人民政府水行政主管部门"
    (decode := planTerms.decodeWrapped "黄河流域管理机构和黄河流域省级人民政府水行政主管部门" "。")

@[legal_model] def dispatch : LegalModel (List DutyFact) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 37) "3"
    "黄河干流、重要支流水工程应当将生态用水调度纳入日常运行调度规程。").literalModel
    "仅核干流、重要支流水工程的日常运行调度规程是否纳入生态用水调度。"
    "按本款原文区分义务，不据此认定处罚机关权限。"
    [.coveredWaters, .waterProject, .inclusion]

@[legal_model] def dispatchTerms : LegalModel.EnumerationMapping dispatch :=
  dispatch.mapSingleExplicit "黄河干流、重要支流水工程应当将生态用水调度纳入日常运行调度规程。"
    [.coveredWaters, .waterProject, .inclusion]

@[norm_projection] def dispatchProjection : LegalModel.EnumerationProjection dispatch :=
  dispatchTerms.statement .duty "黄河干流、重要支流水工程"
    (decode := dispatchTerms.decodeWrapped "黄河干流、重要支流水工程" "。")

/-- 同一工程。已纳入时即使水体待核也能排除未纳入。旧模型只提供水体适用分量。 -/
@[legal_model] def breach : LegalModel (Art37Facts → FactStatus → FactStatus) :=
  dispatch.withExpected (fun f p =>
    FactStatus.all (dispatch.expected.map fun
      | .coveredWaters => (art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchDutyApplicable
      | .waterProject => p
      | .inclusion => f.ecoDispatchInDailySchedule.not
      | _ => .undetermined))
    (conclusion := "核对水体、工程属性与未纳入事实，三者均成立才确认本款违反。")

theorem breach_iff (f : Art37Facts) (p : FactStatus) :
    (breach.expected f p = .established ↔
      f.tier = some .mainstemOrMajorTributary ∧ p = .established ∧
      f.ecoDispatchInDailySchedule = .negated) ∧
    (breach.expected f p = .negated ↔
      (f.tier = some .majorLake ∨ f.tier = some .otherRiverOrLake) ∨
      p = .negated ∨ f.ecoDispatchInDailySchedule = .established) := by
  change (((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchDutyApplicable.and
      (p.and (f.ecoDispatchInDailySchedule.not.and .established))) = .established ↔ _) ∧
    (((art37EcoFlowAndDailyDispatch.expected f).dailyEcoDispatchDutyApplicable.and
      (p.and (f.ecoDispatchInDailySchedule.not.and .established))) = .negated ↔ _)
  simp only [FactStatus.and_established, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]
  rcases f with ⟨_|t, a,b,c,d,e,g,h⟩
  · simp [art37EcoFlowAndDailyDispatch, LegalModel.literal]
  · cases t <;> simp [art37EcoFlowAndDailyDispatch, LegalModel.literal]

theorem breach_pending_iff (f : Art37Facts) (p : FactStatus) :
    breach.expected f p = .undetermined ↔
      ¬ (f.tier = some .mainstemOrMajorTributary ∧ p = .established ∧
        f.ecoDispatchInDailySchedule = .negated) ∧
      ¬ ((f.tier = some .majorLake ∨ f.tier = some .otherRiverOrLake) ∨
        p = .negated ∨ f.ecoDispatchInDailySchedule = .established) :=
  FactStatus.eq_undetermined_iff_of_established_negated (breach_iff f p).1 (breach_iff f p).2

/-- 拟案的核对项目。两档的下限和上限均以元表示。 -/
@[legal_model, legal_non_action] inductive Check where
  | omission | competence | correctionIncluded | warningIncluded
  | ordinary (lo hi : Nat) | serious (lo hi : Nat)
  deriving DecidableEq, Repr

@[legal_model] def requirements : LegalModel (List Check) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_022", "2022-10-30"⟩ (.ordinary 111) "1"
    "违反本法规定，黄河干流、重要支流水工程未将生态用水调度纳入日常运行调度规程的，由有关主管部门按照职责分工，责令改正，给予警告，并处一万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款。").literalModel
    "有关主管部门依职责责令改正、给予警告并处罚款。两档均含端点。"
    "严重档只替换罚款幅度，承接改正与警告，不叠加两笔罚款。此读法待法学复核。"
    [.omission, .competence, .correctionIncluded, .warningIncluded,
     .ordinary 10000 100000, .serious 100000 500000]
    (supporting := [dispatch.asRelatedSupport "第37条第3款的规程纳入义务。"])
    (externalFacts := ["水体与工程性质、规程内容、具体机关职责、严重性及拟案各项内容均须查明。"])

@[legal_model] def requirementTerms : LegalModel.EnumerationMapping requirements :=
  requirements.mapEntries
    [("违反本法规定，黄河干流、重要支流水工程未将生态用水调度纳入日常运行调度规程的，由有关主管部门按照职责分工，", [.omission, .competence]),
     ("责令改正", [.correctionIncluded]),
     ("给予警告", [.warningIncluded]),
     ("并处一万元以上十万元以下罚款", [.ordinary 10000 100000]),
     ("情节严重的，并处十万元以上五十万元以下罚款。", [.serious 100000 500000])]

/-- i_227 的主体字段只抽到有关主管部门。职责分工来自完整引文，具体权限另核。
逐项解码普通段，漏列已知措施可比较出差异，未知词项或错档则保留待定。 -/
@[norm_projection] def penaltyProjection : LegalModel.EnumerationProjection requirements :=
  requirementTerms.statement .penalty "有关主管部门"
    (decode := fun text => do
      let [ordinary, serious] := text.splitOn "；" | none
      let context ← requirementTerms.decode "违反本法规定，黄河干流、重要支流水工程未将生态用水调度纳入日常运行调度规程的，由有关主管部门按照职责分工，"
      let measures ← requirementTerms.decodeSplit "，" "" "" ordinary
      let higher ← requirementTerms.decodeWrapped "" "。" serious
      guard (decide (List.Sublist measures
        [Check.correctionIncluded, .warningIncluded, .ordinary 10000 100000]))
      guard (serious.startsWith "情节严重的，")
      return context ++ measures ++ higher)
    (prerequisites := ["违反本法规定，黄河干流、重要支流水工程未将生态用水调度纳入日常运行调度规程"])
    (quantityConstraint := some "一万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款")
    (wrongStatements := ["责令改正，并处一万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款",
      "给予警告，并处一万元以上十万元以下罚款；情节严重的，并处十万元以上五十万元以下罚款"])

/-- 拟案金额以分计，已知漏罚记零。未知金额和已知漏罚分开。 -/
@[legal_model] structure Proposal where
  competent : FactStatus
  correction : FactStatus
  warning : FactStatus
  fen : Option Nat

/-- 仅就金额比较两种严重性补全。两个区间来自原文映射的元数。 -/
@[legal_model] def amount : LegalModel (FactStatus → Nat → FactStatus) :=
  requirements.withExpected (fun s n =>
    match requirements.expected with
    | [_, _, _, _, .ordinary a b, .serious c d] =>
      let low := accepts (.band false a b) n
      let high := accepts (.band false c d) n
      match s with
      | .established => .ofBool high
      | .negated => .ofBool low
      | .undetermined => if low == high then .ofBool low else .undetermined
    | _ => .undetermined)
    (conclusion := "金额须符合所选档位，严重性待核且两档判断相反时金额待定。")

/-- 对任一已在范围内的水工程，分别对照旧罚款模型。 -/
theorem amount_route (m t s : Bool) (n : Nat) (h : (m || t) = true) :
    amount.expected (.ofBool s) n = FactStatus.ofBool
      (accepts (FixedFine.YellowRiver.route m t true true s) n) := by
  cases m <;> cases t <;> cases s <;> first | rfl | contradiction

theorem amount_iff (s : FactStatus) (n : Nat) :
    (amount.expected s n = .established ↔
      (s = .negated ∧ 1000000 ≤ n ∧ n ≤ 10000000) ∨
      (s = .established ∧ 10000000 ≤ n ∧ n ≤ 50000000) ∨
      (s = .undetermined ∧ n = 10000000)) ∧
    (amount.expected s n = .negated ↔ n < 1000000 ∨ n > 50000000 ∨
      (s = .negated ∧ n > 10000000) ∨ (s = .established ∧ n < 10000000)) ∧
    (amount.expected s n = .undetermined ↔ s = .undetermined ∧
      1000000 ≤ n ∧ n ≤ 50000000 ∧ n ≠ 10000000) := by
  have ho := accepts_band false 10000 100000 n
  have hs := accepts_band false 100000 500000 n
  have reduce : amount.expected s n =
      let low := accepts (.band false 10000 100000) n
      let high := accepts (.band false 100000 500000) n
      match s with
      | .established => FactStatus.ofBool high
      | .negated => FactStatus.ofBool low
      | .undetermined => if low == high then FactStatus.ofBool low else .undetermined := by
    cases s <;> rfl
  rw [reduce]
  cases eo : accepts (.band false 10000 100000) n <;>
    cases es : accepts (.band false 100000 500000) n <;>
    cases s <;> simp [eo, es, FactStatus.ofBool] at ho hs ⊢ <;> omega

@[legal_model] def assess :
    LegalModel (Art37Facts → FactStatus → FactStatus → Proposal → FactStatus) :=
  requirements.withExpected (fun f p s x =>
    match requirements.expected with
    | [.omission, .competence, .correctionIncluded, .warningIncluded, .ordinary .., .serious ..] =>
      FactStatus.all [breach.expected f p, x.competent, x.correction, x.warning,
        (x.fen.map (amount.expected s)).getD .undetermined]
    | _ => .undetermined)
    (conclusion := "同一工程的违反、部门职责、改正、警告与单笔金额逐项核对。")

theorem assessment_iff (f : Art37Facts) (p s : FactStatus) (x : Proposal) :
    let a := (x.fen.map (amount.expected s)).getD .undetermined
    let checks := [breach.expected f p, x.competent, x.correction, x.warning, a]
    (assess.expected f p s x = .established ↔ ∀ v ∈ checks, v = .established) ∧
    (assess.expected f p s x = .negated ↔ ∃ v ∈ checks, v = .negated) ∧
    (assess.expected f p s x = .undetermined ↔
      (∀ v ∈ checks, v ≠ .negated) ∧ ∃ v ∈ checks, v = .undetermined) := by
  intro a checks
  exact ⟨FactStatus.all_eq_established_iff checks, FactStatus.all_eq_negated_iff checks,
    FactStatus.all_eq_undetermined_iff checks⟩

/-- 即使严重性未明，共同金额也不能替代权限或任一措施的证据。 -/
theorem common_endpoint (f : Art37Facts) (p s a c w : FactStatus) :
    assess.expected f p s ⟨a, c, w, some 10000000⟩ =
      FactStatus.all [breach.expected f p, a, c, w] := by
  cases s <;> rfl

/-- 在其他要件齐备时，仅查明严重性何时能改变金额核对结果。 -/
theorem severity_decisive (f : Art37Facts) (p : FactStatus)
    (hb : breach.expected f p = .established) (n : Nat) :
    let x : Proposal := ⟨.established, .established, .established, some n⟩
    (assess.expected f p .undetermined x = .undetermined ↔
      assess.expected f p .negated x ≠ assess.expected f p .established x) ∧
    (assess.expected f p .undetermined x = .undetermined ↔
      1000000 ≤ n ∧ n ≤ 50000000 ∧ n ≠ 10000000) := by
  intro x
  have hx (s : FactStatus) : assess.expected f p s x = amount.expected s n := by
    change FactStatus.all [breach.expected f p, .established, .established, .established,
      amount.expected s n] = _
    simp only [hb, FactStatus.all, FactStatus.established_and, FactStatus.and_established]
  simp only [hx]
  constructor
  · change (if accepts (.band false 10000 100000) n == accepts (.band false 100000 500000) n
        then FactStatus.ofBool (accepts (.band false 10000 100000) n) else .undetermined) =
        .undetermined ↔ FactStatus.ofBool (accepts (.band false 10000 100000) n) ≠
        FactStatus.ofBool (accepts (.band false 100000 500000) n)
    cases accepts (.band false 10000 100000) n <;>
      cases accepts (.band false 100000 500000) n <;> decide
  · simpa using (amount_iff .undetermined n).2.2

theorem missing_amount (f : Art37Facts) (p s a c w : FactStatus) :
    assess.expected f p s ⟨a, c, w, none⟩ = .undetermined ↔
      breach.expected f p ≠ .negated ∧ a ≠ .negated ∧ c ≠ .negated ∧ w ≠ .negated := by
  rw [(assessment_iff f p s ⟨a, c, w, none⟩).2.2]
  simp

end CnLaw.Semantics.YellowRiver.EcologicalDispatch
