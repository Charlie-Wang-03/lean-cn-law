import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLicenseDisputes

/-!
# 《中华人民共和国专利法》第 53 至 63 条：强制许可的条件与限制

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验强制许可法定事由、半导体技术限制、主要供应国内市场要求、申请证据、许可权能与起诉期限的条件组合；
年数与月数以外部核定的整数表示。第 53 条第（一）项的「未实施或者未充分实施」与「无正当理由」
分别作为独立事实分量核定，不合并为单一参数。

-/

namespace CnLaw.Semantics.PatentCompulsoryLicense

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_auxiliary "三值逻辑 Bool 转换引理，非法律判断"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理，非法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 53, "1"⟩
  quotation := "有下列情形之一的，国务院专利行政部门根据具备实施条件的单位或者个人的申请，可以给予实施发明专利或者实用新型专利的强制许可：\n（一）专利权人自专利权被授予之日起满三年，且自提出专利申请之日起满四年，无正当理由未实施或者未充分实施其专利的；\n（二）专利权人行使专利权的行为被依法认定为垄断行为，为消除或者减少该行为对竞争产生的不利影响的。"

/-- 第 53 条第（一）项：专利权人自专利权被授予之日起满三年，且自提出专利申请之日起满四年，
无正当理由未实施或者未充分实施其专利。三个实质分量分别核定：`nonPractice` 只记录
「未实施或者未充分实施」的事实（实施充分为否定，未实施或者未充分实施为成立，证据未明为
未定）；`noJustifiedReason` 只记录「无正当理由」（存在正当理由为否定，无正当理由为成立）；
年限条件由两个非负整数门槛给出。成立要求三项全部确证，任一分量被否定即不成立。 -/
@[legal_model] def nonImplementationGround (yearsSinceGrant yearsSinceFiling : Nat)
    (nonPractice noJustifiedReason : FactStatus) : FactStatus :=
  (FactStatus.ofBool (3 ≤ yearsSinceGrant)).and
    ((FactStatus.ofBool (4 ≤ yearsSinceFiling)).and
      (nonPractice.and noJustifiedReason))

theorem non_implementation_ground_iff (g y : Nat) (p r : FactStatus) :
    nonImplementationGround g y p r = .established ↔
      3 ≤ g ∧ 4 ≤ y ∧ p = .established ∧ r = .established := by
  unfold nonImplementationGround
  simp [FactStatus.and_eq_established_iff, ofBool_established]

theorem non_implementation_ground_negated_iff (g y : Nat) (p r : FactStatus) :
    nonImplementationGround g y p r = .negated ↔
      ¬ 3 ≤ g ∨ ¬ 4 ≤ y ∨ p = .negated ∨ r = .negated := by
  unfold nonImplementationGround
  simp [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]

/-- 满三年、满四年且无正当理由、确属未实施或者未充分实施时，事由成立。 -/
theorem non_implementation_ground_of_insufficient_practice (g y : Nat) (p r : FactStatus)
    (hg : 3 ≤ g) (hy : 4 ≤ y) (hp : p = .established) (hr : r = .established) :
    nonImplementationGround g y p r = .established :=
  (non_implementation_ground_iff g y p r).mpr ⟨hg, hy, hp, hr⟩

/-- 实施充分（`nonPractice = .negated`）时，无论年限与理由如何，均不构成第（一）项事由。 -/
theorem non_implementation_ground_excluded_by_full_practice (g y : Nat) (p r : FactStatus)
    (hp : p = .negated) : nonImplementationGround g y p r = .negated := by
  unfold nonImplementationGround
  rw [hp]
  cases FactStatus.ofBool (3 ≤ g) <;> cases FactStatus.ofBool (4 ≤ y) <;> cases r <;> rfl

/-- 存在正当理由（`noJustifiedReason = .negated`）时，即便未实施或者未充分实施，也不构成事由。 -/
theorem non_implementation_ground_excluded_by_justified_reason (g y : Nat) (p r : FactStatus)
    (hr : r = .negated) : nonImplementationGround g y p r = .negated := by
  unfold nonImplementationGround
  rw [hr]
  cases FactStatus.ofBool (3 ≤ g) <;> cases FactStatus.ofBool (4 ≤ y) <;> cases p <;> rfl

/-- 年限门槛的边界：授权满二年或申请满三年均不成立，授权满三年且申请满四年才可能成立。 -/
theorem non_implementation_ground_years_boundary :
    nonImplementationGround 2 4 .established .established = .negated ∧
      nonImplementationGround 3 3 .established .established = .negated ∧
      nonImplementationGround 3 4 .established .established = .established := by
  decide

/-- 满足年限后区分实施情况：实施充分不构成事由；未充分实施但存在正当理由不构成事由；
无正当理由且未实施或者未充分实施才构成事由。 -/
theorem non_implementation_ground_after_thresholds_distinguishes_practice :
    nonImplementationGround 3 4 .negated .established = .negated ∧
      nonImplementationGround 3 4 .established .negated = .negated ∧
      nonImplementationGround 3 4 .established .established = .established := by
  decide

/-- 任一实质分量证据未明时，满足年限也不得认定为已成立；若另一分量已被否定则结果为否定。 -/
theorem non_implementation_ground_open_evidence_states :
    nonImplementationGround 4 5 .undetermined .established = .undetermined ∧
      nonImplementationGround 4 5 .established .undetermined = .undetermined ∧
      nonImplementationGround 4 5 .established .negated = .negated := by
  decide

/-- 第 53 至 56 条的强制许可事由。 -/
@[legal_model] structure CompulsoryFacts where
  yearsSinceGrant : Nat
  yearsSinceFiling : Nat
  /-- 未实施或者未充分实施；实施充分为否定。 -/
  nonPractice : FactStatus
  /-- 无正当理由；存在正当理由为否定。 -/
  noJustifiedReason : FactStatus
  monopolyFinding : FactStatus
  emergencyOrPublicInterest : FactStatus
  publicHealthExport : FactStatus
  dependentPatent : FactStatus

@[legal_model] def compulsoryGround (f : CompulsoryFacts) : FactStatus :=
  ((nonImplementationGround f.yearsSinceGrant f.yearsSinceFiling f.nonPractice
      f.noJustifiedReason).or
    f.monopolyFinding).or
    (f.emergencyOrPublicInterest.or (f.publicHealthExport.or f.dependentPatent))

theorem compulsory_ground_iff (f : CompulsoryFacts) :
    compulsoryGround f = .established ↔
      nonImplementationGround f.yearsSinceGrant f.yearsSinceFiling f.nonPractice
          f.noJustifiedReason = .established ∨
        f.monopolyFinding = .established ∨ f.emergencyOrPublicInterest = .established ∨
        f.publicHealthExport = .established ∨ f.dependentPatent = .established := by
  unfold compulsoryGround
  simp [or_established, or_assoc]

/-- 第 57 条：半导体技术的强制许可限于公共利益目的和第 53 条第（二）项垄断情形。 -/
@[legal_model] def semiconductorAllowed (isSemiconductor : Bool)
    (publicInterest monopoly : FactStatus) : FactStatus :=
  if isSemiconductor then publicInterest.or monopoly else .established

theorem semiconductor_allowed_iff (b : Bool) (p m : FactStatus) :
    semiconductorAllowed b p m = .established ↔
      (b = true → p = .established ∨ m = .established) := by
  unfold semiconductorAllowed
  cases b <;> simp [or_established]

/-- 第 58 条：除第 53 条第（二）项、第 55 条外，强制许可实施应主要为了供应国内市场。 -/
@[legal_model] def domesticSupplyRequired (monopolyBased publicHealthBased : Bool) : Bool :=
  !(monopolyBased || publicHealthBased)

theorem domestic_supply_required_iff (m p : Bool) :
    domesticSupplyRequired m p = true ↔ m = false ∧ p = false := by
  unfold domesticSupplyRequired
  cases m <;> cases p <;> decide

theorem domestic_supply_not_required_of_monopoly :
    domesticSupplyRequired true false = false := by decide

/-- 第 59 条：第 53 条第（一）项、第 56 条申请须证明曾以合理条件请求许可而未获许可。 -/
@[legal_model] def evidenceRequired (nonImplementationClaim dependentClaim : Bool) : Bool :=
  nonImplementationClaim || dependentClaim

theorem evidence_required_iff (a d : Bool) :
    evidenceRequired a d = true ↔ a = true ∨ d = true := by
  unfold evidenceRequired
  cases a <;> cases d <;> decide

/-- 第 61 条：取得强制许可的单位或者个人不享有独占实施权，也无权允许他人实施。 -/
@[legal_model] def exclusiveRightGranted : Bool := false

@[legal_model] def sublicenseAllowed : Bool := false

theorem compulsory_license_is_non_exclusive :
    exclusiveRightGranted = false ∧ sublicenseAllowed = false := by decide

/-- 第 63 条：对强制许可决定或使用费裁决不服的，自收到通知之日起三个月内起诉。 -/
@[legal_model] structure JudicialReviewFacts where
  isLicenceDecisionOrRoyaltyRuling : FactStatus
  monthsSinceReceipt : Nat

@[legal_model] def judicialReviewTimely (f : JudicialReviewFacts) : FactStatus :=
  f.isLicenceDecisionOrRoyaltyRuling.and (FactStatus.ofBool (f.monthsSinceReceipt ≤ 3))

theorem judicial_review_timely_iff (f : JudicialReviewFacts) :
    judicialReviewTimely f = .established ↔
      f.isLicenceDecisionOrRoyaltyRuling = .established ∧ f.monthsSinceReceipt ≤ 3 := by
  unfold judicialReviewTimely
  simp [FactStatus.and_eq_established_iff, ofBool_established]

theorem judicial_review_at_three_months :
    judicialReviewTimely ⟨.established, 3⟩ = .established := by
  unfold judicialReviewTimely
  decide

theorem judicial_review_after_three_months :
    judicialReviewTimely ⟨.established, 4⟩ = .negated := by
  unfold judicialReviewTimely
  decide

@[legal_model] structure ModuleJudgments where
  nonImplementationGround : Nat → Nat → FactStatus → FactStatus → FactStatus
  compulsoryGround : CompulsoryFacts → FactStatus
  semiconductorAllowed : Bool → FactStatus → FactStatus → FactStatus
  domesticSupplyRequired : Bool → Bool → Bool
  evidenceRequired : Bool → Bool → Bool
  exclusiveRightGranted : Bool
  sublicenseAllowed : Bool
  judicialReviewTimely : JudicialReviewFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨nonImplementationGround, compulsoryGround, semiconductorAllowed,
    domesticSupplyRequired, evidenceRequired, exclusiveRightGranted, sublicenseAllowed,
    judicialReviewTimely⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 54, "1"⟩,
        "在国家出现紧急状态或者非常情况时，或者为了公共利益的目的，国务院专利行政部门可以给予实施发明专利或者实用新型专利的强制许可。"⟩,
        .relatedProvision, "第 54 条规定紧急状态或公共利益目的的强制许可。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 55, "1"⟩,
        "为了公共健康目的，对取得专利权的药品，国务院专利行政部门可以给予制造并将其出口到符合中华人民共和国参加的有关国际条约规定的国家或者地区的强制许可。"⟩,
        .relatedProvision, "第 55 条规定公共健康目的下药品制造与出口的强制许可。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 56, "1"⟩,
        "一项取得专利权的发明或者实用新型比前已经取得专利权的发明或者实用新型具有显著经济意义的重大技术进步，其实施又有赖于前一发明或者实用新型的实施的，国务院专利行政部门根据后一专利权人的申请，可以给予实施前一发明或者实用新型的强制许可。"⟩,
        .relatedProvision, "第 56 条第 1 款规定从属专利的强制许可。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 57, "1"⟩,
        "强制许可涉及的发明创造为半导体技术的，其实施限于公共利益的目的和本法第五十三条第（二）项规定的情形。"⟩,
        .relatedProvision, "第 57 条规定半导体技术强制许可的适用范围。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 58, "1"⟩,
        "除依照本法第五十三条第（二）项、第五十五条规定给予的强制许可外，强制许可的实施应当主要为了供应国内市场。"⟩,
        .relatedProvision, "第 58 条规定原则上的国内市场供应要求及其例外。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 59, "1"⟩,
        "依照本法第五十三条第（一）项、第五十六条规定申请强制许可的单位或者个人应当提供证据，证明其以合理的条件请求专利权人许可其实施专利，但未能在合理的时间内获得许可。"⟩,
        .relatedProvision, "第 59 条规定特定强制许可申请的证据要求。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 61, "1"⟩,
        "取得实施强制许可的单位或者个人不享有独占的实施权，并且无权允许他人实施。"⟩,
        .relatedProvision, "第 61 条规定强制许可的非独占性与无权转许可。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 63, "1"⟩,
        "专利权人对国务院专利行政部门关于实施强制许可的决定不服的，专利权人和取得实施强制许可的单位或者个人对国务院专利行政部门关于实施强制许可的使用费的裁决不服的，可以自收到通知之日起三个月内向人民法院起诉。"⟩,
        .relatedProvision, "第 63 条规定对强制许可决定与使用费裁决的起诉期限。"⟩
    ]
    conclusion :=
      "第 53 条以授权满三年且申请满四年、未实施或者未充分实施、无正当理由三项分量同时成立，或垄断认定为事由；第 54 至 56 条另设紧急状态或公共利益、公共健康出口、从属专利事由；" ++
      "第 57、58、59、61、63 条分别限制半导体技术范围、国内市场供应、申请证据、许可权能与起诉期限。"
    scopeNote :=
      "仅核验法定条件组合；不判断是否实施或者充分实施、是否存在正当理由、是否垄断、是否具备实施条件、是否为半导体技术、是否符合公共健康目的、许可使用费数额及主管机关是否给予许可。"
    assumptions :=
      ["年数、月数为外部核定的整数；'满三年''满四年'按不少于处理，'三个月内'按不超过处理；第 53 条第（一）项的未实施或者未充分实施与无正当理由分别作为独立事实分量核定，不得合并为单一结论；FactStatus 采用强 Kleene 三值逻辑。"]
    externalFacts :=
      ["授权后年数、申请后年数、未实施或者未充分实施（独立分量：实施充分为否定）、有无正当理由（独立分量：存在正当理由为否定）、垄断行为认定、国家紧急状态或非常情况、公共利益目的、公共健康目的、专利药品与合格出口国家或地区、从属专利的显著经济意义与重大技术进步、实施依赖性、技术是否属于半导体、是否主要供应国内市场、合理条件请求及未获许可的事实、是否属于强制许可决定或使用费裁决、收到通知及经过月数。"]
  } moduleJudgments

end CnLaw.Semantics.PatentCompulsoryLicense
