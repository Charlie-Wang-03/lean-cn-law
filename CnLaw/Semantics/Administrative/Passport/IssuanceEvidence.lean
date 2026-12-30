import CnLaw.Semantics.Administrative.Passport.Issuance
import CnLaw.Semantics.Administrative.ExitEntryAndPassport.PassportAdministration

/-!
# 护照换补、宣布作废和两类限期拒发的证据边界

[《中华人民共和国护照法》](https://www.nia.gov.cn/n741440/n741547/c1014017/content.html)（2007-01-01 起施行的版本）。
把申请换补、依法应当宣布作废、已经发生无效事由分开核对。限期拒发则分别核刑罚执行完毕和被遣返回国两项起算事实，另查当前拒发事由。
-/

namespace CnLaw.Semantics.Administrative.Passport.IssuanceEvidence
open CnLaw.Organization
open CnLaw.Semantics.Passport.Issuance
open CnLaw.TimePeriod

theorem no_replacement_ground_iff (r : Replacement) :
    mayApply.expected r = .negated ↔
      (r.nearExpiry = .negated ∧ r.pagesNearlyUsed = .negated) ∧
      (r.damaged = .negated ∨ r.unusable = .negated) ∧
      (r.missing.lost = .negated ∧ r.missing.stolen = .negated) ∧
      r.otherJustifiedNeed = .negated := by
  simp only [mayApply, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem damage_requires_unusability (u : FactStatus) :
    mayApply.expected ⟨.negated, .negated, .established, u,
      ⟨.negated, .negated⟩, .negated⟩ = u := by
  cases u <;> rfl

theorem no_declaration_ground_iff (m : Missing) (n o : FactStatus) :
    declarationGround.expected m n o = .negated ↔
      (m.lost = .negated ∧ m.stolen = .negated) ∧ n = .negated ∧ o = .negated := by
  simp only [declarationGround, FactStatus.or_eq_negated_iff]

theorem invalidity_excluded_iff (f a b d : FactStatus) :
    invalid.expected f a b d = .negated ↔
      (f = .negated ∧ a = .negated) ∧ b = .negated ∧ d = .negated := by
  simp only [invalid, FactStatus.or_eq_negated_iff]

theorem missing_does_not_replace_declaration (r : Replacement) (n o declared : FactStatus)
    (h : r.missing.lost = .established ∨ r.missing.stolen = .established) :
    mayApply.expected r = .established ∧ declarationGround.expected r.missing n o = .established ∧
      invalid.expected .negated .negated .negated declared = declared := by
  obtain ⟨ha, hd⟩ := missing_routes r n o h
  exact ⟨ha, hd, by cases declared <;> rfl⟩

theorem unresolved_without_end_iff (d s lo hi : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    window d ⟨some s, none⟩ = .undetermined ↔ d.le lo = false ∧ hi.lt d = false := by
  obtain ⟨he, hn⟩ := unknown_end d s lo hi hd hs ord l u
  rw [FactStatus.eq_undetermined_iff_of_established_negated he hn]
  cases d.le lo <;> cases hi.lt d <;> decide

theorem expired_with_end_iff (d s lo hi e : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    window d ⟨some s, some e⟩ = .negated ↔
      e.valid = true ∧ lo.le e = true ∧ e.le hi = true ∧ d.le e = false := by
  rw [known_end d s lo hi e hd hs ord l u]
  split <;> simp [FactStatus.ofBool_eq_negated_iff] <;> grind

theorem temporary_excluded_iff (d : Ymd) (h : History) :
    temporary.expected d h = .negated ↔
      (h.borderCrimePunished = .negated ∨ window d h.completion = .negated) ∧
      (((h.returnedForExit = .negated ∧ h.returnedForStay = .negated) ∧
       h.returnedForWork = .negated) ∨ window d h.returnHome = .negated) := by
  simp only [temporary, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem completion_clock_alone (d : Ymd) (k r : Clock) :
    temporary.expected d ⟨.established, k, .negated, .negated, .negated, r⟩ =
      window d k := by
  simp [temporary, FactStatus.established_and,
    FactStatus.negated_and, FactStatus.or_negated]

theorem employment_return_clock (d : Ymd) (k r : Clock) (x y : FactStatus) :
    temporary.expected d ⟨.negated, k, x, y, .established, r⟩ =
      window d r := by
  simp [temporary, FactStatus.negated_and, FactStatus.or_established,
    FactStatus.established_and, FactStatus.negated_or]

theorem combined_pending_iff (c : Current) (d : Ymd) (h : History) :
    combined.expected c d h = .undetermined ↔
      (refusal.expected c = .undetermined ∧ temporary.expected d h ≠ .established) ∨
      (refusal.expected c ≠ .established ∧ temporary.expected d h = .undetermined) := by
  exact FactStatus.or_eq_undetermined_iff _ _

/-! ## 第15至17条　办案扣押、签发机关处置与同一本护照的效力 -/

open CnLaw
open CnLaw.Semantics.Administrative.ExitEntryAndPassport.PassportAdministration

/-- 全部记录指向同一本护照。拒交指该案件当事人拒交本证，收缴仅指签发机关收缴。 -/
@[legal_model] structure PassportFile where
  proceedings : Art15SeizureInput
  belongsToParty : FactStatus
  missing : Missing
  lostNationality : FactStatus
  otherGround : FactStatus
  forged : FactStatus
  altered : FactStatus
  obtainedByFraud : FactStatus
  declaredByIssuer : FactStatus
  collectedByIssuer : FactStatus
  constitutesCrime : FactStatus

/-- 分开列示授权、尚未落实的处置、无效事由及第17条的责任范围。 -/
@[legal_model] structure PassportReview where
  seizurePower : FactStatus
  requestPower : FactStatus
  declarationOutstanding : FactStatus
  fraudRemedyOutstanding : FactStatus
  invalidUnder16 : FactStatus
  fineWithinArticle17 : FactStatus
  criminalReservationApplies : FactStatus

@[legal_model] def reviewPassport : LegalModel (PassportFile → Nat → PassportReview) :=
  ⟨{ source := invalid.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art15CaseSeizure.reading.source, .relatedProvision, "限案件当事人的护照，核机关及办案需要。"⟩,
       ⟨art15p2Model.reading.source, .relatedProvision, "拒交时查提请权限。"⟩,
       ⟨declarationGround.reading.source, .relatedProvision, "另查宣布事由和是否已宣布。"⟩,
       ⟨art17FraudPassportPenalty.reading.source, .relatedProvision, "核签发机关两种处置、公安机关罚款及刑事保留。"⟩]
     conclusion := "提请权限不能证明已经宣布。骗取本身即属无效事由，签发机关收缴可以落实第17条的处置，但不能替代第16条第1款另有事由时的宣布。"
     scopeNote := "只核本法列明条件，不判扣押手续、处置时限、竞合或实际处罚。尚待处置指有依据且尚未采取相应措施，不认定逾期违法。"
     assumptions := ["沿用第15条办案需要贯穿两款的读法。第17条只核至少一种处置已落实，不判两者能否并用。"]
     externalFacts := ["当事人和护照的对应关系、办案及拒交事实、证件来源、丧失国籍、遗失被盗及其他有依据情形、签发机关实际处置、犯罪认定和拟罚金额（分）。"] },
   fun f fen =>
     let powers := art15CaseSeizure.expected f.proceedings
     let grounds := declarationGround.expected f.missing f.lostNationality f.otherGround
     -- 两种刑事认定下金额范围相同；不代填犯罪认定。
     let band := art17FraudPassportPenalty.expected false
     let inBand := decide (band.policeFineMinFen ≤ fen ∧ fen ≤ band.policeFineMaxFen)
     { seizurePower := powers.maySeizePassport.and f.belongsToParty
       requestPower := powers.mayRequestIssuerDeclareInvalid.and f.belongsToParty
       declarationOutstanding := grounds.and f.declaredByIssuer.not
       fraudRemedyOutstanding := f.obtainedByFraud.and (f.collectedByIssuer.or f.declaredByIssuer).not
       invalidUnder16 := invalid.expected f.forged f.altered f.obtainedByFraud f.declaredByIssuer
       fineWithinArticle17 := f.obtainedByFraud.and
         (.ofBool inBand)
       criminalReservationApplies := f.obtainedByFraud.and f.constitutesCrime }⟩

theorem request_for_this_passport_iff (f : PassportFile) (n : Nat) :
    (reviewPassport.expected f n).requestPower = .established ↔
      (reviewPassport.expected f n).seizurePower = .established ∧
      f.proceedings.partyRefusesToSurrender = .established := by
  simp only [reviewPassport, art15CaseSeizure, FactStatus.and_eq_established_iff]
  exact and_right_comm

theorem third_party_excluded (f : PassportFile) (n : Nat) (h : f.belongsToParty = .negated) :
    (reviewPassport.expected f n).seizurePower = .negated ∧
    (reviewPassport.expected f n).requestPower = .negated := by
  simp [reviewPassport, h, FactStatus.and_negated]

theorem request_without_invalidity_iff (f : PassportFile) (n : Nat) :
    ((reviewPassport.expected f n).requestPower = .established ∧
     (reviewPassport.expected f n).invalidUnder16 = .negated) ↔
      ((art15CaseSeizure.expected f.proceedings).mayRequestIssuerDeclareInvalid = .established ∧
        f.belongsToParty = .established) ∧
      (f.forged = .negated ∧ f.altered = .negated) ∧
      f.obtainedByFraud = .negated ∧ f.declaredByIssuer = .negated := by
  simp only [reviewPassport, FactStatus.and_eq_established_iff, invalid, FactStatus.or_eq_negated_iff]

theorem collection_leaves_declaration (f : PassportFile) (n : Nat)
    (hf : f.obtainedByFraud = .established) (hc : f.collectedByIssuer = .established) :
    (reviewPassport.expected f n).invalidUnder16 = .established ∧
    (reviewPassport.expected f n).fraudRemedyOutstanding = .negated ∧
    ((reviewPassport.expected f n).declarationOutstanding = .established ↔
      (f.missing.lost = .established ∨ f.missing.stolen = .established ∨
       f.lostNationality = .established ∨ f.otherGround = .established) ∧
      f.declaredByIssuer = .negated) := by
  simp [reviewPassport, invalid, declarationGround, hf, hc, FactStatus.or_established,
    FactStatus.established_or, FactStatus.established_and, FactStatus.not,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, or_assoc]
  cases f.declaredByIssuer <;> simp

theorem fraud_measures_iff (f : PassportFile) (n : Nat) :
    ((reviewPassport.expected f n).fraudRemedyOutstanding = .established ↔
      f.obtainedByFraud = .established ∧ f.collectedByIssuer = .negated ∧
        f.declaredByIssuer = .negated) ∧
    ((reviewPassport.expected f n).fineWithinArticle17 = .established ↔
      f.obtainedByFraud = .established ∧ 200000 ≤ n ∧ n ≤ 500000) ∧
    ((reviewPassport.expected f n).criminalReservationApplies = .established ↔
      f.obtainedByFraud = .established ∧ f.constitutesCrime = .established) := by
  simp [reviewPassport, art17FraudPassportPenalty, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.ofBool_eq_established_iff]
  grind

theorem uncertain_fraud_inside_band (f : PassportFile) (n : Nat)
    (hf : f.obtainedByFraud = .undetermined) (lo : 200000 ≤ n) (hi : n ≤ 500000) :
    (reviewPassport.expected f n).fineWithinArticle17 = .undetermined := by
  simp [reviewPassport, art17FraudPassportPenalty, hf, lo, hi]
  rfl

theorem pending_declaration_after_fraud (f : PassportFile) (n : Nat)
    (h : f.obtainedByFraud = .established) (d : f.declaredByIssuer = .undetermined) :
    (reviewPassport.expected f n).invalidUnder16 = .established ∧
    ((reviewPassport.expected f n).fraudRemedyOutstanding = .undetermined ↔
      f.collectedByIssuer ≠ .established) ∧
    (reviewPassport.expected f n).criminalReservationApplies = f.constitutesCrime := by
  simp only [reviewPassport, invalid, h, d, FactStatus.established_or,
    FactStatus.or_established, FactStatus.established_and]
  cases f.collectedByIssuer <;> decide

/-- 用同一案件作对照。法院办案需要和当事人拒交已核，另查证件归属和实际处置。 -/
@[legal_auxiliary "第15至17条对照算例的共同证据"]
private def courtFile : PassportFile :=
  { proceedings := ⟨.established, .negated, .negated, .negated, .negated,
      .established, .established⟩
    belongsToParty := .established
    missing := ⟨.negated, .negated⟩
    lostNationality := .negated
    otherGround := .negated
    forged := .negated
    altered := .negated
    obtainedByFraud := .negated
    declaredByIssuer := .negated
    collectedByIssuer := .negated
    constitutesCrime := .undetermined }

example :
    (reviewPassport.expected courtFile 0).requestPower = .established ∧
    (reviewPassport.expected courtFile 0).invalidUnder16 = .negated ∧
    (reviewPassport.expected { courtFile with belongsToParty := .undetermined } 0).requestPower =
      .undetermined ∧
    (reviewPassport.expected { courtFile with belongsToParty := .negated } 0).requestPower =
      .negated := by decide

example :
    (reviewPassport.expected { courtFile with declaredByIssuer := .undetermined } 0).invalidUnder16 =
      .undetermined ∧
    (reviewPassport.expected { courtFile with declaredByIssuer := .established } 0).invalidUnder16 =
      .established := by decide

example :
    let f := { courtFile with obtainedByFraud := .established, lostNationality := .established }
    let collected := reviewPassport.expected { f with collectedByIssuer := .established } 200000
    let declared := reviewPassport.expected { f with declaredByIssuer := .established } 200000
    (reviewPassport.expected f 200000).invalidUnder16 = .established ∧
    (reviewPassport.expected f 200000).fraudRemedyOutstanding = .established ∧
    collected.fraudRemedyOutstanding = .negated ∧ collected.declarationOutstanding = .established ∧
    declared.fraudRemedyOutstanding = .negated ∧ declared.declarationOutstanding = .negated := by
  decide

example :
    let f := { courtFile with obtainedByFraud := .established }
    (reviewPassport.expected f 199999).fineWithinArticle17 = .negated ∧
    (reviewPassport.expected f 200000).fineWithinArticle17 = .established ∧
    (reviewPassport.expected f 500000).fineWithinArticle17 = .established ∧
    (reviewPassport.expected f 500001).fineWithinArticle17 = .negated ∧
    (reviewPassport.expected f 500000).criminalReservationApplies = .undetermined := by decide

/-- 第15条两项权限在全部三态输入下分别取决于法定机关、办案需要、归属和拒交。 -/
theorem same_passport_powers (f : PassportFile) (n : Nat) :
    let r := f.proceedings
    let organ := FactStatus.any [r.isPeoplesCourt, r.isPeoplesProcuratorate,
      r.isPublicSecurityOrgan, r.isStateSecurityOrgan, r.isAdminSupervisionOrgan]
    (reviewPassport.expected f n).seizurePower =
      (organ.and r.neededForCaseHandling).and f.belongsToParty ∧
    (reviewPassport.expected f n).requestPower =
      ((organ.and r.neededForCaseHandling).and r.partyRefusesToSurrender).and f.belongsToParty := by
  simp only [reviewPassport, art15CaseSeizure, FactStatus.any, FactStatus.or_negated]
  cases f.proceedings.isPeoplesCourt <;> cases f.proceedings.isPeoplesProcuratorate <;>
    cases f.proceedings.isPublicSecurityOrgan <;> cases f.proceedings.isStateSecurityOrgan <;>
    cases f.proceedings.isAdminSupervisionOrgan <;> constructor <;> rfl

/-- 第16条四个独立无效事由均参与最终的三态判断。 -/
theorem same_passport_invalidity (f : PassportFile) (n : Nat) :
    (reviewPassport.expected f n).invalidUnder16 =
      FactStatus.any [f.forged, f.altered, f.obtainedByFraud, f.declaredByIssuer] := by
  simp only [reviewPassport, invalid, FactStatus.any, FactStatus.or_negated]
  cases f.forged <;> cases f.altered <;> cases f.obtainedByFraud <;>
    cases f.declaredByIssuer <;> rfl

/-- 两种犯罪认定的罚款区间一致，原来的合取与析取及单次判断等价。 -/
theorem fine_band_equivalence (n : Nat) :
    let inBand := fun crime =>
      let band := art17FraudPassportPenalty.expected crime
      decide (band.policeFineMinFen ≤ n ∧ n ≤ band.policeFineMaxFen)
    (inBand false && inBand true) = inBand false ∧
    (inBand false || inBand true) = inBand false := by
  simp [art17FraudPassportPenalty] <;> exact ⟨id, id⟩

/-- 对所有金额和骗取事实的三态，完整刻画第17条罚款范围判断。 -/
theorem fine_status (f : PassportFile) (n : Nat) :
    (reviewPassport.expected f n).fineWithinArticle17 =
      f.obtainedByFraud.and (.ofBool (decide (200000 ≤ n ∧ n ≤ 500000))) := by
  rfl

/-- 收缴与宣布分别排除尚待处置；二者均未明时不推定已经处置。 -/
theorem fraud_remedy_status (f : PassportFile) (n : Nat) :
    (reviewPassport.expected f n).fraudRemedyOutstanding =
      (f.obtainedByFraud.and f.collectedByIssuer.not).and f.declaredByIssuer.not := by
  simp only [reviewPassport]
  cases f.obtainedByFraud <;> cases f.collectedByIssuer <;>
    cases f.declaredByIssuer <;> rfl

end CnLaw.Semantics.Administrative.Passport.IssuanceEvidence
