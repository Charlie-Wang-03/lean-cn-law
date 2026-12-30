import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第9、19、20条（1990-10-30 公布施行）

https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495614.shtml
各问只判断本条依据。身份、适用期间、家属待遇、对等与条约另规另核。
-/
namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.BorderClearance
open CnLaw CnLaw.Organization

/-- 第9条两句分管的手续。 -/
@[legal_model, legal_non_action] inductive RadioRequirement where
  | governmentConsent | importFormalities
  deriving DecidableEq

@[legal_model] def radioConsent : LegalModel (List RadioRequirement) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_019", "1990-10-30"⟩ 9 "1"
    "领馆设置和使用无线电收发信机，必须经中国政府同意。").literalModel
    "核查设置和使用所需的中国政府同意。" "限领馆无线电收发信机。" [.governmentConsent]

@[legal_model] def radioImport : LegalModel (List RadioRequirement) :=
  (radioConsent.reading.source.atPosition 9 "1"
    "领馆运进上述设备，按照中国政府的有关规定办理。").literalModel
    "运进另按中国政府规定办理。" "上述设备承接第一句。" [.importFormalities]
    (supporting := [⟨radioConsent.reading.source, .relatedProvision, "限定设备种类。"⟩])

@[legal_model] def radioConsentTerms : LegalModel.EnumerationMapping radioConsent :=
  radioConsent.mapSingleExplicit "领馆设置和使用无线电收发信机，必须经中国政府同意" [.governmentConsent]

@[legal_model] def radioImportTerms : LegalModel.EnumerationMapping radioImport :=
  radioImport.mapSingleExplicit "领馆运进上述设备，按照中国政府的有关规定办理" [.importFormalities]

-- 每个引句只选中一条记录。两句的主体和关系均相同，靠原文区分。
@[norm_projection] def consentProjection : LegalModel.EnumerationProjection radioConsent :=
  radioConsentTerms.statement .procedure "领馆"
    (decode := radioConsentTerms.decodeWrapped "领馆")
    (wrongActors := ["领馆成员"])

@[norm_projection] def importProjection : LegalModel.EnumerationProjection radioImport :=
  radioImportTerms.statement .procedure "领馆"
    (decode := radioImportTerms.decodeWrapped "领馆")
    (wrongActors := ["领馆成员"])

/-- 第19条第1款按主体与用途配对，无关物品不进入任一类别。 -/
@[legal_model, legal_non_action] inductive Consignment where
  | postOfficial | officerPersonal | staffPersonal
  deriving DecidableEq

@[legal_model] def imports : LegalModel (List Consignment) :=
  (radioConsent.reading.source.atPosition 19 "1"
    "领馆运进的公务用品，领事官员运进的自用物品和领馆行政技术人员到任后半年内运进的自用物品包括安家物品，按照中国政府的有关规定免纳关税和其他捐税，但保管、运输及类似服务费用除外。").literalModel
    "三类物品按规定免税。安家物品包括在内，时间限制仅及行政技术人员。"
    "分别核对主体和用途，再核时间及费用。"
    [.postOfficial, .officerPersonal, .staffPersonal]

@[legal_model] def importTerms : LegalModel.EnumerationMapping imports :=
  { entries := [("领馆运进的公务用品", [.postOfficial]),
      ("领事官员运进的自用物品", [.officerPersonal]),
      ("领馆行政技术人员到任后半年内运进的自用物品包括安家物品", [.staffPersonal])] }

@[legal_model, legal_non_action] inductive Charge where
  | duty | otherTax | storage | transport | similarService
  deriving DecidableEq

@[legal_model] def relief : LegalModel (List Charge) :=
  imports.withExpected [.duty, .otherTax] "列明免税种类。"

@[legal_model] def reliefTerms : LegalModel.EnumerationMapping relief :=
  { entries := [("关税", [.duty]), ("其他捐税", [.otherTax])] }

@[legal_model] def excluded : LegalModel (List Charge) :=
  imports.withExpected [.storage, .transport, .similarService] "三种服务费用优先排除。"

@[legal_model] def excludedTerms : LegalModel.EnumerationMapping excluded :=
  { entries := [("保管", [.storage]), ("运输", [.transport]), ("类似服务费用", [.similarService])] }

/-- 第1款的物品范围、免税条件和费用排除在同一句，按原文顺序核对。 -/
@[legal_model, legal_non_action] inductive TaxElement where
  | officialGoods | officerGoods | settlementGoods | conditionalRelief | feeException
  deriving DecidableEq

@[legal_model] def taxElements : LegalModel (List TaxElement) :=
  imports.withExpected [.officialGoods, .officerGoods, .settlementGoods, .conditionalRelief, .feeException]
    "三个择一入口共用政府规定与服务费例外。"

@[legal_model] def taxTerms : LegalModel.EnumerationMapping taxElements :=
  { entries := [("领馆运进的公务用品", [.officialGoods]),
      ("领事官员运进的自用物品", [.officerGoods]),
      ("和领馆行政技术人员到任后半年内运进的自用物品包括安家物品", [.settlementGoods]),
      ("按照中国政府的有关规定免纳关税和其他捐税", [.conditionalRelief]),
      ("但保管、运输及类似服务费用除外", [.feeException])] }

-- 事项简写按原记录核对。改写未命中词表时解码为 none，主体错置则明确不符。
@[norm_projection] def taxProjection : LegalModel.EnumerationProjection taxElements :=
  taxTerms.statement .exemption "领馆、领事官员、领馆行政技术人员"
    (decode := fun text => do
      guard (text == "运进的公务用品、自用物品免纳关税和其他捐税")
      let terms ← ["领馆运进的公务用品", "领事官员运进的自用物品",
        "和领馆行政技术人员到任后半年内运进的自用物品包括安家物品",
        "按照中国政府的有关规定免纳关税和其他捐税", "但保管、运输及类似服务费用除外"].mapM taxTerms.decode
      return terms.flatten)
    (prerequisites := ["领馆运进的公务用品", "领事官员运进的自用物品",
      "领馆行政技术人员到任后半年内运进的自用物品包括安家物品"])
    (exceptions := ["保管、运输及类似服务费用除外"])
    (proceduralTiming := some "到任后半年内")
    (wrongActors := ["领馆"])
    (variants := [(fun _ => "运进的公务用品、自用物品免纳关税和保管费", none)])

/-- 同一时间尺度上的到任、运进、半年届满。 -/
@[legal_model] structure Window where
  arrival : Nat
  entry : Nat
  expiry : Nat

@[legal_model] def halfYear : LegalModel (Option Window → FactStatus) :=
  ⟨{ imports.reading with
     conclusion := "到任后才起算，半年内按包含届满时点检验。"
     assumptions := ["采用精确时点的左开右闭口径，同日先后未清不得输入为相等。"]
     externalFacts := ["同尺度的三个时点，半年届满须另核历法，缺失或期间倒置待核。"] },
   fun
   | none => .undetermined
   | some w =>
     if w.expiry ≤ w.arrival then .undetermined
     else if w.arrival < w.entry ∧ w.entry ≤ w.expiry then .established else .negated⟩

/-- 只判断第一款的物品范围，不把超量直接改写为全批丧失免税。 -/
@[legal_model] def coveredGoods : LegalModel (Option Consignment → Option Window → FactStatus) :=
  ⟨{ halfYear.reading with
     conclusion := "已核定领馆公务、官员自用两类不受半年限制。第三类另核期间。"
     externalFacts := ["运进人和用途的配对，未明用空值。行政技术人员另核到任、运进和半年届满。"] },
   fun kind time => match kind with
   | none => .undetermined
   | some k => if k ∈ imports.expected then
       if k = .staffPersonal then halfYear.expected time else .established
     else .negated⟩

@[legal_model] def taxBasis : LegalModel
    (Option Consignment → Option Window → Option Charge → FactStatus → FactStatus) :=
  ⟨{ coveredGoods.reading with
     conclusion := "所核税费须落入免税范围，物品与政府规定的适用要件均须满足。"
     scopeNote := "第一款的直接依据，不计算税额或认定实际放行。"
     externalFacts := ["物品、期间、单笔税费分类及中国政府有关规定的满足情况。"] },
   fun kind time fee rules =>
     let charge := match fee with
       | none => FactStatus.undetermined
       | some f => if f ∈ excluded.expected then .negated
                   else if f ∈ relief.expected then .established else .undetermined
     ((coveredGoods.expected kind time).and rules).and charge⟩

@[legal_model] def personalLimit : LegalModel (List Consignment) :=
  (imports.reading.source.atPosition 19 "2"
    "领事官员和领馆行政技术人员运进的前款所述自用物品，不得超过直接需要的数量。").literalModel
    "仅对前款两类自用物品检查直接需要量。" "不及领馆公务用品。"
    [.officerPersonal, .staffPersonal]
    (supporting := [⟨imports.reading.source, .relatedProvision, "前款所述的对象与期间。"⟩])

@[legal_model] def limitTerms : LegalModel.EnumerationMapping personalLimit :=
  personalLimit.mapSingleExplicit "领事官员和领馆行政技术人员运进的前款所述自用物品，不得超过直接需要的数量"
    [.officerPersonal, .staffPersonal]

@[norm_projection] def limitProjection : LegalModel.EnumerationProjection personalLimit :=
  limitTerms.statement .duty "领事官员和领馆行政技术人员"
    (decode := limitTerms.decodeExact "运进的自用物品不得超过直接需要的数量"
      "领事官员和领馆行政技术人员运进的前款所述自用物品，不得超过直接需要的数量")

/-- 备选读法只承接自用物品的类别。用同一个数量比较，不改变免税期间。 -/
@[legal_model] def categoryExcess : LegalModel
    (Option Consignment → Option (Nat × Nat) → FactStatus) :=
  ⟨{ personalLimit.reading with
     methods := [.literal, .systematic]
     conclusion := "若前款所述只指物品类别，期外行政技术人员的自用品仍核数量。"
     assumptions := ["只转引主体和物品，不转引免税期间。与连同期间读取的结果并列。"]
     externalFacts := ["主体用途、同单位的实际量与直接需要量。"] },
   fun kind quantities =>
     let personal := match kind with
       | none => FactStatus.undetermined
       | some k => if k ∈ personalLimit.expected then .established else .negated
     let over := match quantities with
       | none => FactStatus.undetermined
       | some (actual, need) => if need < actual then .established else .negated
     personal.and over⟩

/-- 判断第二款所指的超量是否成立，否定包括不属所指对象。 -/
@[legal_model] def excess : LegalModel
    (Option Consignment → Option Window → Option (Nat × Nat) → FactStatus) :=
  ⟨{ personalLimit.reading with
     assumptions := ["前款所述按连同期间限制读取。数量按同一最小单位计。"]
     externalFacts := ["主体用途、时间、实际量与直接需要量。"] },
   fun kind time quantities =>
     (categoryExcess.expected kind quantities).and (coveredGoods.expected kind time)⟩

theorem staff_readings_diverge_iff (w : Option Window) (n m : Nat) :
    (categoryExcess.expected (some .staffPersonal) (some (n,m)) = .established ∧
      excess.expected (some .staffPersonal) w (some (n,m)) = .negated) ↔
      m < n ∧ halfYear.expected w = .negated := by
  by_cases h : m < n <;>
    simp [categoryExcess, excess, coveredGoods, personalLimit, imports,
      LawSource.SourceText.literalModel, LegalModel.literal, h,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem staff_period_pending (n : Nat) :
    categoryExcess.expected (some .staffPersonal) (some (n+1,n)) = .established ∧
    excess.expected (some .staffPersonal) none (some (n+1,n)) = .undetermined := by
  simp [categoryExcess, excess, coveredGoods, personalLimit, imports, halfYear,
    LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and]

theorem staff_window_iff (w : Window) (r : FactStatus) :
    taxBasis.expected (some .staffPersonal) (some w) (some .duty) r = .established ↔
      w.arrival < w.entry ∧ w.entry ≤ w.expiry ∧ r = .established := by
  change ((halfYear.expected (some w)).and r).and .established = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, halfYear]
  split
  · simp; omega
  · split <;> simp_all <;> omega

theorem staff_cutoffs (start last : Nat) (h : start < last) :
    halfYear.expected (some ⟨start, start, last⟩) = .negated ∧
    halfYear.expected (some ⟨start, last, last⟩) = .established ∧
    halfYear.expected (some ⟨start, last + 1, last⟩) = .negated := by
  simp [halfYear, h, Nat.not_le.mpr h]

theorem invalid_window_pending (a t b : Nat) (h : b ≤ a) :
    taxBasis.expected (some .staffPersonal) (some ⟨a,t,b⟩) (some .otherTax) .established =
      .undetermined := by
  change ((halfYear.expected (some ⟨a,t,b⟩)).and .established).and .established = _
  simp [halfYear, h, FactStatus.and]

theorem charge_exclusion (k : Option Consignment) (w : Option Window) (r : FactStatus) :
    taxBasis.expected k w (some .storage) r = .negated ∧
    taxBasis.expected k w (some .transport) r = .negated ∧
    taxBasis.expected k w (some .similarService) r = .negated := by
  simp [taxBasis, excluded, LegalModel.withExpected, FactStatus.and_eq_negated_iff]

theorem personal_excess_iff (k : Consignment) (w : Option Window) (n m : Nat) :
    excess.expected (some k) w (some (n,m)) = .established ↔
      (k = .officerPersonal ∨ (k = .staffPersonal ∧ halfYear.expected w = .established)) ∧ m < n := by
  cases k <;> by_cases h : m < n <;>
    simp [LawSource.SourceText.literalModel, LegalModel.literal, categoryExcess, excess, coveredGoods, imports, personalLimit, h, FactStatus.and_eq_established_iff]

theorem officer_quantity_boundary (n : Nat) (w : Option Window) :
    excess.expected (some .officerPersonal) w (some (n,n)) = .negated ∧
    excess.expected (some .officerPersonal) w (some (n+1,n)) = .established ∧
    excess.expected (some .officerPersonal) w none = .undetermined := by
  simp [LawSource.SourceText.literalModel, LegalModel.literal, categoryExcess, excess, personalLimit, coveredGoods, imports, FactStatus.and]

/-- 第19条第3款第一句。每项指有关机关已有针对该类物品的重大理由。 -/
@[legal_model, legal_non_action] inductive Ground where
  | outsidePersonal | barredEntry | barredExit | controlled
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  (imports.reading.source.atPosition 19 "3"
    "领事官员的私人行李免受查验，但中国有关机关有重大理由认为其中装有不属于本条第一款规定的自用物品或者中国法律和政府规定禁止运进、运出或者管制的物品，可以查验。").literalModel
    "私人行李原则上免查，任一重大理由成立可进入例外。" "仅限领事官员私人行李。"
    [.outsidePersonal, .barredEntry, .barredExit, .controlled]
    (supporting := [⟨imports.reading.source, .relatedProvision, "自用物品的范围。"⟩])

@[legal_model] def groundsTerms : LegalModel.EnumerationMapping grounds :=
  { entries := [
      ("领事官员的私人行李免受查验，但中国有关机关有重大理由认为其中装有不属于本条第一款规定的自用物品", [.outsidePersonal]),
      ("或者中国法律和政府规定禁止运进", [.barredEntry]), ("运出", [.barredExit]),
      ("或者管制的物品，可以查验", [.controlled])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel }

@[norm_projection] def groundsProjection : LegalModel.EnumerationProjection grounds :=
  groundsTerms.statement .right "领事官员"
    (decode := fun text => do
      guard (text == "私人行李免受查验")
      let parts ← ["领事官员的私人行李免受查验，但中国有关机关有重大理由认为其中装有不属于本条第一款规定的自用物品",
        "或者中国法律和政府规定禁止运进", "运出", "或者管制的物品，可以查验"].mapM groundsTerms.decode
      return parts.flatten)
    (exceptions := ["中国有关机关有重大理由认为其中装有不属于本条第一款规定的自用物品或者中国法律和政府规定禁止运进、运出或者管制的物品，可以查验"])
    (wrongActors := ["领馆行政技术人员"])

@[legal_model, legal_non_action] inductive Attendee where
  | officer | delegate
  deriving DecidableEq

@[legal_model] def attendance : LegalModel (List Attendee) :=
  (grounds.reading.source.atPosition 19 "3"
    "查验时，须有领事官员或者其授权的人员到场。").literalModel
    "查验时任一类人员到场即可。" "授权须核实。" [.officer, .delegate]

@[legal_model] def attendanceTerms : LegalModel.EnumerationMapping attendance :=
  { entries := [("查验时，须有领事官员", [.officer]), ("或者其授权的人员到场", [.delegate])] }

@[norm_projection] def attendanceProjection : LegalModel.EnumerationProjection attendance :=
  attendanceTerms.statement .procedure "中国有关机关"
    (decode := fun t => do
      guard (t == "查验时须有领事官员或者其授权的人员到场")
      let officer ← attendanceTerms.decode "查验时，须有领事官员"
      let delegate ← attendanceTerms.decode "或者其授权的人员到场"
      return officer ++ delegate)
    (variants := [(fun _ => "查验时须有领事官员并且其授权的人员到场", none)])
    (prerequisites := ["对领事官员的私人行李进行查验"])
    (wrongActors := ["领馆行政技术人员"])

@[legal_model] structure Inspection where
  exempt : FactStatus
  mayProceed : FactStatus
  deriving DecidableEq

@[legal_model] def baggage : LegalModel
    (FactStatus → (Ground → FactStatus) → (Attendee → FactStatus) → Inspection) :=
  ⟨{ grounds.reading with
     supporting := [⟨attendance.reading.source, .relatedProvision, "实际查验另须到场。"⟩,
       ⟨imports.reading.source, .relatedProvision, "第一款的自用范围。"⟩]
     conclusion := "先判断免查，再核能否当场查验。具备条件仍由机关选择是否查验。"
     externalFacts := ["官员私人行李身份、每类重大理由、本人或获授权人员实际到场。"] },
   fun scope reason present =>
     if scope = .established then
       let cause := FactStatus.any (grounds.expected.map reason)
       ⟨cause.not, cause.and (FactStatus.any (attendance.expected.map present))⟩
     else ⟨.undetermined, .undetermined⟩⟩

theorem inspection_iff (s : FactStatus) (g : Ground → FactStatus) (p : Attendee → FactStatus) :
    (baggage.expected s g p).mayProceed = .established ↔
      s = .established ∧
      (g .outsidePersonal = .established ∨ g .barredEntry = .established ∨
        g .barredExit = .established ∨ g .controlled = .established) ∧
      (p .officer = .established ∨ p .delegate = .established) := by
  cases s <;> simp [baggage, grounds, attendance, LawSource.SourceText.literalModel,
    LegalModel.literal, FactStatus.any, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

theorem no_attendee (g : Ground → FactStatus) :
    (baggage.expected .established g (fun _ => .negated)).mayProceed = .negated := by
  change (FactStatus.any (grounds.expected.map g)).and .negated = _
  exact FactStatus.and_negated _

theorem no_grounds (p : Attendee → FactStatus) :
    baggage.expected .established (fun _ => .negated) p = ⟨.established, .negated⟩ := by
  change Inspection.mk .established (FactStatus.negated.and (FactStatus.any (attendance.expected.map p))) = _
  cases FactStatus.any (attendance.expected.map p) <;> rfl

/-- 第20条两项手续，领馆及领馆成员携带自用枪支或子弹入境、出境均查。 -/
@[legal_model, legal_non_action] inductive ArmsRequirement where
  | approval | formalities
  deriving DecidableEq

@[legal_model] def armsRequirements : LegalModel (List ArmsRequirement) :=
  (imports.reading.source.atPosition 20 "1"
    "领馆和领馆成员携带自用的枪支、子弹入出境，必须经中国政府批准，并且按照中国政府的有关规定办理。").literalModel
    "中国政府批准与按规定办理并列。" "限领馆和领馆成员携带自用枪弹入出境。"
    [.approval, .formalities]

@[legal_model] def armsTerms : LegalModel.EnumerationMapping armsRequirements :=
  { entries := [("领馆和领馆成员携带自用的枪支、子弹入出境，必须经中国政府批准", [.approval]),
      ("并且按照中国政府的有关规定办理", [.formalities])] }

@[norm_projection] def armsProjection : LegalModel.EnumerationProjection armsRequirements :=
  armsTerms.statement .duty "领馆和领馆成员"
    (decode := fun t => do
      guard (t == "携带自用的枪支、子弹入出境必须经中国政府批准并按照有关规定办理")
      let a ← armsTerms.decode "领馆和领馆成员携带自用的枪支、子弹入出境，必须经中国政府批准"
      let b ← armsTerms.decode "并且按照中国政府的有关规定办理"
      return a ++ b)
    (variants := [(fun _ => "携带自用的枪支、子弹入出境按照有关规定办理", none)])
    (wrongActors := ["领馆成员"])
    (prerequisites := ["携带自用的枪支、子弹入出境"])

@[legal_model] def armsCompliance : LegalModel
    (FactStatus → FactStatus → FactStatus → (ArmsRequirement → FactStatus) → FactStatus) :=
  ⟨{ armsRequirements.reading with
     conclusion := "适格携带者入出境时任一自用枪弹即须两项齐备，范围未核实则不评价。"
     externalFacts := ["领馆或成员携带入出境、自用枪支、自用子弹、批准和办理事实。"] },
   fun carrier firearm rounds evidence =>
     if carrier.and (firearm.or rounds) = .established then
       FactStatus.all (armsRequirements.expected.map evidence)
     else .undetermined⟩

theorem arms_compliance_iff (c f b : FactStatus) (e : ArmsRequirement → FactStatus) :
    armsCompliance.expected c f b e = .established ↔
      c = .established ∧ (f = .established ∨ b = .established) ∧
      e .approval = .established ∧ e .formalities = .established := by
  simp [armsCompliance, armsRequirements, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  split <;> simp_all [FactStatus.and_eq_established_iff, ← and_assoc]

/-- 单独查运进这一阶段，未核实设备和主体时保留待核。 -/
@[legal_model] def radioEntry : LegalModel
    (FactStatus → (RadioRequirement → FactStatus) → FactStatus) :=
  ⟨{ radioImport.reading with
     externalFacts := ["领馆运进无线电收发信机、按中国政府规定办理。"] },
   fun scope evidence => if scope = .established then
     FactStatus.all (radioImport.expected.map evidence) else .undetermined⟩

/-- 同一台领馆公务设备既运进又设置使用，逐项查两句所要求的手续。 -/
@[legal_model] def radioCompliance : LegalModel
    (FactStatus → (RadioRequirement → FactStatus) → FactStatus) :=
  ⟨{ radioConsent.reading with
     supporting := [⟨radioImport.reading.source, .relatedProvision, "另核运进手续。"⟩]
     conclusion := "运进后设置使用，两项手续均须满足。"
     scopeNote := "只评估领馆同时涉及两阶段的无线电收发信机。"
     externalFacts := ["两阶段场景、中国政府同意、按规定运进。"] },
   fun scope evidence =>
     if scope = .established then
       (radioEntry.expected scope evidence).and (FactStatus.all (radioConsent.expected.map evidence))
     else .undetermined⟩

theorem radio_both_iff (s : FactStatus) (e : RadioRequirement → FactStatus) :
    radioCompliance.expected s e = .established ↔ s = .established ∧
      e .importFormalities = .established ∧ e .governmentConsent = .established := by
  cases s <;> simp [radioCompliance, radioEntry, radioConsent, radioImport, LawSource.SourceText.literalModel,
    LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 对所有范围和手续事实，单独运进检查的完整三态结果。 -/
theorem radio_entry_complete (s : FactStatus) (e : RadioRequirement → FactStatus) :
    radioEntry.expected s e =
      if s = .established then e .importFormalities else .undetermined := by
  cases s <;> simp [radioEntry, radioImport, LawSource.SourceText.literalModel,
    LegalModel.literal, FactStatus.all, FactStatus.and_established]

theorem radio_entry_alone (e : RadioRequirement → FactStatus) :
    radioEntry.expected .established e = e .importFormalities := by
  change (e .importFormalities).and .established = _
  exact FactStatus.and_established _

theorem radio_tax_without_consent (w : Option Window) :
    taxBasis.expected (some .postOfficial) w (some .duty) .established = .established ∧
    radioCompliance.expected .established (fun
      | .importFormalities => .established
      | .governmentConsent => .negated) = .negated := ⟨rfl, rfl⟩

theorem approval_without_formalities (r : FactStatus) (p : Attendee → FactStatus) :
    (baggage.expected .established (fun _ => .negated) p).exempt = .established ∧
    armsCompliance.expected .established r .established (fun
      | .approval => .established
      | .formalities => .negated) = .negated := by
  rw [no_grounds]
  cases r <;> exact ⟨rfl, rfl⟩

-- 直接从输入核对完整三值结果，包括范围未成立时不评价手续。
example (s : FactStatus) (e : RadioRequirement → FactStatus) :
    radioCompliance.expected s e =
      if s = .established then (e .importFormalities).and (e .governmentConsent)
      else .undetermined := by
  cases s <;> simp [radioCompliance, radioEntry, radioConsent, radioImport,
    LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all, FactStatus.and_established]

example (c f b : FactStatus) (e : ArmsRequirement → FactStatus) :
    armsCompliance.expected c f b e =
      if c = .established ∧ (f = .established ∨ b = .established)
      then (e .approval).and (e .formalities) else .undetermined := by
  simp [armsCompliance, armsRequirements, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_established, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff]

example (s : FactStatus) (g : Ground → FactStatus) (p : Attendee → FactStatus) :
    baggage.expected s g p =
      if s = .established then
        let cause := (g .outsidePersonal).or ((g .barredEntry).or ((g .barredExit).or (g .controlled)))
        ⟨cause.not, cause.and ((p .officer).or (p .delegate))⟩
      else ⟨.undetermined, .undetermined⟩ := by
  simp [baggage, grounds, attendance, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.any, FactStatus.or_negated]

example : taxBasis.expected (some .staffPersonal) none (some .duty) .established =
    .undetermined := rfl
example : taxBasis.expected (some .officerPersonal) none (some .otherTax) .undetermined =
    .undetermined := rfl
example : excess.expected (some .staffPersonal) (some ⟨10,17,16⟩) (some (4,3)) = .negated := rfl
example : excess.expected (some .staffPersonal) (some ⟨10,16,16⟩) (some (4,3)) = .established := rfl

example : baggage.expected .established (fun
    | .controlled => .established
    | _ => .undetermined) (fun
    | .delegate => .established
    | _ => .negated) = ⟨.negated, .established⟩ := rfl
example : baggage.expected .established (fun
    | .barredExit => .undetermined
    | _ => .negated) (fun _ => .established) = ⟨.undetermined, .undetermined⟩ := rfl
example : baggage.expected .established (fun _ => .established) (fun _ => .negated) =
    ⟨.negated, .negated⟩ := rfl
example : armsCompliance.expected .established .negated .established (fun
    | .approval => .undetermined
    | .formalities => .established) = .undetermined := rfl
example : armsCompliance.expected .established .established .negated (fun _ => .established) =
    .established := rfl

example : radioCompliance.expected .established (fun
    | .governmentConsent => .undetermined
    | .importFormalities => .established) = .undetermined := rfl
example : radioCompliance.expected .established (fun
    | .governmentConsent => .established
    | .importFormalities => .undetermined) = .undetermined := rfl
example : categoryExcess.expected (some .staffPersonal) (some (4,3)) = .established := rfl
example : baggage.expected .undetermined (fun _ => .negated) (fun _ => .negated) =
    ⟨.undetermined, .undetermined⟩ := rfl
example : taxProjection.decode "运进的公务用品、自用物品免纳关税和保管费" = none := by decide

-- 七条事项均须精确解码，同时拒绝改变程序条件的改写。
example : consentProjection.decode "设置和使用无线电收发信机，必须经中国政府同意" =
    some radioConsent.expected := by decide
example : importProjection.decode "运进上述设备，按照中国政府的有关规定办理" =
    some radioImport.expected := by decide
example : taxProjection.decode "运进的公务用品、自用物品免纳关税和其他捐税" =
    some taxElements.expected := by decide
example : limitProjection.decode "运进的自用物品不得超过直接需要的数量" =
    some personalLimit.expected := by decide
example : groundsProjection.decode "私人行李免受查验" = some grounds.expected := by decide +kernel
example : armsProjection.decode "携带自用的枪支、子弹入出境必须经中国政府批准并按照有关规定办理" =
    some armsRequirements.expected := by decide
example : attendanceProjection.decode "查验时须有领事官员或者其授权的人员到场" =
    some attendance.expected := by decide
example : attendanceProjection.decode "查验时须有领事官员并且其授权的人员到场" = none := by decide
example : armsProjection.decode "携带自用的枪支、子弹入出境按照有关规定办理" = none := by decide

/-- 税种分类和主体期间分别决定结果；未定项仍与否定项作强 Kleene 合取。 -/
theorem tax_basis_complete (k : Option Consignment) (w : Option Window)
    (f : Option Charge) (r : FactStatus) :
    taxBasis.expected k w f r =
      ((match k with
        | none => FactStatus.undetermined
        | some .postOfficial | some .officerPersonal => .established
        | some .staffPersonal => halfYear.expected w).and r).and
      (match f with
        | none => FactStatus.undetermined
        | some .duty | some .otherTax => .established
        | some .storage | some .transport | some .similarService => .negated) := by
  cases k with
  | none => cases f with
    | none => rfl
    | some f => cases f <;> rfl
  | some k => cases k <;> cases f with
    | none => rfl
    | some f => cases f <;> rfl

/-- 两种转引口径的完整三态结果；数量相等归入不超量。 -/
theorem quantity_readings_complete (k : Option Consignment) (w : Option Window)
    (q : Option (Nat × Nat)) :
    let personal := match k with
      | none => FactStatus.undetermined
      | some .postOfficial => .negated
      | some .officerPersonal | some .staffPersonal => .established
    let over := match q with
      | none => FactStatus.undetermined
      | some (actual, need) => if need < actual then .established else .negated
    let period := match k with
      | none => FactStatus.undetermined
      | some .postOfficial | some .officerPersonal => .established
      | some .staffPersonal => halfYear.expected w
    categoryExcess.expected k q = personal.and over ∧
      excess.expected k w q = (personal.and over).and period := by
  cases k with
  | none => cases q with
    | none => constructor <;> rfl
    | some q => rcases q with ⟨a, n⟩; by_cases h : n < a <;> simp [categoryExcess, excess, coveredGoods, h, FactStatus.and]
  | some k => cases k <;> cases q with
    | none => simp [categoryExcess, excess, coveredGoods, personalLimit, imports, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and]
    | some q => rcases q with ⟨a, n⟩; by_cases h : n < a <;> simp [categoryExcess, excess, coveredGoods, personalLimit, imports, LawSource.SourceText.literalModel, LegalModel.literal, h, FactStatus.and]

end CnLaw.Semantics.Constitutional.ConsularPrivileges.BorderClearance
