import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社会救助法》基本生活救助

2026-04-30 第十四届全国人民代表大会常务委员会第二十二次会议通过，2026-07-01 施行。
覆盖第十六条（特困人员供养与未成年人延续供养）、第十八条（最低生活保障及其发放口径）、
第二十一条（最低生活保障边缘家庭与特殊困难人员纳入）、第二十二条（刚性支出困难家庭）。
第十七、十九、二十三条把供养标准、最低生活保障标准和收入财产认定办法交由省级或者设区的市级
人民政府规定，本模块只把地方标准、比例和认定结论作为参数接收，不内嵌地方数值。
-/
namespace CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceBasicSecurity
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取为否定的充要条件"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "Bool 状态判定与命题的对应"]
private theorem ofBool_decide_iff (P : Prop) [Decidable P] :
    FactStatus.ofBool (decide P) = .established ↔ P := by
  by_cases h : P
  · simp [FactStatus.ofBool, h]
  · simp [FactStatus.ofBool, h]

@[legal_auxiliary "Bool 状态判定与否定命题的对应"]
private theorem ofBool_decide_negated_iff (P : Prop) [Decidable P] :
    FactStatus.ofBool (decide P) = .negated ↔ ¬ P := by
  by_cases h : P
  · simp [FactStatus.ofBool, h]
  · simp [FactStatus.ofBool, h]

/-! ## 第十六条：特困人员供养与未成年人延续供养 -/

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 16, "1"⟩
  quotation := "对无劳动能力、无生活来源且无法定赡养、抚养、扶养义务人，或者其法定义务人无履行义务能力的老年人、未成年人、残疾人等特困人员，由社会救助管理部门给予特困人员供养，提供基本生活条件、必要的照料服务、疾病治疗，办理丧葬事宜等。"

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 16, "2"⟩
  quotation := "特困人员可以在供养服务机构集中供养，也可以在家分散供养。特困人员可以自行选择供养形式。"

@[legal_source] def art16p3 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 16, "3"⟩
  quotation := "特困人员中的未成年人年满十八周岁后，仍在义务教育或者高中阶段教育（含中等职业教育）阶段就学的，继续予以供养。"

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 17, "1"⟩
  quotation := "特困人员供养的基本生活标准和照料护理标准，由省、自治区、直辖市人民政府或者设区的市级人民政府确定并公布。"

/-- 无劳动能力、无生活来源与法定义务人状况分别记录，任一义务人缺位或无能力均可满足第三项。 -/
@[legal_model] structure DestitutionFacts where
  noLaborCapacity : FactStatus
  noLivingSource : FactStatus
  noStatutoryDependents : FactStatus
  dependentsLackCapacity : FactStatus
  listedPerson : FactStatus

@[legal_model] def destitute (f : DestitutionFacts) : FactStatus :=
  f.noLaborCapacity.and (f.noLivingSource.and
    ((f.noStatutoryDependents.or f.dependentsLackCapacity).and f.listedPerson))

@[legal_model] structure SupportDuties where
  basicLiving : FactStatus
  care : FactStatus
  medicalTreatment : FactStatus
  funeral : FactStatus

@[legal_model] def destitutionSupport : LegalModel (DestitutionFacts → SupportDuties) :=
  ⟨{ source := art16p1
     supporting := [⟨art17, .relatedProvision, "供养的基本生活标准和照料护理标准由省级或者设区的市级人民政府确定，本模型不内嵌数值。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无劳动能力、无生活来源且无法定扶养义务人或者义务人无履行义务能力的老年人、未成年人、残疾人等特困人员，由社会救助管理部门给予所列供养。"
     scopeNote := "“等”为开放列举，listedPerson 由认定输入；四项供养内容逐项判断，不排除其他法定救助。"
     assumptions := ["法定义务人无履行义务能力单独作为事实输入，与不存在义务人分别记录。"]
     externalFacts := ["劳动能力、生活来源、法定义务人及其履行能力、特困人员类别认定。"] },
   fun f => let q := destitute f; ⟨q, q, q, q⟩⟩

theorem destitute_iff (f : DestitutionFacts) :
    destitute f = .established ↔
      f.noLaborCapacity = .established ∧ f.noLivingSource = .established ∧
        (f.noStatutoryDependents = .established ∨ f.dependentsLackCapacity = .established) ∧
        f.listedPerson = .established := by
  simp [destitute, FactStatus.and_eq_established_iff, or_established_iff]

theorem support_duties_iff (f : DestitutionFacts) :
    let d := (destitutionSupport.expected f)
    (d.basicLiving = .established ∧ d.care = .established ∧
      d.medicalTreatment = .established ∧ d.funeral = .established) ↔
      destitute f = .established := by
  simp [destitutionSupport]

@[legal_model, legal_non_action] inductive CareForm where
  | centralized
  | dispersed
  deriving DecidableEq

@[legal_model] def careForms : LegalModel (List CareForm) :=
  ⟨{ source := art16p2
     methods := [.literal]
     conclusion := "特困人员可以在供养服务机构集中供养，也可以在家分散供养，两种形式列为可选范围。"
     scopeNote := "仅列第2款两种供养形式，不据此排除其他照护安排。" },
   [.centralized, .dispersed]⟩

@[legal_model] def careFormsMapping : LegalModel.EnumerationMapping careForms where
  entries := [("集中供养", [.centralized]), ("分散供养", [.dispersed])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 已具备特困人员条件的人可自行选择两种供养形式之一；选择权不因形式不同而区别。 -/
@[legal_model] def supportChoice : LegalModel (DestitutionFacts → CareForm → FactStatus) :=
  ⟨{ source := art16p2
     methods := [.literal]
     conclusion := "符合特困人员条件者可以选择集中供养或者在家分散供养，两种形式均为法定可选项。"
     scopeNote := "只判断可选择性，不决定具体供养机构或者服务安排。" },
   fun f _form => destitute f⟩

theorem support_choice_iff (f : DestitutionFacts) (form : CareForm) :
    supportChoice.expected f form = .established ↔ destitute f = .established := by
  simp [supportChoice]

/-- 年满十八周岁后仍在义务教育或者高中阶段教育（含中等职业教育）阶段就学的供养对象。 -/
@[legal_model] structure MinorContinuation where
  formerlySupported : FactStatus
  age : Nat
  inCompulsoryOrHighSchool : FactStatus

@[legal_model] def continuedSupport (m : MinorContinuation) : FactStatus :=
  m.formerlySupported.and
    ((FactStatus.ofBool (decide (18 ≤ m.age))).and m.inCompulsoryOrHighSchool)

@[legal_model] def continuation : LegalModel (MinorContinuation → FactStatus) :=
  ⟨{ source := art16p3
     supporting := [⟨art16p1, .relatedProvision, "前段确立特困人员供养资格，第3款只延续既有供养。"⟩]
     methods := [.literal, .systematic]
     conclusion := "原受供养的未成年人年满十八周岁后，仍在义务教育或者高中阶段教育（含中等职业教育）阶段就学的，继续予以供养。"
     scopeNote := "只规定续供养的年龄与在学条件，学段范围以条文所列义务教育、高中阶段教育（含中等职业教育）为限。"
     assumptions := ["formerlySupported 表示此前已依法获得特困人员供养。"]
     externalFacts := ["此前供养资格、年龄及在学状态与学段。"] },
   continuedSupport⟩

theorem continued_iff (m : MinorContinuation) :
    continuedSupport m = .established ↔
      m.formerlySupported = .established ∧ 18 ≤ m.age ∧
        m.inCompulsoryOrHighSchool = .established := by
  simp [continuedSupport, FactStatus.and_eq_established_iff, ofBool_decide_iff]

/-- 年龄阈值：十七周岁不触发，十八周岁触发；在学状态缺证则状态待定。 -/
theorem continued_boundary (s : FactStatus) :
    continuedSupport ⟨.established, 17, .established⟩ = .negated ∧
    continuedSupport ⟨.established, 18, .established⟩ = .established ∧
    continuedSupport ⟨.established, 18, s⟩ = s := by
  cases s <;> decide

/-! ## 第十八条：最低生活保障条件、差额与分档定额 -/

@[legal_source] def art18p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 18, "1"⟩
  quotation := "对家庭人均收入低于当地最低生活保障标准且财产状况符合规定的最低生活保障家庭，由社会救助管理部门给予最低生活保障，按月发放最低生活保障金。"

@[legal_source] def art18p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 18, "2"⟩
  quotation := "最低生活保障金可以按照家庭人均收入低于当地最低生活保障标准的实际差额发放，也可以分档定额发放。"

@[legal_source] def art19 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 19, "1"⟩
  quotation := "省、自治区、直辖市人民政府根据当地经济社会发展状况和人民生活水平，综合考虑居民人均消费支出或者人均可支配收入等因素，制定并适时调整本行政区域内最低生活保障标准或者最低生活保障指导标准。省、自治区、直辖市人民政府制定最低生活保障指导标准的，设区的市级人民政府可以制定本行政区域内最低生活保障标准，所制定标准不得低于本省、自治区、直辖市人民政府制定的最低生活保障指导标准。"

@[legal_source] def art23 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 23, "1"⟩
  quotation := "特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭的收入、财产等状况认定办法，由省、自治区、直辖市人民政府按照国家有关规定，根据当地经济社会发展状况和人民生活水平制定。"

/-- 当地最低生活保障标准、财产认定结果均作为参数输入，不内嵌地方数值。 -/
@[legal_model] structure BasicSecurityFacts where
  perCapitaIncome : Nat
  basicLivingStandard : Nat
  propertyCompliant : FactStatus

@[legal_model] def basicEligible (f : BasicSecurityFacts) : FactStatus :=
  (FactStatus.ofBool (decide (f.perCapitaIncome < f.basicLivingStandard))).and
    f.propertyCompliant

@[legal_model] def basicEligibility : LegalModel (BasicSecurityFacts → FactStatus) :=
  ⟨{ source := art18p1
     supporting := [
       ⟨art19, .relatedProvision, "当地最低生活保障标准由省级或者设区的市级人民政府制定；本模型只接收标准数值。"⟩,
       ⟨art23, .relatedProvision, "家庭收入、财产等状况认定办法由省级人民政府制定；本模型只接收认定结论。"⟩]
     methods := [.literal, .systematic]
     conclusion := "家庭人均收入低于当地最低生活保障标准且财产状况符合规定的，给予最低生活保障并按月发放。"
     scopeNote := "只判断第1款资格条件；标准与财产认定办法由地方规定，不内嵌数值。"
     assumptions := ["人均收入与当地标准按同一计算口径输入。"]
     externalFacts := ["家庭人均收入、当地最低生活保障标准、财产状况认定结论。"] },
   basicEligible⟩

theorem basicEligible_iff (f : BasicSecurityFacts) :
    basicEligible f = .established ↔
      f.perCapitaIncome < f.basicLivingStandard ∧ f.propertyCompliant = .established := by
  simp [basicEligible, FactStatus.and_eq_established_iff, ofBool_decide_iff]

/-- 差额与分档定额是并列可选的两条发放口径。 -/
@[legal_model, legal_non_action] inductive PaymentMethod where
  | difference
  | tiered
  deriving DecidableEq

@[legal_model] def paymentMethods : LegalModel (List PaymentMethod) :=
  ⟨{ source := art18p2
     methods := [.literal]
     conclusion := "最低生活保障金可以按实际差额发放，也可以分档定额发放，两种口径并列。"
     scopeNote := "只列两种法定口径，具体采用由有权机关依规定确定。" },
   [.difference, .tiered]⟩

@[legal_model] def paymentMethodsMapping : LegalModel.EnumerationMapping paymentMethods where
  entries := [("实际差额", [.difference]), ("分档定额", [.tiered])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_auxiliary "差额口径的纯算术：标准减人均收入后乘家庭人口"]
def differenceAmount (standard perCapitaIncome householdSize : Nat) : Nat :=
  (standard - perCapitaIncome) * householdSize

/-- 两种口径各自计算应发金额；分档定额由地方档位表确定，此处接收档位金额。 -/
@[legal_model] def benefitAmount :
    LegalModel (PaymentMethod → Nat → Nat → Nat → Nat → Nat) :=
  ⟨{ source := art18p2
     supporting := [⟨art18p1, .relatedProvision, "第2款两种口径均以第1款资格成立后按月发放为前提。"⟩]
     methods := [.literal]
     conclusion := "实际差额口径为当地标准减家庭人均收入的差额乘以家庭人口；分档定额口径按档位金额发放。"
     scopeNote := "只计算两种口径下的月发放金额，不判断档位划分是否合法。"
     assumptions := ["差额口径下标准与人均收入按同一月口径计量；家庭人口为正整数。",
       "分档定额的档位金额由外部规定提供。"]
     externalFacts := ["当地最低生活保障标准、家庭人均收入、家庭人口、档位及档位金额。"] },
   fun method standard income size tier =>
     match method with
     | .difference => differenceAmount standard income size
     | .tiered => tier⟩

theorem benefitAmount_difference (standard income size tier : Nat) :
    benefitAmount.expected .difference standard income size tier =
      (standard - income) * size := by
  rfl

theorem benefitAmount_tiered (standard income size tier : Nat) :
    benefitAmount.expected .tiered standard income size tier = tier := by
  rfl

theorem methods_exhaustive (m : PaymentMethod) :
    m = .difference ∨ m = .tiered := by
  cases m <;> simp

/-- 收入恰等于当地标准时不成立；低一元且在财产合规时成立。 -/
theorem basic_boundary (standard : Nat) (h : 0 < standard) (p : FactStatus) :
    basicEligible ⟨standard - 1, standard, p⟩ = p ∧
      basicEligible ⟨standard, standard, p⟩ = .negated := by
  have hlt : standard - 1 < standard := Nat.sub_lt h (by decide)
  cases p <;> simp [basicEligible, FactStatus.ofBool, FactStatus.and, hlt, Nat.lt_irrefl]

/-! ## 第二十一条：最低生活保障边缘家庭与特殊困难人员纳入 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 21, "1"⟩
  quotation := "对家庭人均收入低于当地最低生活保障边缘家庭标准且财产状况符合规定的最低生活保障边缘家庭，由社会救助管理部门根据实际需要给予相应的医疗、教育、住房、就业等社会救助。"

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 21, "2"⟩
  quotation := "对最低生活保障边缘家庭中的重度残疾人、重病患者以及确有特殊困难人员，可以纳入最低生活保障范围，按月发放最低生活保障金。"

@[legal_source] def art21p3 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 21, "3"⟩
  quotation := "省、自治区、直辖市人民政府根据当地经济社会发展状况和人民生活水平，在当地最低生活保障标准或者最低生活保障指导标准的基础上，上浮一定比例确定最低生活保障边缘家庭标准或者最低生活保障边缘家庭指导标准。"

@[legal_model] structure MarginalFacts where
  perCapitaIncome : Nat
  marginalStandard : Nat
  propertyCompliant : FactStatus

@[legal_model] def marginalEligible (f : MarginalFacts) : FactStatus :=
  (FactStatus.ofBool (decide (f.perCapitaIncome < f.marginalStandard))).and
    f.propertyCompliant

@[legal_model, legal_non_action] inductive MarginalAid where
  | medical
  | education
  | housing
  | employment
  deriving DecidableEq

@[legal_model] def marginalAids : LegalModel (List MarginalAid) :=
  ⟨{ source := art21p1
     methods := [.literal]
     conclusion := "最低生活保障边缘家庭可依实际需要获得医疗、教育、住房、就业等相应社会救助。"
     scopeNote := "只列条文明示的四类专项救助，“等”不另行推定。" },
   [.medical, .education, .housing, .employment]⟩

@[legal_model] def marginalAidsMapping : LegalModel.EnumerationMapping marginalAids where
  entries := [("医疗", [.medical]), ("教育", [.education]),
    ("住房", [.housing]), ("就业", [.employment])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 边缘家庭认定成立后，四类相应救助均按实际需要确定；实际需要本身由主管机关认定。 -/
@[legal_model] def marginalAidAvailable : LegalModel (MarginalFacts → MarginalAid → FactStatus) :=
  ⟨{ source := art21p1
     methods := [.literal]
     conclusion := "家庭人均收入低于当地最低生活保障边缘家庭标准且财产状况符合规定的，可根据实际需要获得相应医疗、教育、住房、就业等救助。"
     scopeNote := "只判断可以给予的救助类别，实际需要及具体措施另行认定。"
     externalFacts := ["边缘家庭人均收入与当地边缘标准、财产状况、实际需要。"] },
   fun f _aid => marginalEligible f⟩

theorem marginalEligible_iff (f : MarginalFacts) :
    marginalEligible f = .established ↔
      f.perCapitaIncome < f.marginalStandard ∧ f.propertyCompliant = .established := by
  simp [marginalEligible, FactStatus.and_eq_established_iff, ofBool_decide_iff]

theorem marginal_aid_iff (f : MarginalFacts) (aid : MarginalAid) :
    marginalAidAvailable.expected f aid = .established ↔
      f.perCapitaIncome < f.marginalStandard ∧ f.propertyCompliant = .established := by
  simp [marginalAidAvailable, marginalEligible, FactStatus.and_eq_established_iff, ofBool_decide_iff]

/-- 第2款三类人员可以纳入最低生活保障范围，与边缘家庭身份同时具备。 -/
@[legal_model] structure EdgeSpecialPerson where
  inMarginalFamily : FactStatus
  severeDisabled : FactStatus
  seriousIllness : FactStatus
  otherSpecialDifficulty : FactStatus

@[legal_model] def edgeSpecialEligible (p : EdgeSpecialPerson) : FactStatus :=
  p.inMarginalFamily.and
    (p.severeDisabled.or (p.seriousIllness.or p.otherSpecialDifficulty))

@[legal_model] def edgeToBasic : LegalModel (EdgeSpecialPerson → FactStatus) :=
  ⟨{ source := art21p2
     methods := [.literal, .systematic]
     conclusion := "最低生活保障边缘家庭中的重度残疾人、重病患者或者确有特殊困难人员，可以纳入最低生活保障并按月发放保障金。"
     scopeNote := "三类人员任一类成立即可，仍须属于最低生活保障边缘家庭。"
     assumptions := ["各类人员身份由外部有权机关认定。"]
     externalFacts := ["最低生活保障边缘家庭身份、重度残疾人、重病患者或者确有特殊困难人员身份。"] },
   edgeSpecialEligible⟩

theorem edgeToBasic_iff (p : EdgeSpecialPerson) :
    edgeToBasic.expected p = .established ↔
      p.inMarginalFamily = .established ∧
        (p.severeDisabled = .established ∨ p.seriousIllness = .established ∨
          p.otherSpecialDifficulty = .established) := by
  simp [edgeToBasic, edgeSpecialEligible, FactStatus.and_eq_established_iff, or_established_iff]

/-- 上浮标准的精确比值：边缘标准恰为 低保标准 ×（100 加上浮百分比）÷ 100。
以（分子，分母）保存，不将除法结果截断为自然数，避免丢弃余数改变法定门槛。 -/
@[legal_auxiliary "上浮标准的纯算术：保留正分母 100 的精确比值，不截断余数"]
def upliftedStandardRatio (basicStandard upliftPercent : Nat) : Nat × Nat :=
  (basicStandard * (100 + upliftPercent), 100)

/-- 收入严格低于上浮后门槛的交叉相乘比较：收入 × 100 严格小于标准分子。
分母 100 恒正，交叉相乘与精确比值的大小比较等价。 -/
@[legal_auxiliary "上浮后门槛的交叉相乘比较，正分母 100 恒正"]
def incomeBelowUplifted (income basicStandard upliftPercent : Nat) : Bool :=
  decide (income * 100 < basicStandard * (100 + upliftPercent))

/-- 交叉相乘与正分母精确比值比较等价。 -/
@[legal_auxiliary "正分母 100 下交叉相乘与有理数比值比较的一致性"]
theorem incomeBelowUplifted_iff_ratio (income basic percent : Nat) :
    incomeBelowUplifted income basic percent = true ↔
      (income : Rat) < (basic : Rat) * (100 + (percent : Rat)) / 100 := by
  unfold incomeBelowUplifted
  rw [decide_eq_true_eq]
  have hc : (0 : Rat) < 100 := by decide
  rw [Rat.lt_div_iff hc]
  push_cast
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

@[legal_model] structure UpliftFacts where
  perCapitaIncome : Nat
  basicStandard : Nat
  upliftPercent : Nat
  propertyCompliant : FactStatus

@[legal_model] def marginalUpliftEligible (f : UpliftFacts) : FactStatus :=
  (FactStatus.ofBool (incomeBelowUplifted f.perCapitaIncome f.basicStandard f.upliftPercent)).and
    f.propertyCompliant

/-- 第3款的比例与第1款资格联算：以低保标准或指导标准为基数，按省级政府确定的比例上浮
确定边缘标准；家庭人均收入严格低于该精确上浮标准且财产状况符合规定的，属于低保边缘家庭。 -/
@[legal_model] def marginalStandardUplift : LegalModel (UpliftFacts → FactStatus) :=
  ⟨{ source := art21p3
     supporting := [⟨art21p1, .relatedProvision, "第1款以家庭人均收入低于当地最低生活保障边缘家庭标准且财产状况符合规定为要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "省级政府在最低生活保障标准或者指导标准基础上，按一定比例上浮确定最低生活保障边缘家庭标准或者指导标准；家庭人均收入按正分母交叉相乘严格低于该上浮标准，且财产状况符合规定的，属于最低生活保障边缘家庭；财产状况明确不合规的，即使收入低于上浮后标准也不属于。"
     scopeNote := "低保标准或者指导标准与上浮百分比均为地方参数；标准按精确比值计算，收入与标准的比较用交叉相乘，保留余数，不作整数截断。结论以收入低于上浮后标准与财产状况符合规定为并列要件：财产明确不合规的整体为否定，财产待核的整体为待核，不单凭收入低于门槛认定成立。"
     assumptions := ["低保标准或者指导标准、上浮百分比均为地方公布的非负整数，上浮百分比按百分数计；收入与标准以同一分币口径计量。"]
     externalFacts := ["当地最低生活保障标准或者指导标准、省级人民政府确定的上浮比例、家庭人均收入、财产状况。"] },
   marginalUpliftEligible⟩

theorem marginalUpliftEligible_iff (f : UpliftFacts) :
    marginalUpliftEligible f = .established ↔
      f.perCapitaIncome * 100 < f.basicStandard * (100 + f.upliftPercent) ∧
        f.propertyCompliant = .established := by
  simp [marginalUpliftEligible, incomeBelowUplifted, FactStatus.and_eq_established_iff, ofBool_decide_iff]

/-- 比例与资格联算的全称性质覆盖三类边界：整除（10000 分上浮 50% 得 15000 分）、
余数非零且收入等于截断值（10001 分上浮 50%，精确门槛 15001.5 分，收入 15001 分成立）、
收入恰等于精确标准（20000 分上浮 50% 得 30000 分，不成立）；财产待核时整体待核。 -/
theorem marginal_uplift_joint_cases :
    marginalUpliftEligible ⟨14999, 10000, 50, .established⟩ = .established ∧
    marginalUpliftEligible ⟨15000, 10000, 50, .established⟩ = .negated ∧
    marginalUpliftEligible ⟨15001, 10001, 50, .established⟩ = .established ∧
    marginalUpliftEligible ⟨15002, 10001, 50, .established⟩ = .negated ∧
    marginalUpliftEligible ⟨30000, 20000, 50, .established⟩ = .negated ∧
    marginalUpliftEligible ⟨15001, 10001, 50, .undetermined⟩ = .undetermined := by
  decide

/-- 财产合规是上浮标准的并列要件（反控）：标准 10000、上浮 50% 得上浮后门槛 15000，
收入 14999 虽低于门槛，财产明确不合规时整体为否定；财产待核时为待核，不成立。 -/
theorem marginal_uplift_property_control :
    marginalUpliftEligible ⟨14999, 10000, 50, .negated⟩ = .negated ∧
    marginalUpliftEligible ⟨14999, 10000, 50, .undetermined⟩ = .undetermined := by
  decide

/-- 全称性质：财产状况明确不合规时，不论收入、标准与上浮百分比如何，上浮标准资格整体为否定。 -/
theorem marginal_uplift_property_negated (income basicStandard upliftPercent : Nat) :
    marginalUpliftEligible ⟨income, basicStandard, upliftPercent, .negated⟩ = .negated := by
  unfold marginalUpliftEligible
  exact FactStatus.and_negated _

/-- 全称性质：财产状况待核时，上浮标准资格不可能为成立；收入已不低于门槛时为否定，
否则为待核。 -/
theorem marginal_uplift_property_undetermined (income basicStandard upliftPercent : Nat) :
    marginalUpliftEligible ⟨income, basicStandard, upliftPercent, .undetermined⟩ =
      (FactStatus.ofBool
        (incomeBelowUplifted income basicStandard upliftPercent)).and .undetermined := by
  rfl

/-! ## 第二十二条：刚性支出困难家庭的双阈值与比例 -/

@[legal_source] def art22 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 22, "1"⟩
  quotation := "对家庭人均收入低于上年度当地居民人均可支配收入，财产状况符合当地规定，且医疗、教育等必需支出占家庭总收入比例超过所在地设区的市级以上地方人民政府规定比例的刚性支出困难家庭，由社会救助管理部门根据实际需要给予必要的医疗、教育等社会救助。"

/-- 必需支出占比以整数交叉相乘比较：必需支出乘 100 严格大于家庭总收入乘规定百分比。 -/
@[legal_model] structure RigidFacts where
  perCapitaIncome : Nat
  priorYearDisposableIncome : Nat
  propertyCompliant : FactStatus
  necessaryExpense : Nat
  totalIncome : Nat
  prescribedPercent : Nat

@[legal_model] def expenseRatioExceeds (f : RigidFacts) : FactStatus :=
  if f.totalIncome = 0 then .undetermined
  else FactStatus.ofBool (decide (f.totalIncome * f.prescribedPercent < f.necessaryExpense * 100))

@[legal_model] def rigidEligible (f : RigidFacts) : FactStatus :=
  (FactStatus.ofBool (decide (f.perCapitaIncome < f.priorYearDisposableIncome))).and
    (f.propertyCompliant.and (expenseRatioExceeds f))

@[legal_model] def rigidAssistance : LegalModel (RigidFacts → FactStatus) :=
  ⟨{ source := art22
     supporting := [⟨art23, .relatedProvision, "四类救助对象的收入、财产等状况认定办法由省级人民政府制定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "家庭人均收入低于上年度当地居民人均可支配收入、财产状况符合当地规定，且必需支出占家庭总收入比例超过设区的市级以上地方人民政府规定比例的，属于刚性支出困难家庭，依实际需要给予必要医疗、教育等救助。"
     scopeNote := "占比按严格超过判断；规定比例和上年度人均可支配收入为地方参数，不内嵌数值。家庭总收入为零时占比无定义，该情形单列为待核，由地方认定口径另行规定，不据交叉相乘推出全国性的资格判断。"
     assumptions := ["家庭总收入与必需支出按同一统计口径计量；家庭总收入为零时占比无定义，模型返回待核，不作成立或否定的推定。"]
     externalFacts := ["家庭人均收入、上年度当地居民人均可支配收入、财产状况、必需支出、家庭总收入及地方规定比例。"] },
   rigidEligible⟩

theorem expenseRatioExceeds_iff (f : RigidFacts) (h : f.totalIncome ≠ 0) :
    expenseRatioExceeds f = .established ↔
      f.totalIncome * f.prescribedPercent < f.necessaryExpense * 100 := by
  simp [expenseRatioExceeds, h, ofBool_decide_iff]

/-- 家庭总收入为零时占比无定义：单列为待核（地方口径另行认定），
不因必需支出从 0 分到 1 分就由交叉相乘推出全国性的资格成立。 -/
theorem expenseRatioExceeds_zero_denominator (expense percent : Nat) :
    expenseRatioExceeds ⟨0, 0, .established, expense, 0, percent⟩ = .undetermined := by
  simp [expenseRatioExceeds]

theorem rigidEligible_iff (f : RigidFacts) :
    rigidEligible f = .established ↔
      f.perCapitaIncome < f.priorYearDisposableIncome ∧
        f.propertyCompliant = .established ∧
        f.totalIncome ≠ 0 ∧
        f.totalIncome * f.prescribedPercent < f.necessaryExpense * 100 := by
  by_cases h : f.totalIncome = 0
  · simp [rigidEligible, expenseRatioExceeds, h, FactStatus.and_eq_established_iff]
  · simp [rigidEligible, expenseRatioExceeds, h, FactStatus.and_eq_established_iff, ofBool_decide_iff]

/-- 收入恰好等于上年度人均可支配收入时不成立；刚好等于规定比例亦不成立（须“超过”）。 -/
theorem rigid_boundaries (d : Nat) (h : 0 < d) :
    rigidEligible ⟨d - 1, d, .established, 100000, 10000, 50⟩ = .established ∧
    rigidEligible ⟨d, d, .established, 100000, 10000, 50⟩ = .negated ∧
    rigidEligible ⟨d - 1, d, .established, 5000, 10000, 50⟩ = .negated ∧
    rigidEligible ⟨d - 1, d, .established, 5001, 10000, 50⟩ = .established := by
  have hlt : d - 1 < d := Nat.sub_lt h (by decide)
  have hnot : ¬ d < d := Nat.lt_irrefl d
  have h1 : ¬ (10000 * 50 < 5000 * 100) := by decide
  have h2 : 10000 * 50 < 5001 * 100 := by decide
  have hLt : FactStatus.ofBool (decide (d - 1 < d)) = .established :=
    (ofBool_decide_iff _).2 hlt
  have hNot : FactStatus.ofBool (decide (d < d)) = .negated :=
    (ofBool_decide_negated_iff _).2 hnot
  have hC1 : FactStatus.ofBool (decide (10000 * 50 < 5000 * 100)) = .negated :=
    (ofBool_decide_negated_iff _).2 h1
  have hC2 : FactStatus.ofBool (decide (10000 * 50 < 5001 * 100)) = .established :=
    (ofBool_decide_iff _).2 h2
  have hC0 : FactStatus.ofBool (decide (10000 * 50 < 100000 * 100)) = .established :=
    (ofBool_decide_iff _).2 (by decide)
  have h0 : (10000 : Nat) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rigidEligible expenseRatioExceeds
    rw [ite_eq_right h0, hLt, hC0]; rfl
  · unfold rigidEligible expenseRatioExceeds
    rw [ite_eq_right h0, hNot]; rfl
  · unfold rigidEligible expenseRatioExceeds
    rw [ite_eq_right h0, hLt, hC1]; rfl
  · unfold rigidEligible expenseRatioExceeds
    rw [ite_eq_right h0, hLt, hC2]; rfl

/-- 家庭总收入为零时，即使人均收入低于上年度标准和财产合规，整体仍待核：
不会因必需支出从 0 分变为 1 分而转为成立。 -/
theorem rigid_zero_income_pending (d : Nat) (h : 0 < d) :
    rigidEligible ⟨d - 1, d, .established, 0, 0, 50⟩ = .undetermined ∧
    rigidEligible ⟨d - 1, d, .established, 1, 0, 50⟩ = .undetermined := by
  have hlt : d - 1 < d := Nat.sub_lt h (by decide)
  have hLt : FactStatus.ofBool (decide (d - 1 < d)) = .established :=
    (ofBool_decide_iff _).2 hlt
  refine ⟨?_, ?_⟩
  · unfold rigidEligible expenseRatioExceeds
    rw [hLt]; rfl
  · unfold rigidEligible expenseRatioExceeds
    rw [hLt]; rfl

end CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceBasicSecurity
