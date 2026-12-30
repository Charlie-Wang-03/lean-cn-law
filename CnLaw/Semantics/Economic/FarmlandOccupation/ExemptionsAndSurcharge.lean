import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国耕地占用税法》第2、6、7、11条 · 纳税人、耕地定义、基本农田加征、免减征与临时占用退税

2018-12-29 通过（权威版本日 `2018-12-29`），2019-09-01 施行（第16条）。全国库经济法
`cn_05_053`。原文逐字核对 `corpus/national/cn_05_053/articles/` 与仓库固定镜像逐条规范层
（`CnLawNational.N.Economic.S053`）。

本模块覆盖第2条第1至3款（纳税人、农田水利设施不缴纳与耕地法定定义）、第6条占用基本农田加按
百分之一百五十征收、第7条第1款五类免征、第2款七类基础设施减按每平方米二元、第4款特定农村
居民免征、第5款国务院其他免减情形授权与备案，以及第11条临时占用期满一年内复垦恢复种植条件
的全额退税，并提供逐条类型化 `@[norm_projection]` 原文对照。第3至5条、第7条第3款、第8条与
第12条在 `FarmlandOccupation.LocalRates`，其余条款（第1、9、10、13至16条）在
`FarmlandOccupation.Administration`。当地适用税额（分/平方米）与占用面积（平方米，有理数）
作为外部核定事实输入；税额以分计、保留精确有理数，不作舍入。
-/

namespace CnLaw.Semantics.Economic.FarmlandOccupation.ExemptionsAndSurcharge
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-- 纳税与不缴纳门控（第2条第1、2款）：境内占用耕地建设建筑物、构筑物或者
从事非农业建设者为纳税人；占用耕地建设农田水利设施的不缴纳。
三要件以强克莱尼逻辑组合：农田水利设施成立时不缴纳恒定覆盖，
任一纳税要件被否定即不成立，无被否定而有未定则未定。 -/
@[legal_model] def payableStatus :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 2, "1"⟩,
        "在中华人民共和国境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人，为耕地占用税的纳税人，应当依照本法规定缴纳耕地占用税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 2, "2"⟩,
          "占用耕地建设农田水利设施的，不缴纳耕地占用税。"⟩,
         .relatedProvision, "建设农田水利设施占用耕地不缴纳耕地占用税。"⟩]
     methods := [.literal]
     conclusion := "纳税须同时满足境内、占用耕地建设建筑物构筑物或者从事非农业建设，且不属于建设农田水利设施的情形。"
     scopeNote := "占用耕地与建设用途的事实认定由外部核定；未定不推定为应缴或不缴。免减征情形另按第7条核定。"
     externalFacts := ["占用行为是否在境内", "是否占用耕地建设建筑物、构筑物或者从事非农业建设",
       "是否占用耕地建设农田水利设施"] },
   fun inChina occupation farmlandWaterFacility =>
     (inChina.and occupation).and farmlandWaterFacility.not⟩

theorem payable_iff (a b c : FactStatus) :
    payableStatus.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem farmland_water_facility_not_payable (a b : FactStatus) :
    payableStatus.expected a b .established = .negated := by
  cases a <;> cases b <;> rfl

theorem payable_undetermined_propagates :
    payableStatus.expected .established .established .undetermined =
        .undetermined ∧
      payableStatus.expected .undetermined .established .negated =
        .undetermined ∧
      payableStatus.expected .established .undetermined .negated =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem payable_negated_of_occupation_negated (a c : FactStatus) :
    payableStatus.expected a .negated c = .negated := by
  cases a <;> cases c <;> rfl

/-- 第2条第3款：本法所称耕地的法定界定（用于种植农作物的土地）。 -/
@[legal_model] structure FarmlandDefinitionOutcome where
  /-- 是否属于本法所称耕地 -/
  qualifiesAsFarmland : FactStatus

@[legal_model] def farmlandDefinition :
    LegalModel (FactStatus → FactStatus → FarmlandDefinitionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 2, "3"⟩,
        "本法所称耕地，是指用于种植农作物的土地。"⟩
     methods := [.literal]
     conclusion := "同时满足属于土地且用于种植农作物时，构成耕地占用税法所称耕地；任一要件否定即不构成，无否定而有未定则未定。"
     scopeNote := "仅界定本法范围内的耕地概念；园地、林地等其他农用地是否比照征税另按第12条核定。"
     externalFacts := ["对象是否属于土地", "该土地是否用于种植农作物"] },
   fun isLand usedForCrops =>
     { qualifiesAsFarmland := isLand.and usedForCrops }⟩

theorem farmlandDefinition_established_iff (a b : FactStatus) :
    (farmlandDefinition.expected a b).qualifiesAsFarmland = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem farmlandDefinition_negated_iff (a b : FactStatus) :
    (farmlandDefinition.expected a b).qualifiesAsFarmland = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem farmlandDefinition_undetermined_iff (a b : FactStatus) :
    (farmlandDefinition.expected a b).qualifiesAsFarmland = .undetermined ↔
      ¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

/-- 占用基本农田的应纳税额（第6条）：按当地适用税额加按百分之一百
五十征收，即应纳税额为面积乘以当地适用税额再乘以百分之一百五十，
合计为普通税额的一点五倍（国家税务总局公告2019年第30号第二项征管
公式：实际占用面积×适用税额×150%）。
面积以平方米计为有理数、当地适用税额以分/平方米计，税额以分计保留
精确有理数。面积为负或税额为零属非法输入，返回 `none`。 -/
@[legal_model] def basicFarmlandCharge :
    LegalModel (Rat → Nat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 6, "1"⟩,
        "占用基本农田的，应当按照本法第四条第二款或者第五条确定的当地适用税额，加按百分之一百五十征收。"⟩
     methods := [.literal]
     conclusion := "占用基本农田的应纳税额为面积乘以当地适用税额再乘以百分之一百五十，合计为普通税额的一点五倍。"
     scopeNote := "当地适用税额按第4条第2款或者第5条确定，作为外部输入；本模型不确定具体税额档次，也不作征收舍入。是否占用基本农田由外部核定。"
     externalFacts := ["实际占用基本农田面积（平方米）", "当地适用税额（分/平方米）"] },
   fun area rate =>
     if area < 0 ∨ rate = 0 then none
     else some (area * rate * 3 / 2)⟩

theorem basicFarmlandCharge_unavailable (area : Rat) (rate : Nat) :
    basicFarmlandCharge.expected area rate = none ↔
      area < 0 ∨ rate = 0 := by
  by_cases h : area < 0 ∨ rate = 0 <;>
    simp only [basicFarmlandCharge, h, ite_true, ite_false] <;> simp

theorem basicFarmlandCharge_exact (area : Rat) (rate : Nat)
    (ha : 0 ≤ area) (hr : 0 < rate) :
    basicFarmlandCharge.expected area rate =
      some (area * rate * 3 / 2) := by
  have h : ¬ (area < 0 ∨ rate = 0) := by
    simp [Rat.not_lt.mpr ha, Nat.ne_of_gt hr]
  simp [basicFarmlandCharge, h]

theorem basicFarmlandCharge_three_halves (area : Rat) (rate : Nat)
    (ha : 0 ≤ area) (hr : 0 < rate) :
    basicFarmlandCharge.expected area rate =
      some (area * rate * 3 / 2) :=
  basicFarmlandCharge_exact area rate ha hr

theorem basicFarmlandCharge_zero_area (rate : Nat) (hr : 0 < rate) :
    basicFarmlandCharge.expected 0 rate = some 0 := by
  rw [basicFarmlandCharge_exact 0 rate (by decide) hr]
  congr 1
  grind

theorem basicFarmlandCharge_doubling (area : Rat) (rate : Nat)
    (ha : 0 ≤ area) (hr : 0 < rate) :
    basicFarmlandCharge.expected (2 * area) rate =
      (basicFarmlandCharge.expected area rate).map (2 * ·) := by
  rw [basicFarmlandCharge_exact (2 * area) rate (by grind) hr,
    basicFarmlandCharge_exact area rate ha hr]
  simp only [Option.map_some]
  congr 1
  grind

/-- 第7条第1款免征的五类占用主体/设施。 -/
@[legal_model, legal_non_action] inductive ExemptCategory where
  | militaryFacility
  | school
  | kindergarten
  | socialWelfareInstitution
  | medicalInstitution
  deriving DecidableEq

@[legal_model] def exemptCategories : LegalModel (List ExemptCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "1"⟩,
        "军事设施、学校、幼儿园、社会福利机构、医疗机构占用耕地，免征耕地占用税。"⟩
     methods := [.literal]
     conclusion := "第7条第1款免征限于军事设施、学校、幼儿园、社会福利机构、医疗机构五类占用耕地。"
     scopeNote := "占用主体或设施是否属于该五类的认定由外部事实核定。" },
   [.militaryFacility, .school, .kindergarten, .socialWelfareInstitution,
    .medicalInstitution]⟩

@[legal_model] def exemptCategoriesMapping :
    LegalModel.EnumerationMapping exemptCategories where
  entries := [("军事设施", [.militaryFacility]), ("学校", [.school]),
    ("幼儿园", [.kindergarten]), ("社会福利机构", [.socialWelfareInstitution]),
    ("医疗机构", [.medicalInstitution])]

theorem exemptCategories_count : exemptCategories.expected.length = 5 := rfl

/-- 免征资格三态（第7条第1、4款）：第1款五类占用免征，或者第4款
农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障
条件的农村居民在规定用地标准以内新建自用住宅免征；任一成立即免征，
两者均被否定才不免征，有未定而无成立则未定。 -/
@[legal_model] def exemptionStatus :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "1"⟩,
        "军事设施、学校、幼儿园、社会福利机构、医疗机构占用耕地，免征耕地占用税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "4"⟩,
          "农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障条件的农村居民，在规定用地标准以内新建自用住宅，免征耕地占用税。"⟩,
         .relatedProvision, "特定农村居民在规定用地标准以内新建自用住宅免征。"⟩]
     methods := [.literal]
     conclusion := "第7条第1款或者第4款任一免征情形成立即免征；两者均不成立才不按本两款免征。"
     scopeNote := "第4款的身份、用地标准与自用住宅条件作为一个整体由外部核定；第3款减半与搬迁免征已有既有专题登记，不在本模型内。"
     externalFacts := ["是否属于第7条第1款五类占用", "是否符合第7条第4款全部条件"] },
   fun category ruralHousehold => category.or ruralHousehold⟩

theorem exemption_iff (a b : FactStatus) :
    exemptionStatus.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem exemption_negated_iff (a b : FactStatus) :
    exemptionStatus.expected a b = .negated ↔
      a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem exemption_undetermined_propagates :
    exemptionStatus.expected .negated .undetermined = .undetermined ∧
      exemptionStatus.expected .undetermined .negated = .undetermined ∧
      exemptionStatus.expected .undetermined .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第7条第2款减按每平方米二元征收的七类基础设施。 -/
@[legal_model, legal_non_action] inductive ReducedRateFacility where
  | railwayLine
  | highwayLine
  | airportRunway
  | apron
  | port
  | navigationChannel
  | waterConservancyProject
  deriving DecidableEq

@[legal_model] def reducedRateFacilities : LegalModel (List ReducedRateFacility) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "2"⟩,
        "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元的税额征收耕地占用税。"⟩
     methods := [.literal]
     conclusion := "第7条第2款减按每平方米二元征收限于铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程七类设施占用耕地。"
     scopeNote := "占用工程是否属于上述七类设施由外部事实核定。" },
   [.railwayLine, .highwayLine, .airportRunway, .apron, .port,
    .navigationChannel, .waterConservancyProject]⟩

@[legal_model] def reducedRateFacilitiesMapping :
    LegalModel.EnumerationMapping reducedRateFacilities :=
  reducedRateFacilities.mapAtoms [
    ("铁路线路", .railwayLine),
    ("公路线路", .highwayLine),
    ("飞机场跑道", .airportRunway),
    ("停机坪", .apron),
    ("港口", .port),
    ("航道", .navigationChannel),
    ("水利工程", .waterConservancyProject)]

theorem reducedRateFacilities_count :
    reducedRateFacilities.expected.length = 7 := rfl

/-- 减按每平方米二元征收（第7条第2款）：铁路线路、公路线路、飞机场
跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元征收，
不随当地适用税额变化。资格三态与税额分开返回：资格成立且面积合法
（非负有理数）时税额为面积乘以二百（分）；资格被否定或未定时不给出
本款税额，资格状态原样保留，不把未定当作不成立。 -/
@[legal_model] def reducedCharge :
    LegalModel (FactStatus → Rat → FactStatus × Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "2"⟩,
        "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元的税额征收耕地占用税。"⟩
     methods := [.literal]
     conclusion := "第7条第2款列举设施占用耕地减按每平方米二元征收，税额为面积（平方米）乘以二百（分）。"
     scopeNote := "是否属于列举设施由外部核定；面积为负属非法输入，不给出税额。改变用途补缴按第8条另核。"
     externalFacts := ["是否属于第7条第2款列举设施", "实际占用耕地面积（平方米）"] },
   fun eligible area =>
     (eligible,
      if eligible = .established ∧ 0 ≤ area then some (area * 200)
      else none)⟩

theorem reducedCharge_established (area : Rat) (ha : 0 ≤ area) :
    reducedCharge.expected .established area =
      (.established, some (area * 200)) := by
  simp [reducedCharge, ha]

theorem reducedCharge_not_established (s : FactStatus) (area : Rat)
    (h : s ≠ .established) :
    reducedCharge.expected s area = (s, none) := by
  simp [reducedCharge, h]

theorem reducedCharge_negative_area (area : Rat) (ha : area < 0) :
    reducedCharge.expected .established area = (.established, none) := by
  have h : ¬ (0 ≤ area) := Rat.not_le.mpr ha
  simp [reducedCharge, h]

theorem reducedCharge_doubling (area : Rat) (ha : 0 ≤ area) :
    (reducedCharge.expected .established (2 * area)).2 =
      (reducedCharge.expected .established area).2.map (2 * ·) := by
  rw [reducedCharge_established (2 * area) (by grind),
    reducedCharge_established area ha]
  simp only [Option.map_some]
  congr 1
  grind

/-- 国务院其他免减情形的授权与备案（第7条第5款）。 -/
@[legal_model] structure ReliefResult where
  mayPrescribe : FactStatus
  reportingGap : FactStatus

@[legal_model] def councilRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → ReliefResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 7, "5"⟩,
        "根据国民经济和社会发展的需要，国务院可以规定免征或者减征耕地占用税的其他情形，报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "国务院根据国民经济和社会发展的需要可以规定其他免征或者减征情形；已作出的此类规定须报全国人民代表大会常务委员会备案。"
     scopeNote := "授权与报备分别核对，不推定已有优惠、个案可享受优惠或欠缺报备的效力后果。"
     externalFacts := ["国民经济和社会发展的需要",
       "国务院实际上是否已依本款作出免减规定，是否已报全国人民代表大会常务委员会备案"] },
   fun need issued reported =>
     ⟨need, issued.and reported.not⟩⟩

theorem councilRelief_mayPrescribe_iff (n i r : FactStatus) :
    (councilRelief.expected n i r).mayPrescribe = .established ↔
      n = .established := by
  cases n <;> rfl

theorem councilRelief_reportingGap_iff (n i r : FactStatus) :
    (councilRelief.expected n i r).reportingGap = .established ↔
      i = .established ∧ r = .negated := by
  simp only [councilRelief]
  cases i <;> cases r <;> decide

theorem councilRelief_uncertain_report :
    (councilRelief.expected .established .established
      .undetermined).reportingGap = .undetermined := rfl

/-- 临时占用复垦退税（第11条）：因建设项目施工或者地质勘查临时占用
耕地已缴纳税款，在批准临时占用期满之日起一年内依法复垦、恢复种植
条件的，全额退还已经缴纳的耕地占用税。一年按公历周年计算（期满日
加一年，月末钳制），复垦恢复日在期满日与该周年日之间（含两端）才
满足期限；日期缺失或非法时期限未定。退税资格三态与退还金额分开
返回：资格成立时退还金额恒等于已缴金额（分），否则不给出退还金额。 -/
@[legal_model] def temporaryRefund :
    LegalModel (FactStatus → FactStatus → Option Ymd → Option Ymd →
      Nat → FactStatus × Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_053", "2018-12-29", .ordinary 11, "1"⟩,
        "纳税人因建设项目施工或者地质勘查临时占用耕地，应当依照本法的规定缴纳耕地占用税。纳税人在批准临时占用耕地期满之日起一年内依法复垦，恢复种植条件的，全额退还已经缴纳的耕地占用税。"⟩
     methods := [.literal]
     conclusion := "临时占用耕地在批准期满之日起一年内依法复垦并恢复种植条件的，全额退还已经缴纳的耕地占用税。"
     scopeNote := "临时占用事由、依法复垦与恢复种植条件由外部核定；一年内含周年日当日的口径待法学复核，日期非法或缺失时不作期限结论。"
     externalFacts := ["是否因建设项目施工或者地质勘查临时占用耕地",
       "是否依法复垦并恢复种植条件", "批准临时占用期满日", "复垦恢复种植条件日",
       "已经缴纳的耕地占用税（分）"] },
   fun temporary restored expiry reclaim paid =>
     let within : FactStatus :=
       match expiry, reclaim with
       | some e, some r =>
         if e.valid && r.valid then
           match e.addYearsClamped? 1 with
           | some deadline =>
             if e.le r && r.le deadline then .established else .negated
           | none => .undetermined
         else .undetermined
       | _, _ => .undetermined
     let status := (temporary.and restored).and within
     (status, if status = .established then some paid else none)⟩

theorem temporaryRefund_established_iff
    (t s : FactStatus) (e r deadline : Ymd) (paid : Nat)
    (hdeadline : e.addYearsClamped? 1 = some deadline) :
    (temporaryRefund.expected t s (some e) (some r) paid).1 =
        .established ↔
      t = .established ∧ s = .established ∧
        e.valid = true ∧ r.valid = true ∧
        e.le r = true ∧ r.le deadline = true := by
  by_cases hv : e.valid && r.valid
  · have hv' : e.valid = true ∧ r.valid = true := by
      simpa only [Bool.and_eq_true] using hv
    simp only [temporaryRefund, hv, hdeadline]
    by_cases h : e.le r && r.le deadline
    · simp only [h, ite_true]
      have h' : e.le r = true ∧ r.le deadline = true := by
        simpa only [Bool.and_eq_true] using h
      cases t <;> cases s <;> simp [FactStatus.and, hv', h']
    · simp only [h]
      have h' : ¬ (e.le r = true ∧ r.le deadline = true) := by
        intro hh
        apply h
        simp [hh.1, hh.2]
      cases t <;> cases s <;> simp [FactStatus.and, hv', h']
  · have hv' : ¬ (e.valid = true ∧ r.valid = true) := by
      intro hh
      apply hv
      simp [hh.1, hh.2]
    have hne : (temporaryRefund.expected t s (some e) (some r) paid).1 ≠
        .established := by
      cases t <;> cases s <;> simp [temporaryRefund, hv', FactStatus.and]
    exact ⟨fun h => absurd h hne,
      fun h => absurd ⟨h.2.2.1, h.2.2.2.1⟩ hv'⟩

theorem temporaryRefund_full_amount
    (e r deadline : Ymd) (paid : Nat)
    (hdeadline : e.addYearsClamped? 1 = some deadline)
    (he : e.valid = true) (hr : r.valid = true)
    (h1 : e.le r = true) (h2 : r.le deadline = true) :
    temporaryRefund.expected .established .established
        (some e) (some r) paid = (.established, some paid) := by
  simp [temporaryRefund, hdeadline, he, hr, h1, h2, FactStatus.and]

theorem temporaryRefund_late_negated
    (e r deadline : Ymd) (paid : Nat)
    (hdeadline : e.addYearsClamped? 1 = some deadline)
    (he : e.valid = true) (hr : r.valid = true)
    (h1 : e.le r = true) (h2 : r.le deadline = false) :
    temporaryRefund.expected .established .established
        (some e) (some r) paid = (.negated, none) := by
  simp [temporaryRefund, hdeadline, he, hr, h1, h2, FactStatus.and]

theorem temporaryRefund_missing_date_undetermined (paid : Nat) :
    temporaryRefund.expected .established .established none none paid =
        (.undetermined, none) ∧
      temporaryRefund.expected .established .established
          (some ⟨2025, 1, 1⟩) none paid = (.undetermined, none) := by
  exact ⟨rfl, rfl⟩

theorem temporaryRefund_invalid_date_undetermined
    (e r : Ymd) (paid : Nat)
    (hinvalid : e.valid = false ∨ r.valid = false) :
    temporaryRefund.expected .established .established
        (some e) (some r) paid = (.undetermined, none) := by
  have hv' : ¬ (e.valid = true ∧ r.valid = true) := by
    cases hinvalid with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [temporaryRefund, hv', FactStatus.and]

theorem temporaryRefund_not_temporary_negated
    (e r : Ymd) (paid : Nat) :
    (temporaryRefund.expected .negated .established
      (some e) (some r) paid).1 = .negated := by
  simp only [temporaryRefund]
  cases hv : e.valid && r.valid <;>
    cases h : e.addYearsClamped? 1 <;> simp [FactStatus.and]

theorem temporaryRefund_amount_none_of_not_established
    (t s : FactStatus) (e r : Option Ymd) (paid : Nat)
    (h : (temporaryRefund.expected t s e r paid).1 ≠ .established) :
    (temporaryRefund.expected t s e r paid).2 = none := by
  have h2 : (temporaryRefund.expected t s e r paid).2 =
      if (temporaryRefund.expected t s e r paid).1 = .established
      then some paid else none := rfl
  rw [h2]
  simp [h]

theorem temporaryRefund_missing_one_date_undetermined
    (e r : Ymd) (paid : Nat) :
    temporaryRefund.expected .established .established none (some r) paid =
        (.undetermined, none) ∧
      temporaryRefund.expected .established .established (some e) none paid =
        (.undetermined, none) := by
  exact ⟨rfl, rfl⟩

/-! ## 逐条机器核验投影（第2、6、7第1/2/4/5款、11条） -/

/-- 本模块逐条 NormVerify 规范条款标识。 -/
@[legal_model, legal_non_action] inductive ExemptionsNormClause where
  | art2p1TaxpayerDuty
  | art2p2WaterFacilityExemption
  | art2p3FarmlandDefinition
  | art6p1BasicFarmlandCond
  | art6p1BasicFarmlandSurcharge
  | art6p1RateBasisCrossRef
  | art7p1PublicFacilityExemption
  | art7p2TransportWaterReducedRate
  | art7p4SpecialRuralExemption
  | art7p5StateCouncilRelief
  | art11p1TemporaryOccupationRefund
  deriving DecidableEq, Repr

@[legal_model] def art2p1Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 2) "1"
    "在中华人民共和国境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人，为耕地占用税的纳税人，应当依照本法规定缴纳耕地占用税。").literalModel
    "境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人为耕地占用税纳税人，应当依法缴纳耕地占用税。"
    "仅核对第2条第1款。"
    [.art2p1TaxpayerDuty]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit
    "在中华人民共和国境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人，为耕地占用税的纳税人，应当依照本法规定缴纳耕地占用税。"
    [.art2p1TaxpayerDuty]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .duty
    "在中华人民共和国境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人"
    (decode := art2p1Mapping.decodeExact
      "缴纳耕地占用税"
      "在中华人民共和国境内占用耕地建设建筑物、构筑物或者从事非农业建设的单位和个人，为耕地占用税的纳税人，应当依照本法规定缴纳耕地占用税。")
    (prerequisites := ["占用耕地建设建筑物、构筑物或者从事非农业建设"])
    (territorialScope := some "中华人民共和国境内")

@[legal_model] def art2p2Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 2) "2"
    "占用耕地建设农田水利设施的，不缴纳耕地占用税。").literalModel
    "占用耕地建设农田水利设施的，不缴纳耕地占用税。"
    "仅核对第2条第2款。"
    [.art2p2WaterFacilityExemption]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit
    "占用耕地建设农田水利设施的，不缴纳耕地占用税。"
    [.art2p2WaterFacilityExemption]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Model :=
  art2p2Mapping.statement .exemption
    "占用耕地建设农田水利设施的单位和个人"
    (decode := art2p2Mapping.decodeExact
      "不缴纳耕地占用税"
      "占用耕地建设农田水利设施的，不缴纳耕地占用税。")
    (prerequisites := ["占用耕地建设农田水利设施"])

@[legal_model] def art2p3Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 2) "3"
    "本法所称耕地，是指用于种植农作物的土地。").literalModel
    "本法所称耕地，是指用于种植农作物的土地。"
    "仅核对第2条第3款。"
    [.art2p3FarmlandDefinition]

@[legal_model] def art2p3Mapping : LegalModel.EnumerationMapping art2p3Model :=
  art2p3Model.mapSingleExplicit
    "本法所称耕地，是指用于种植农作物的土地。"
    [.art2p3FarmlandDefinition]

@[norm_projection] def art2p3Projection : LegalModel.EnumerationProjection art2p3Model :=
  art2p3Mapping.statement .composition "本法"
    (decode := art2p3Mapping.decodeExact
      "界定耕地的法定概念为用于种植农作物的土地"
      "本法所称耕地，是指用于种植农作物的土地。")
    (territorialScope := some "耕地占用税征收范围")

@[legal_model] def art6p1Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 6) "1"
    "占用基本农田的，应当按照本法第四条第二款或者第五条确定的当地适用税额，加按百分之一百五十征收。").literalModel
    "占用基本农田的，按当地适用税额加按百分之一百五十征收（上游 N 抽取未收载“本法第四条第二款或者第五条确定的”税额基准转致，该短语另作无投影字符映射）。"
    "仅核对第6条第1款已被上游 N 抽取的条件与加征比率。"
    [.art6p1BasicFarmlandCond, .art6p1BasicFarmlandSurcharge]

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Model :=
  art6p1Model.mapAtoms [
    ("占用基本农田的", .art6p1BasicFarmlandCond),
    ("当地适用税额，加按百分之一百五十征收", .art6p1BasicFarmlandSurcharge)]

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .duty "占用基本农田的单位和个人"
    (decode := fun text => do
      guard (text == "按照当地适用税额加按百分之一百五十征收耕地占用税")
      let a ← art6p1Mapping.decode "占用基本农田的"
      let b ← art6p1Mapping.decode "当地适用税额，加按百分之一百五十征收"
      return a ++ b)
    (prerequisites := ["占用基本农田"])
    (quantityConstraint := some "加按百分之一百五十征收")

@[legal_model] def art6p1RateBasisRefModel : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 6) "1"
    "应当按照本法第四条第二款或者第五条确定的").literalModel
    "第6条第1款明示当地适用税额包含第4条第2款及第5条上调后的税额基准。"
    "上游 N 结构化字段遗漏该跨条税额基准转致，仅保留原文逐字映射而不伪造投影。"
    [.art6p1RateBasisCrossRef]

@[legal_model] def art6p1RateBasisRefMapping :
    LegalModel.EnumerationMapping art6p1RateBasisRefModel :=
  art6p1RateBasisRefModel.mapSingleExplicit
    "应当按照本法第四条第二款或者第五条确定的"
    [.art6p1RateBasisCrossRef]

@[norm_projection] def exemptCategoriesProjection :
    LegalModel.EnumerationProjection exemptCategories :=
  exemptCategoriesMapping.subject .exemption "免征耕地占用税"
    (decode := exemptCategoriesMapping.decodeSplit "、")
    (prerequisites := ["占用耕地"])

@[legal_model] def art7p1Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 7) "1"
    "军事设施、学校、幼儿园、社会福利机构、医疗机构占用耕地，免征耕地占用税。").literalModel
    "五类公共及国防设施占用耕地免征耕地占用税。"
    "仅核对第7条第1款。"
    [.art7p1PublicFacilityExemption]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit
    "军事设施、学校、幼儿园、社会福利机构、医疗机构占用耕地，免征耕地占用税。"
    [.art7p1PublicFacilityExemption]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .exemption
    "军事设施、学校、幼儿园、社会福利机构、医疗机构"
    (decode := art7p1Mapping.decodeExact
      "免征耕地占用税"
      "军事设施、学校、幼儿园、社会福利机构、医疗机构占用耕地，免征耕地占用税。")
    (prerequisites := ["占用耕地"])

@[norm_projection] def reducedRateFacilitiesProjection :
    LegalModel.EnumerationProjection reducedRateFacilities :=
  reducedRateFacilitiesMapping.subject .exemption
    "减按每平方米二元的税额征收耕地占用税"
    (decode := reducedRateFacilitiesMapping.decodeSplit "、")
    (prerequisites := ["占用耕地"])
    (quantityConstraint := some "每平方米二元")

@[legal_model] def art7p2Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 7) "2"
    "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元的税额征收耕地占用税。").literalModel
    "七类交通与水利设施占用耕地减按每平方米二元征收耕地占用税。"
    "仅核对第7条第2款。"
    [.art7p2TransportWaterReducedRate]

@[legal_model] def art7p2Mapping : LegalModel.EnumerationMapping art7p2Model :=
  art7p2Model.mapSingleExplicit
    "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元的税额征收耕地占用税。"
    [.art7p2TransportWaterReducedRate]

@[norm_projection] def art7p2Projection : LegalModel.EnumerationProjection art7p2Model :=
  art7p2Mapping.statement .exemption
    "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程"
    (decode := art7p2Mapping.decodeExact
      "减按每平方米二元的税额征收耕地占用税"
      "铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程占用耕地，减按每平方米二元的税额征收耕地占用税。")
    (prerequisites := ["占用耕地"])
    (quantityConstraint := some "每平方米二元")

@[legal_model] def art7p4Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 7) "4"
    "农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障条件的农村居民，在规定用地标准以内新建自用住宅，免征耕地占用税。").literalModel
    "四类特定农村居民在规定用地标准以内新建自用住宅免征耕地占用税。"
    "仅核对第7条第4款。"
    [.art7p4SpecialRuralExemption]

@[legal_model] def art7p4Mapping : LegalModel.EnumerationMapping art7p4Model :=
  art7p4Model.mapSingleExplicit
    "农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障条件的农村居民，在规定用地标准以内新建自用住宅，免征耕地占用税。"
    [.art7p4SpecialRuralExemption]

@[norm_projection] def art7p4Projection : LegalModel.EnumerationProjection art7p4Model :=
  art7p4Mapping.statement .exemption
    "农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障条件的农村居民"
    (decode := art7p4Mapping.decodeExact
      "免征耕地占用税"
      "农村烈士遗属、因公牺牲军人遗属、残疾军人以及符合农村最低生活保障条件的农村居民，在规定用地标准以内新建自用住宅，免征耕地占用税。")
    (prerequisites := ["在规定用地标准以内新建自用住宅"])

@[legal_model] def art7p5Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 7) "5"
    "根据国民经济和社会发展的需要，国务院可以规定免征或者减征耕地占用税的其他情形，报全国人民代表大会常务委员会备案。").literalModel
    "国务院根据国民经济和社会发展需要可规定其他免征或者减征情形并报全国人大常委会备案。"
    "仅核对第7条第5款。"
    [.art7p5StateCouncilRelief]

@[legal_model] def art7p5Mapping : LegalModel.EnumerationMapping art7p5Model :=
  art7p5Model.mapSingleExplicit
    "根据国民经济和社会发展的需要，国务院可以规定免征或者减征耕地占用税的其他情形，报全国人民代表大会常务委员会备案。"
    [.art7p5StateCouncilRelief]

@[norm_projection] def art7p5Projection : LegalModel.EnumerationProjection art7p5Model :=
  art7p5Mapping.statement .authority "国务院"
    (decode := art7p5Mapping.decodeExact
      "规定免征或者减征耕地占用税的其他情形，报全国人民代表大会常务委员会备案"
      "根据国民经济和社会发展的需要，国务院可以规定免征或者减征耕地占用税的其他情形，报全国人民代表大会常务委员会备案。")
    (prerequisites := ["根据国民经济和社会发展的需要"])

@[legal_model] def art11p1Model : LegalModel (List ExemptionsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_053", "2018-12-29"⟩ (.ordinary 11) "1"
    "纳税人因建设项目施工或者地质勘查临时占用耕地，应当依照本法的规定缴纳耕地占用税。纳税人在批准临时占用耕地期满之日起一年内依法复垦，恢复种植条件的，全额退还已经缴纳的耕地占用税。").literalModel
    "临时占用耕地应依法纳税，在批准期满之日起一年内依法复垦恢复种植条件的全额退还。"
    "仅核对第11条第1款。"
    [.art11p1TemporaryOccupationRefund]

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Model :=
  art11p1Model.mapSingleExplicit
    "纳税人因建设项目施工或者地质勘查临时占用耕地，应当依照本法的规定缴纳耕地占用税。纳税人在批准临时占用耕地期满之日起一年内依法复垦，恢复种植条件的，全额退还已经缴纳的耕地占用税。"
    [.art11p1TemporaryOccupationRefund]

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Model :=
  art11p1Mapping.statement .duty "纳税人"
    (decode := art11p1Mapping.decodeExact
      "缴纳耕地占用税；在批准临时占用耕地期满之日起一年内依法复垦，恢复种植条件的，全额退还已经缴纳的耕地占用税"
      "纳税人因建设项目施工或者地质勘查临时占用耕地，应当依照本法的规定缴纳耕地占用税。纳税人在批准临时占用耕地期满之日起一年内依法复垦，恢复种植条件的，全额退还已经缴纳的耕地占用税。")
    (prerequisites := ["因建设项目施工或者地质勘查临时占用耕地"])
    (proceduralTiming := some "批准临时占用耕地期满之日起一年内")
    (quantityConstraint := some "全额退还")

/-! ## 回归断言 -/

example : payableStatus.expected .established .established .negated =
    .established := rfl
example : payableStatus.expected .established .established .established =
    .negated := rfl
example : (farmlandDefinition.expected .established .established).qualifiesAsFarmland =
    .established := rfl
example : (farmlandDefinition.expected .established .negated).qualifiesAsFarmland =
    .negated := rfl
example : basicFarmlandCharge.expected (3 / 2) 1000 = some 2250 := by
  rw [basicFarmlandCharge_three_halves (3 / 2) 1000 (by grind) (by decide)]
  congr 1
  grind
example : basicFarmlandCharge.expected (-1) 1000 = none := rfl
example : reducedCharge.expected .established (5 / 2) =
    (.established, some 500) := by
  rw [reducedCharge_established (5 / 2) (by grind)]
  congr 1
  grind
example : reducedCharge.expected .undetermined 10 =
    (.undetermined, none) := rfl
example :
    temporaryRefund.expected .established .established
        (some ⟨2025, 3, 1⟩) (some ⟨2026, 3, 1⟩) 12345 =
      (.established, some 12345) := by decide
example :
    temporaryRefund.expected .established .established
        (some ⟨2025, 3, 1⟩) (some ⟨2026, 3, 2⟩) 12345 =
      (.negated, none) := by decide
example :
    temporaryRefund.expected .established .established
        (some ⟨2025, 3, 1⟩) (some ⟨2025, 2, 30⟩) 12345 =
      (.undetermined, none) := by decide
example :
    temporaryRefund.expected .established .established
        (some ⟨2025, 2, 30⟩) (some ⟨2025, 3, 1⟩) 12345 =
      (.undetermined, none) := by decide

end CnLaw.Semantics.Economic.FarmlandOccupation.ExemptionsAndSurcharge
