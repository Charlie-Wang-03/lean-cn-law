import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第64至66条 学校建设、教学物资及教育信息化
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

以同一项目或物项为判断单位。区分政策对象、具体措施和落实情况。未查明事实保留待定。
-/

namespace CnLaw.Semantics.Administrative.Education.SchoolResources
open CnLaw CnLaw.Organization

/-! ## 学校基本建设 -/

@[legal_source] def worksText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 64) "1"
    "地方各级人民政府及其有关行政部门必须把学校的基本建设纳入城乡建设规划，统筹安排学校的基本建设用地及所需物资，按照国家有关规定实行优先、优惠政策。"

@[legal_model] structure Works where
  localGovernment : FactStatus
  relevantLocalAdministration : FactStatus
  schoolConstruction : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Arrangements where
  inUrbanRuralPlan : FactStatus
  landCoordinated : FactStatus
  materialsCoordinated : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def planningDuty : LegalModel (Works → FactStatus) :=
  ⟨{ source := worksText, methods := [.literal]
     conclusion := "地方各级人民政府及其有关行政部门须将学校基本建设纳入城乡建设规划，统筹安排用地及所需物资。"
     scopeNote := "此处判断职责范围，具体用地审批另查。"
     assumptions := ["就同一项目和同一责任主体核对职责分工。"]
     externalFacts := ["地方政府身份或相关行政职权，学校基本建设项目性质。"] },
    fun x =>
      (x.localGovernment.or x.relevantLocalAdministration).and x.schoolConstruction⟩

theorem planning_scope (x : Works) :
    (planningDuty.expected x = .established ↔
      (x.localGovernment = .established ∨ x.relevantLocalAdministration = .established) ∧
      x.schoolConstruction = .established) ∧
    (planningDuty.expected x = .negated ↔
      (x.localGovernment = .negated ∧ x.relevantLocalAdministration = .negated) ∨
      x.schoolConstruction = .negated) := by
  simp only [planningDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def worksGap : LegalModel (Works → Arrangements → FactStatus) :=
  ⟨{ source := worksText, methods := [.literal]
     conclusion := "项目属于职责范围且规划、用地统筹或所需物资统筹至少一项有缺口。"
     scopeNote := "只检查三项安排，缺口不直接认定责任。"
     assumptions := ["逐项核对本项目应落实的安排，材料缺失不等于未安排。"]
     externalFacts := ["规划纳入情况，用地和所需物资是否分别得到统筹。"] },
    fun x r =>
      (planningDuty.expected x).and (r.inUrbanRuralPlan.not.or
        (r.landCoordinated.not.or r.materialsCoordinated.not))⟩

theorem works_gap (x : Works) (r : Arrangements) :
    (worksGap.expected x r = .established ↔
      planningDuty.expected x = .established ∧
      (r.inUrbanRuralPlan = .negated ∨ r.landCoordinated = .negated ∨
        r.materialsCoordinated = .negated)) ∧
    (worksGap.expected x r = .negated ↔
      planningDuty.expected x = .negated ∨
      (r.inUrbanRuralPlan = .established ∧ r.landCoordinated = .established ∧
        r.materialsCoordinated = .established)) := by
  simp only [worksGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def worksPreference : LegalModel (Works → FactStatus → FactStatus) :=
  ⟨{ source := worksText, methods := [.literal]
     conclusion := "在国家有关规定适用范围内实行学校基本建设的优先、优惠措施。"
     scopeNote := "不直接推出划拨土地或补贴。"
     assumptions := ["本项政策的适用与规划实际落实分开。"]
     externalFacts := ["项目、主体和国家有关规定对所核措施的适用情况。"] },
    fun x measureApplies => (planningDuty.expected x).and measureApplies⟩

theorem works_measure (x : Works) (measureApplies : FactStatus) :
    (worksPreference.expected x measureApplies = .established ↔
      planningDuty.expected x = .established ∧ measureApplies = .established) ∧
    (worksPreference.expected x measureApplies = .negated ↔
      planningDuty.expected x = .negated ∨ measureApplies = .negated) := by
  simp only [worksPreference, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 教学物资逐项审查 -/

@[legal_source] def goodsText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 65) "1"
    "各级人民政府对教科书及教学用图书资料的出版发行，对教学仪器、设备的生产和供应，对用于学校教育教学和科学研究的图书资料、教学仪器、设备的进口，按照国家有关规定实行优先、优惠政策。"

@[legal_model] structure SupplyLine where
  textbook : FactStatus
  teachingReading : FactStatus
  teachingInstrumentOrEquipment : FactStatus
  publicationOrDistribution : FactStatus
  productionOrSupply : FactStatus
  importation : FactStatus
  booksOrMaterials : FactStatus
  schoolTeachingResearchUse : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def listedOperation : LegalModel (SupplyLine → FactStatus) :=
  ⟨{ source := goodsText, methods := [.literal]
     conclusion := "教科书、教学用图书资料的出版发行，教学仪器设备的生产供应，或法定品类及用途的进口属于列举活动。"
     scopeNote := "仅判断物项和活动范围，不作优惠资格或税额结论。"
     assumptions := ["一行对应一次具体业务，按该业务性质认定出版发行、生产供应和进口。"]
     externalFacts := ["图书资料与教学用图书资料分辨，设备教学属性，进口是否属于用于学校教育教学和科学研究的法定用途。"] },
    fun x =>
      ((x.textbook.or x.teachingReading).and x.publicationOrDistribution).or
        ((x.teachingInstrumentOrEquipment.and x.productionOrSupply).or
          (x.importation.and
            ((x.booksOrMaterials.or x.teachingInstrumentOrEquipment).and
              x.schoolTeachingResearchUse)))⟩

theorem operation_routes (x : SupplyLine) :
    (listedOperation.expected x = .established ↔
      ((x.textbook = .established ∨ x.teachingReading = .established) ∧
        x.publicationOrDistribution = .established) ∨
      (x.teachingInstrumentOrEquipment = .established ∧ x.productionOrSupply = .established) ∨
      (x.importation = .established ∧
        (x.booksOrMaterials = .established ∨ x.teachingInstrumentOrEquipment = .established) ∧
        x.schoolTeachingResearchUse = .established)) ∧
    (listedOperation.expected x = .negated ↔
      ((x.textbook = .negated ∧ x.teachingReading = .negated) ∨
        x.publicationOrDistribution = .negated) ∧
      (x.teachingInstrumentOrEquipment = .negated ∨ x.productionOrSupply = .negated) ∧
      (x.importation = .negated ∨
        (x.booksOrMaterials = .negated ∧ x.teachingInstrumentOrEquipment = .negated) ∨
        x.schoolTeachingResearchUse = .negated)) := by
  simp only [listedOperation, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def goodsPreference :
    LegalModel (FactStatus → SupplyLine → FactStatus → FactStatus) :=
  ⟨{ source := goodsText, methods := [.literal]
     conclusion := "各级人民政府对列举业务按国家有关规定实行优先、优惠政策。"
     scopeNote := "针对具体政策措施，未建模关税、进口环节税及审批。"
     assumptions := ["物项用途与具体国家规定的适用条件分别认定。"]
     externalFacts := ["政府主体、同一业务事实及适用该项政策的国家规定。"] },
    fun government x underNationalRules =>
      government.and ((listedOperation.expected x).and underNationalRules)⟩

theorem goods_measure (government : FactStatus) (x : SupplyLine) (underNationalRules : FactStatus) :
    (goodsPreference.expected government x underNationalRules = .established ↔
      government = .established ∧ listedOperation.expected x = .established ∧
      underNationalRules = .established) ∧
    (goodsPreference.expected government x underNationalRules = .negated ↔
      government = .negated ∨ listedOperation.expected x = .negated ∨
      underNationalRules = .negated) := by
  simp only [goodsPreference, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure RequestLine where
  operation : SupplyLine
  underNationalRules : FactStatus
  implemented : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def deliveryGap : LegalModel (FactStatus → RequestLine → FactStatus) :=
  ⟨{ source := goodsText, methods := [.literal]
     conclusion := "某项适用的优先、优惠措施未落实。"
     scopeNote := "单列执行缺口，不判断损害或救济。"
     assumptions := ["落实状态与适用依据指向同一项应实施的措施。"]
     externalFacts := ["同一政府、物项业务、政策适用情况及措施是否已落实。"] },
    fun government r =>
      (goodsPreference.expected government r.operation r.underNationalRules).and
        r.implemented.not⟩

theorem line_gap (government : FactStatus) (r : RequestLine) :
    (deliveryGap.expected government r = .established ↔
      goodsPreference.expected government r.operation r.underNationalRules = .established ∧
      r.implemented = .negated) ∧
    (deliveryGap.expected government r = .negated ↔
      goodsPreference.expected government r.operation r.underNationalRules = .negated ∨
      r.implemented = .established) := by
  simp only [deliveryGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def anyDeliveryGap :
    LegalModel (FactStatus → FactStatus → List RequestLine → FactStatus) :=
  ⟨{ source := goodsText, methods := [.literal]
     conclusion := "给定主体负责的业务中至少存在一项具体政策落实缺口。"
     scopeNote := "已确认非政府主体时即排除此处的政府职责，否则整体排除还需完整清单。"
     assumptions := ["固定待查主体，各项按同一审查范围归集，不跨物项拼接条件。"]
     externalFacts := ["政府身份，清单完整性，各项业务及执行记录。"] },
    fun government complete rows =>
      government.and ((FactStatus.any (rows.map (deliveryGap.expected .established))).or
        (if complete = .established then .negated else .undetermined))⟩

theorem gap_witness (g c : FactStatus) (rows : List RequestLine) :
    anyDeliveryGap.expected g c rows = .established ↔
      ∃ r ∈ rows, deliveryGap.expected g r = .established := by
  cases g <;> cases c <;>
    simp [anyDeliveryGap, deliveryGap, goodsPreference, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.any_eq_established_iff]

theorem clear_inventory (g c : FactStatus) (rows : List RequestLine) :
    anyDeliveryGap.expected g c rows = .negated ↔
      g = .negated ∨ (c = .established ∧ ∀ r ∈ rows, deliveryGap.expected g r = .negated) := by
  cases g <;> cases c <;>
    simp [anyDeliveryGap, deliveryGap, goodsPreference, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.any_eq_negated_iff]

/-! ## 教育信息化 -/

@[legal_model] def stateDigitalPolicy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 66) "1"
       "国家推进教育信息化，加快教育信息基础设施建设，利用信息技术促进优质教育资源普及共享，提高教育教学水平和教育管理水平。"
     methods := [.literal]
     conclusion := "国家推进教育信息化，包括加快教育信息基础设施建设、以信息技术促进优质教育资源普及共享、提高教育教学和管理水平。"
     scopeNote := "核对所列工作方向，命中一项不代表整体任务完成。"
     assumptions := ["只核对教育信息化工作中的具体举措。"]
     externalFacts := ["国家主体、举措与所列方向的关联。"] },
    fun state infrastructure sharingViaIT teachingQuality managementQuality =>
      state.and
        (infrastructure.or (sharingViaIT.or (teachingQuality.or managementQuality)))⟩

theorem digital_scope (state : FactStatus) (infrastructure sharingViaIT teachingQuality managementQuality : FactStatus) :
    (stateDigitalPolicy.expected state infrastructure sharingViaIT teachingQuality managementQuality = .established ↔
      state = .established ∧
      (infrastructure = .established ∨ sharingViaIT = .established ∨
        teachingQuality = .established ∨ managementQuality = .established)) ∧
    (stateDigitalPolicy.expected state infrastructure sharingViaIT teachingQuality managementQuality = .negated ↔
      state = .negated ∨
      (infrastructure = .negated ∧ sharingViaIT = .negated ∧ teachingQuality = .negated ∧
        managementQuality = .negated)) := by
  simp only [stateDigitalPolicy, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def technologyText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 66) "2"
    "县级以上人民政府及其有关部门应当发展教育信息技术和其他现代化教学方式，有关行政部门应当优先安排，给予扶持。"

@[legal_model] def developmentDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := technologyText, methods := [.literal]
     conclusion := "县级以上政府及其有关部门应发展教育信息技术和其他现代化教学方式。"
     scopeNote := "按工作事项分列，两类工作不相互抵销。"
     assumptions := ["有关部门须隶属相应层级并负有相关职权。"]
     externalFacts := ["县级以上人民政府或其有关部门身份，事项类型。"] },
    fun countyOrAbove relevantDepartment informationTechnology otherModernMethod =>
      (countyOrAbove.or relevantDepartment).and
        (informationTechnology.or otherModernMethod)⟩

theorem development_scope (countyOrAbove relevantDepartment : FactStatus) (informationTechnology otherModernMethod : FactStatus) :
    (developmentDuty.expected countyOrAbove relevantDepartment informationTechnology otherModernMethod = .established ↔
      (countyOrAbove = .established ∨ relevantDepartment = .established) ∧
      (informationTechnology = .established ∨ otherModernMethod = .established)) ∧
    (developmentDuty.expected countyOrAbove relevantDepartment informationTechnology otherModernMethod = .negated ↔
      (countyOrAbove = .negated ∧ relevantDepartment = .negated) ∨
      (informationTechnology = .negated ∧ otherModernMethod = .negated)) := by
  simp only [developmentDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def supportGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := technologyText, methods := [.literal]
     conclusion := "有关行政部门对所涉工作未优先安排或未给予扶持，存在相应缺口。"
     scopeNote := "前句发展职责与后句优先安排、扶持分别核实。"
     assumptions := ["是否属于后句有关行政部门由职权和层级另行确定。"]
     externalFacts := ["有关行政部门、工作类别、优先安排和扶持情况。"] },
    fun relevantAdministration informationTechnology otherModernMethod prioritized supported =>
      relevantAdministration.and ((informationTechnology.or otherModernMethod).and
        (prioritized.not.or supported.not))⟩

theorem priority_and_support (relevantAdministration : FactStatus) (informationTechnology otherModernMethod : FactStatus) (prioritized supported : FactStatus) :
    (supportGap.expected relevantAdministration informationTechnology otherModernMethod prioritized supported = .established ↔
      relevantAdministration = .established ∧
      (informationTechnology = .established ∨ otherModernMethod = .established) ∧
      (prioritized = .negated ∨ supported = .negated)) ∧
    (supportGap.expected relevantAdministration informationTechnology otherModernMethod prioritized supported = .negated ↔
      relevantAdministration = .negated ∨
      (informationTechnology = .negated ∧ otherModernMethod = .negated) ∨
      (prioritized = .established ∧ supported = .established)) := by
  simp only [supportGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def promotionEncouraged :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 66) "3"
       "国家鼓励学校及其他教育机构推广运用现代化教学方式。"
     methods := [.literal]
     conclusion := "国家鼓励学校及其他教育机构推广运用现代化教学方式。"
     scopeNote := "鼓励不设强制采用义务。"
     assumptions := ["按机构的具体推广运用事项核对。"]
     externalFacts := ["学校或其他教育机构身份，是否涉及推广运用现代化教学方式。"] },
    fun school otherInstitution promoteModernTeaching =>
      (school.or otherInstitution).and promoteModernTeaching⟩

theorem promotion_scope (school otherInstitution : FactStatus) (promoteModernTeaching : FactStatus) :
    (promotionEncouraged.expected school otherInstitution promoteModernTeaching = .established ↔
      (school = .established ∨ otherInstitution = .established) ∧
      promoteModernTeaching = .established) ∧
    (promotionEncouraged.expected school otherInstitution promoteModernTeaching = .negated ↔
      (school = .negated ∧ otherInstitution = .negated) ∨ promoteModernTeaching = .negated) := by
  simp only [promotionEncouraged, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 物资安排不明时不能以已经纳入规划、安排用地替代。 -/
theorem materials_independent (materials : FactStatus) :
    worksGap.expected ⟨.negated, .established, .established⟩
      ⟨.established, .established, materials⟩ = materials.not := by
  cases materials <;> rfl

/-- 进口的一批图书用途待查，另一批非进口的图书有明确教学科研用途。 -/
theorem separate_shipments (purpose : FactStatus) :
    let first : SupplyLine :=
      ⟨.negated, .negated, .negated, .negated, .negated, .established, .established, purpose⟩
    let second := { first with importation := .negated, schoolTeachingResearchUse := .established }
    anyDeliveryGap.expected .established .established
      [⟨first, .established, .negated⟩, ⟨second, .established, .negated⟩] = purpose := by
  cases purpose <;> rfl

theorem unresolved_inventory (g c : FactStatus) (rows : List RequestLine)
    (hg : g ≠ .negated) (hc : c ≠ .established)
    (hr : ∀ r ∈ rows, deliveryGap.expected g r ≠ .established) :
    anyDeliveryGap.expected g c rows = .undetermined := by
  rw [FactStatus.eq_undetermined_iff_of_established_negated
    (gap_witness g c rows) (clear_inventory g c rows)]
  exact ⟨fun ⟨r, hm, he⟩ => hr r hm he, fun h => h.elim hg (fun p => hc p.1)⟩

theorem priority_does_not_supply_support (support : FactStatus) :
    supportGap.expected .established .negated .established .established support =
      support.not := by
  cases support <;> rfl

theorem resources_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [planningDuty.reading.source.provision, worksGap.reading.source.provision,
     worksPreference.reading.source.provision, listedOperation.reading.source.provision,
     goodsPreference.reading.source.provision, deliveryGap.reading.source.provision,
     anyDeliveryGap.reading.source.provision, stateDigitalPolicy.reading.source.provision,
     developmentDuty.reading.source.provision, supportGap.reading.source.provision,
     promotionEncouraged.reading.source.provision] =
    [item 64 "1", item 64 "1", item 64 "1", item 65 "1", item 65 "1", item 65 "1", item 65 "1",
     item 66 "1", item 66 "2", item 66 "2", item 66 "3"] := by rfl

example :
    let equipment : SupplyLine :=
      ⟨.negated, .negated, .established, .negated, .established, .negated, .negated, .negated⟩
    goodsPreference.expected .established equipment .undetermined = .undetermined ∧
    anyDeliveryGap.expected .negated .undetermined [] = .negated ∧
    promotionEncouraged.expected .negated .established .established = .established := by decide

end CnLaw.Semantics.Administrative.Education.SchoolResources
