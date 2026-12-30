import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2024〕9号第3条；https://www.court.gov.cn/fabu/xiangqing/440841.html
2024-08-21公布，2024-08-22施行；适用时点依第19条另行核实。 -/
namespace CnLaw.Semantics.FoodDrugAgency
open CnLaw CnLaw.Organization

/-- 否定表示该事实明确不成立，未审结则待核。 -/
@[legal_model] structure Evidence where
  entrusted : FactStatus
  /-- 食品不合食品安全标准或药品是假药、劣药，由外部依类别认定。 -/
  unsafeProduct : FactStatus
  knew : FactStatus
  professional : FactStatus
  /-- 购买者依食品安全法第148条第2款或药品管理法第144条第3款，向受托人请求惩罚性赔偿；类别及依据的匹配由外部核实。 -/
  buyerClaim : FactStatus
  punitivePaid : FactStatus
  compensationPaid : FactStatus
  /-- 受托人向生产者请求追偿。 -/
  producerClaim : FactStatus
  deriving DecidableEq

/-- 三分量依次对应购买者请求、明知职业代购追偿不支持、不知道代购追偿依法支持。
否定只表示对应路径不具备，不能推断其他权利消灭。 -/
@[legal_model] structure Review where
  buyerSupport : FactStatus
  denyRecourse : FactStatus
  supportRecourse : FactStatus
  deriving DecidableEq

@[legal_model] def assess (e : Evidence) : Review :=
  ⟨FactStatus.all [e.entrusted, e.unsafeProduct, e.knew, e.professional, e.buyerClaim],
   FactStatus.all [e.entrusted, e.unsafeProduct, e.knew, e.professional, e.punitivePaid, e.producerClaim],
   FactStatus.all [e.entrusted, e.unsafeProduct, e.knew.not, e.compensationPaid, e.producerClaim]⟩

@[legal_model] def agency : LegalModel (Evidence → Review) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释", "2024-08-21", 3, "1"⟩,
      "受托人明知购买者委托购买的是不符合食品安全标准的食品或者假药、劣药仍然代购，购买者依照食品安全法第一百四十八条第二款或者药品管理法第一百四十四条第三款规定请求受托人承担惩罚性赔偿责任的，人民法院应予支持，但受托人不以代购为业的除外。"⟩
     supporting := [⟨⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释", "2024-08-21", 3, "2"⟩,
      "以代购为业的受托人明知是不符合食品安全标准的食品或者假药、劣药仍然代购，向购买者承担惩罚性赔偿责任后向生产者追偿的，人民法院不予支持。受托人不知道是不符合食品安全标准的食品或者假药、劣药而代购，向购买者承担赔偿责任后向生产者追偿的，人民法院依法予以支持。"⟩, .relatedProvision, "赔后追偿的两条路径。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别审查购买者请求、明知职业代购赔后追偿和不知道代购赔后追偿。"
     scopeNote := "路径状态不代替其他责任或依法支持范围；不判断食品药品性质及赔偿金额。"
     assumptions := ["三值输入表示事实审查结果，明确不知道才将明知设为否定。"]
     externalFacts := ["第19条适用、请求对象及同一交易，食品药品性质、委托、认知、职业性与赔偿承担。", "两种赔偿承担事实分别核实；依法支持的范围及其他法律要件另审。"] }, assess⟩

theorem review_iff (e : Evidence) (r : Review) :
    agency.expected e = r ↔
      r.buyerSupport = FactStatus.all [e.entrusted, e.unsafeProduct, e.knew, e.professional, e.buyerClaim] ∧
      r.denyRecourse = FactStatus.all [e.entrusted, e.unsafeProduct, e.knew, e.professional, e.punitivePaid, e.producerClaim] ∧
      r.supportRecourse = FactStatus.all [e.entrusted, e.unsafeProduct, e.knew.not, e.compensationPaid, e.producerClaim] := by
  cases r
  simp [agency, assess, Review.mk.injEq, eq_comm]

@[legal_auxiliary "三值合取成立的充要条件"]
private theorem all_established (xs : List FactStatus) :
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h, ← ih]

theorem buyer_iff (e : Evidence) :
    (agency.expected e).buyerSupport = .established ↔
    e.entrusted = .established ∧ e.unsafeProduct = .established ∧
    e.knew = .established ∧ e.professional = .established ∧ e.buyerClaim = .established := by
  simp [agency, assess, all_established]

theorem denial_iff (e : Evidence) :
    (agency.expected e).denyRecourse = .established ↔
    e.entrusted = .established ∧ e.unsafeProduct = .established ∧
    e.knew = .established ∧ e.professional = .established ∧
    e.punitivePaid = .established ∧ e.producerClaim = .established := by
  simp [agency, assess, all_established]

theorem recourse_iff (e : Evidence) :
    (agency.expected e).supportRecourse = .established ↔
    e.entrusted = .established ∧ e.unsafeProduct = .established ∧
    e.knew = .negated ∧ e.compensationPaid = .established ∧ e.producerClaim = .established := by
  cases h : e.knew <;> simp [agency, assess, all_established, h, FactStatus.not]

theorem professional_boundary :
    agency.expected ⟨.established,.established,.established,.established,.established,.established,.established,.established⟩ = ⟨.established,.established,.negated⟩ ∧
    agency.expected ⟨.established,.established,.established,.negated,.established,.established,.established,.established⟩ = ⟨.negated,.negated,.negated⟩ := by decide

theorem unpaid_boundary :
    agency.expected ⟨.established,.established,.established,.established,.established,.negated,.negated,.established⟩ = ⟨.established,.negated,.negated⟩ := by decide

theorem unknowing_without_profession (p : FactStatus) :
    agency.expected ⟨.established,.established,.negated,p,.established,.negated,.established,.established⟩ = ⟨.negated,.negated,.established⟩ := by
  cases p <;> rfl

theorem pending_knowledge :
    agency.expected ⟨.established,.established,.undetermined,.established,.established,.established,.established,.established⟩ = ⟨.undetermined,.undetermined,.undetermined⟩ := by decide

theorem pending_profession :
    agency.expected ⟨.established,.established,.established,.undetermined,.established,.established,.established,.established⟩ = ⟨.undetermined,.undetermined,.negated⟩ := by decide

theorem different_payments :
    agency.expected ⟨.established,.established,.negated,.undetermined,.established,.negated,.established,.established⟩ = ⟨.negated,.negated,.established⟩ := by decide

/-- 精确约束第3条第1款主源及第2款辅助法源的条款和解释身份。 -/
theorem source_positions :
    agency.reading.source.provision.law = .pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释" ∧
    agency.reading.source.provision.edition = "2024-08-21" ∧
    agency.reading.source.provision.article = 3 ∧
    agency.reading.source.provision.paragraph = "1" ∧
    (agency.reading.supporting.map (fun s => s.source.provision.paragraph)) = ["2"] ∧
    (agency.reading.supporting.map (fun s => s.source.provision.article)) = [3] ∧
    (agency.reading.supporting.map (fun s => s.source.provision.law)) = [agency.reading.source.provision.law] ∧
    (agency.reading.supporting.map (fun s => s.source.provision.edition)) = ["2024-08-21"] := by decide

/-- 分类事实取代 base 中的产品和请求依据字段，其余字段属于同一案件。 -/
@[legal_model] structure ClassifiedEvidence where
  base : Evidence
  unsafeFood : FactStatus
  fakeOrSubstandardDrug : FactStatus
  foodLawClaim : FactStatus
  drugLawClaim : FactStatus
  deriving DecidableEq

/-- 购买者请求必须匹配产品类别；追偿路径不依赖请求依据。 -/
@[legal_model] def assessClassified (c : ClassifiedEvidence) : Review :=
  let product := c.unsafeFood.or c.fakeOrSubstandardDrug
  let matchedClaim := (c.unsafeFood.and c.foodLawClaim).or
    (c.fakeOrSubstandardDrug.and c.drugLawClaim)
  assess { c.base with unsafeProduct := product, buyerClaim := matchedClaim }

/-- 第3条分类入口：按产品类别与请求依据配对，追偿仍依各自事实审查。 -/
@[legal_model] def classifiedAgency : LegalModel (ClassifiedEvidence → Review) :=
  ⟨{ agency.reading with
     conclusion := "食品和药品分别对应条文所引请求依据；两条追偿路径独立审查。"
     scopeNote := "分类事实替代基础记录的产品及购买者请求字段；不判断其他要件、赔偿范围或金额。"
     assumptions := ["类别与购买者援引依据按食品、药品分别配对；类别不预设互斥。", "明确不知道才将明知设为否定。"]
     externalFacts := ["第19条时间适用、同一交易、请求对象及产品类别、法律依据、委托、认知和职业性须外部核实。", "两类赔偿承担及其他法定要件、依法支持范围须外部审查。"] }, assessClassified⟩

/-- 三个分量的完整三值输出，包括否定和待核。 -/
theorem classified_review_iff (c : ClassifiedEvidence) (r : Review) :
    classifiedAgency.expected c = r ↔
      r.buyerSupport = FactStatus.all [c.base.entrusted, c.unsafeFood.or c.fakeOrSubstandardDrug,
        c.base.knew, c.base.professional,
        (c.unsafeFood.and c.foodLawClaim).or (c.fakeOrSubstandardDrug.and c.drugLawClaim)] ∧
      r.denyRecourse = FactStatus.all [c.base.entrusted, c.unsafeFood.or c.fakeOrSubstandardDrug,
        c.base.knew, c.base.professional, c.base.punitivePaid, c.base.producerClaim] ∧
      r.supportRecourse = FactStatus.all [c.base.entrusted, c.unsafeFood.or c.fakeOrSubstandardDrug,
        c.base.knew.not, c.base.compensationPaid, c.base.producerClaim] := by
  cases r
  simp [classifiedAgency, assessClassified, assess, Review.mk.injEq, eq_comm]

theorem mismatched_basis :
    classifiedAgency.expected ⟨⟨.established,.established,.established,.established,.established,.established,.established,.established⟩,
      .established,.negated,.negated,.established⟩ = ⟨.negated,.established,.negated⟩ ∧
    classifiedAgency.expected ⟨⟨.established,.established,.established,.established,.established,.established,.established,.established⟩,
      .negated,.established,.established,.negated⟩ = ⟨.negated,.established,.negated⟩ := by decide

theorem pending_matching :
    classifiedAgency.expected ⟨⟨.established,.established,.established,.established,.established,.established,.established,.established⟩,
      .established,.negated,.undetermined,.established⟩ = ⟨.undetermined,.established,.negated⟩ := by decide

theorem matched_recourse_branch :
    classifiedAgency.expected ⟨⟨.established,.established,.negated,.undetermined,.established,.negated,.established,.established⟩,
      .negated,.established,.negated,.established⟩ = ⟨.negated,.negated,.established⟩ := by decide

end CnLaw.Semantics.FoodDrugAgency
