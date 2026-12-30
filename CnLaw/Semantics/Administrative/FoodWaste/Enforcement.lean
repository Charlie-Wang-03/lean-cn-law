import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国反食品浪费法》食堂、外卖点餐与浪费责任

2021-04-29 通过、公布并施行（第32条）。先查第8条第1、3款的部分义务和
第29条的处理，另查第10、28条的义务和责任。每次查询针对一个主体、一项行为
和一个拟执法部门。事实未查明用 undetermined，未触发某一款不排除其他依据。
仅核对本法列明的通常后果，不处理处罚竞合、减免或程序合法性。
-/

namespace CnLaw.Semantics.FoodWaste
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def art8p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", .ordinary 8, "1"⟩
  quotation := "设有食堂的单位应当建立健全食堂用餐管理制度，制定、实施防止食品浪费措施，加强宣传教育，增强反食品浪费意识。"

/-- 仅查单位是否违反措施义务。制定与实施分别取证，允许仅有其一。 -/
@[legal_model] def measuresBreach (hasCanteen adopted implemented : FactStatus) : FactStatus :=
  hasCanteen.and (adopted.and implemented).not

@[legal_model] def measures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art8p1
     methods := [.literal]
     conclusion := "制定、实施并列要求，两者均做到才履行这一部分义务。"
     scopeNote := "限设有食堂的单位，不以措施履行推定管理制度或宣传教育达标。"
     externalFacts := ["单位是否设有食堂，措施是否制定、是否实际实施。"] },
   measuresBreach⟩

/-- 一项确定欠缺就足够，即使另一项尚未查清。 -/
theorem measures_breach_iff (u a i : FactStatus) :
    measuresBreach u a i = .established ↔
      u = .established ∧ (a = .negated ∨ i = .negated) := by
  rw [measuresBreach, FactStatus.and_eq_established_iff]
  cases a <;> cases i <;> simp [FactStatus.and, FactStatus.not]

@[legal_source] def art8p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", .ordinary 8, "3"⟩
  quotation := "单位食堂应当改进供餐方式，在醒目位置张贴或者摆放反食品浪费标识，引导用餐人员适量点餐、取餐；对有浪费行为的，应当及时予以提醒、纠正。"

/-- 两个分量依次为标识义务违反、针对浪费行为的及时提醒和纠正义务违反。
张贴、摆放各自包含醒目位置要求；提醒与纠正各自包含及时性。 -/
@[legal_model] def canteenBreaches
    (unitCanteen posted displayed wasting reminded corrected : FactStatus) : FactStatus × FactStatus :=
  (unitCanteen.and (posted.or displayed).not,
   unitCanteen.and (wasting.and (reminded.and corrected).not))

@[legal_model] def canteen : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
    FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art8p3
     methods := [.literal]
     conclusion := "标识两种方式择一即可；针对浪费行为的提醒和纠正则并列要求。"
     scopeNote := "限单位食堂的标识与现场干预，不评价改进供餐或一般引导。"
     externalFacts := ["食堂属性、标识位置和方式、浪费行为、提醒与纠正是否及时。"] },
   canteenBreaches⟩

/-- 标识缺失与现场干预各有独立条件，不以已经发生浪费作为标识义务前提。 -/
theorem canteen_breaches_iff (c p d w r k : FactStatus) :
    ((canteenBreaches c p d w r k).1 = .established ↔
      c = .established ∧ p = .negated ∧ d = .negated) ∧
    ((canteenBreaches c p d w r k).2 = .established ↔
      c = .established ∧ w = .established ∧ (r = .negated ∨ k = .negated)) := by
  constructor
  · simp only [canteenBreaches, FactStatus.and_eq_established_iff]
    cases p <;> cases d <;> simp [FactStatus.or, FactStatus.not]
  · simp only [canteenBreaches, FactStatus.and_eq_established_iff]
    cases r <;> cases k <;> simp [FactStatus.and, FactStatus.not]

/-- 仅醒目摆放已满足标识要求；发生浪费后只提醒而未纠正，仍违反现场干预义务。 -/
example :
    canteenBreaches .established .negated .established .established .established .negated =
      (.negated, .established) ∧
    canteenBreaches .established .negated .negated .negated .undetermined .undetermined =
      (.established, .negated) := by decide

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", .ordinary 29, "1"⟩
  quotation := "违反本法规定，设有食堂的单位未制定或者未实施防止食品浪费措施的，由县级以上地方人民政府指定的部门责令改正，给予警告。"

/-- 拟执法部门是否应责令改正并给予警告。指定须来自县级以上地方人民政府。 -/
@[legal_model] def orderAndWarn (hasCanteen adopted implemented designated : FactStatus) : FactStatus :=
  (measuresBreach hasCanteen adopted implemented).and designated

@[legal_model] def warning : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal, .systematic]
     supporting := [⟨art8p1, .relatedProvision, "同版第8条第1款规定单位的两项措施义务。"⟩]
     conclusion := "未制定或者未实施均触发指定部门的改正命令与警告，无须先有拒不改正。"
     scopeNote := "只查第29条，不从现场单项失误自动推定单位未实施措施。"
     externalFacts := ["单位与措施事实，拟执法部门是否取得本条所指指定。"] },
   orderAndWarn⟩

/-- 第29条的主体、行为和执法机关条件缺一不可。 -/
theorem warning_iff (u a i d : FactStatus) :
    orderAndWarn u a i d = .established ↔
      (u = .established ∧ (a = .negated ∨ i = .negated)) ∧ d = .established := by
  rw [orderAndWarn, FactStatus.and_eq_established_iff, measures_breach_iff]

/-- 已制定但实施待查时保留未定；已确认未实施时制定情况不改变结论。 -/
theorem implementation_boundary (a : FactStatus) :
    orderAndWarn .established .established .undetermined .established = .undetermined ∧
    orderAndWarn .established a .negated .established = .established ∧
    orderAndWarn .established .established .established .established = .negated := by
  cases a <;> decide

@[legal_source] def art28p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_074", "2021-04-29", .ordinary 28, "3"⟩
  quotation := "违反本法规定，食品生产经营者在食品生产经营过程中造成严重食品浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，拒不改正的，处五千元以上五万元以下罚款。"

/-- 同一拟执法部门的两条资格路径均以县级以上地方人民政府为限。
严重浪费须由该主体在食品生产经营过程中造成，拒不改正另行认定。 -/
@[legal_model] structure ProductionFacts where
  operator : FactStatus
  causedWasteInProcess : FactStatus
  serious : FactStatus
  marketRegulator : FactStatus
  designated : FactStatus
  refusal : FactStatus

/-- 本款责令改正的条件，不以拒不改正为前提。 -/
@[legal_model] def correction (f : ProductionFacts) : FactStatus :=
  (f.operator.and (f.causedWasteInProcess.and f.serious)).and (f.marketRegulator.or f.designated)

/-- 拟处罚款以整数分计，0 表示不罚。返回改正条件、罚款条件、该款罚款方案是否成立。 -/
@[legal_model] def production (f : ProductionFacts) (fen : Nat) : FactStatus × FactStatus × FactStatus :=
  let order := correction f
  let fine := order.and f.refusal
  (order, fine, fine.and (.ofBool (accepts (.band false 5000 50000) fen)))

@[legal_model] def sanctions : LegalModel (ProductionFacts → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art28p3
     methods := [.literal]
     conclusion := "两种部门资格择一，严重浪费先触发责令改正，拒不改正才进入含两端的罚款档。"
     scopeNote := "仅本款普通罚款，不套用第2款的明显浪费、警告或金额。"
     assumptions := ["分为最小单位，0 表示省略罚款。"]
     externalFacts := ["生产经营者身份、过程与因果关系、严重性、两种部门资格、拒不改正。"] },
   production⟩

/-- 监管部门与指定部门不要求双重资格。 -/
theorem correction_iff (f : ProductionFacts) :
    correction f = .established ↔
      (f.operator = .established ∧ f.causedWasteInProcess = .established ∧ f.serious = .established) ∧
      (f.marketRegulator = .established ∨ f.designated = .established) := by
  simp only [correction, FactStatus.and_eq_established_iff]
  cases f.marketRegulator <;> cases f.designated <;> simp [FactStatus.or]

/-- 即便金额合法也须核定拒不改正；金额不改变前两项判断。 -/
theorem fine_iff (f : ProductionFacts) (n : Nat) :
    ((production f n).2.1 = .established ↔ correction f = .established ∧ f.refusal = .established) ∧
    ((production f n).2.2 = .established ↔
      (correction f = .established ∧ f.refusal = .established) ∧ 500000 ≤ n ∧ n ≤ 5000000) := by
  have h (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  simp [production, FactStatus.and_eq_established_iff, h, accepts_band]

/-- 合成事实：市场监管部门无另行指定，拒不改正尚待查明或已否定。 -/
example :
    production ⟨.established, .established, .established, .established, .negated, .undetermined⟩
      500000 = (.established, .undetermined, .undetermined) ∧
    production ⟨.established, .established, .established, .established, .negated, .negated⟩
      500000 = (.established, .negated, .negated) := by decide

/-- 合成事实：仅有指定资格，拒不改正。逐分检验上下限及省略罚款。 -/
theorem fine_edges :
    let f : ProductionFacts := ⟨.established, .established, .established, .negated, .established, .established⟩
    [0, 1, 499999, 500000, 500001, 4999999, 5000000, 5000001].map (fun n => (production f n).2.2) =
      [.negated, .negated, .negated, .established, .established, .established, .established, .negated] := by
  decide

/- 按原文定位义务和责任。第8条全文投影，措施、标识和现场干预另有事实判断。 -/
@[legal_model, legal_non_action] inductive OrderClause where
  | unitDuties
  | supplyManagement
  | mealService
  | unitWarning
  | platformNotice
  | menuDetails
  | missingReminder
  | excessOrder
  | seriousWaste
  deriving DecidableEq, Repr

@[legal_model] def unitDuties : LegalModel (List OrderClause) :=
  art8p1.literalModel
    "设有食堂的单位同时负有制度、措施和宣传教育等义务。"
    "定位第8条第1款，不以条文定位推断个案事实。" [.unitDuties]

@[legal_model] def unitDutiesMap : LegalModel.EnumerationMapping unitDuties :=
  unitDuties.mapSingle "设有食堂的单位应当建立健全食堂用餐管理制度，制定、实施防止食品浪费措施，加强宣传教育，增强反食品浪费意识。"

@[norm_projection] def unitDutiesProjection : LegalModel.EnumerationProjection unitDuties :=
  unitDutiesMap.statement .duty "设有食堂的单位"
    (decode := unitDutiesMap.decodeExact "建立健全食堂用餐管理制度，制定、实施防止食品浪费措施，加强宣传教育，增强反食品浪费意识"
      "设有食堂的单位应当建立健全食堂用餐管理制度，制定、实施防止食品浪费措施，加强宣传教育，增强反食品浪费意识。")

@[legal_model] def supplyManagement : LegalModel (List OrderClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 8) "2"
    "单位食堂应当加强食品采购、储存、加工动态管理，根据用餐人数采购、做餐、配餐，提高原材料利用率和烹饪水平，按照健康、经济、规范的原则提供饮食，注重饮食平衡。").literalModel
    "单位食堂须动态管理采购储存加工，按人数供餐并兼顾营养平衡。"
    "定位第8条第2款，不以条文定位推断个案事实。" [.supplyManagement]

@[legal_model] def supplyManagementMap : LegalModel.EnumerationMapping supplyManagement :=
  supplyManagement.mapSingle "单位食堂应当加强食品采购、储存、加工动态管理，根据用餐人数采购、做餐、配餐，提高原材料利用率和烹饪水平，按照健康、经济、规范的原则提供饮食，注重饮食平衡。"

@[norm_projection] def supplyManagementProjection : LegalModel.EnumerationProjection supplyManagement :=
  supplyManagementMap.statement .duty "单位食堂"
    (decode := supplyManagementMap.decodeExact "加强食品采购、储存、加工动态管理，根据用餐人数采购、做餐、配餐，提高原材料利用率和烹饪水平，按照健康、经济、规范的原则提供饮食，注重饮食平衡"
      "单位食堂应当加强食品采购、储存、加工动态管理，根据用餐人数采购、做餐、配餐，提高原材料利用率和烹饪水平，按照健康、经济、规范的原则提供饮食，注重饮食平衡。")

@[legal_model] def mealService : LegalModel (List OrderClause) :=
  art8p3.literalModel
    "单位食堂须改进供餐、设置标识并引导适量，对浪费行为还须及时提醒纠正。"
    "定位第8条第3款，不以条文定位推断个案事实。" [.mealService]

@[legal_model] def mealServiceMap : LegalModel.EnumerationMapping mealService :=
  mealService.mapSingle "单位食堂应当改进供餐方式，在醒目位置张贴或者摆放反食品浪费标识，引导用餐人员适量点餐、取餐；对有浪费行为的，应当及时予以提醒、纠正。"

@[norm_projection] def mealServiceProjection : LegalModel.EnumerationProjection mealService :=
  mealServiceMap.statement .duty "单位食堂"
    (decode := mealServiceMap.decodeExact "改进供餐方式，在醒目位置张贴或者摆放反食品浪费标识，引导用餐人员适量点餐、取餐；对有浪费行为的，应当及时予以提醒、纠正"
      "单位食堂应当改进供餐方式，在醒目位置张贴或者摆放反食品浪费标识，引导用餐人员适量点餐、取餐；对有浪费行为的，应当及时予以提醒、纠正。")

@[legal_model] def unitWarning : LegalModel (List OrderClause) :=
  art29.literalModel
    "未制定或未实施措施，指定部门责令改正并警告。"
    "定位第29条第1款，不以条文定位推断个案事实。" [.unitWarning]

@[legal_model] def unitWarningMap : LegalModel.EnumerationMapping unitWarning :=
  unitWarning.mapSingle "违反本法规定，设有食堂的单位未制定或者未实施防止食品浪费措施的，由县级以上地方人民政府指定的部门责令改正，给予警告。"

@[norm_projection] def unitWarningProjection : LegalModel.EnumerationProjection unitWarning :=
  unitWarningMap.statement .penalty "设有食堂的单位"
    (decode := unitWarningMap.decodeExact "未制定或者未实施防止食品浪费措施的，由县级以上地方人民政府指定的部门责令改正，给予警告"
      "违反本法规定，设有食堂的单位未制定或者未实施防止食品浪费措施的，由县级以上地方人民政府指定的部门责令改正，给予警告。")
    (prerequisites := ["违反本法规定", "未制定或者未实施防止食品浪费措施"])

@[legal_model] def platformNotice : LegalModel (List OrderClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 10) "1"
    "餐饮外卖平台应当以显著方式提示消费者适量点餐。").literalModel
    "平台须显著提示适量点餐。"
    "定位第10条第1款，适用条件由本模块另行求值。" [.platformNotice]

@[legal_model] def platformNoticeMap : LegalModel.EnumerationMapping platformNotice :=
  platformNotice.mapSingle "餐饮外卖平台应当以显著方式提示消费者适量点餐。"

@[norm_projection] def platformNoticeProjection : LegalModel.EnumerationProjection platformNotice :=
  platformNoticeMap.statement .duty "餐饮外卖平台"
    (decode := platformNoticeMap.decodeExact "以显著方式提示消费者适量点餐"
      "餐饮外卖平台应当以显著方式提示消费者适量点餐。")

@[legal_model] def menuDetails : LegalModel (List OrderClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 10) "1"
    "餐饮服务经营者通过餐饮外卖平台提供服务的，应当在平台页面上向消费者提供食品分量、规格或者建议消费人数等信息。").literalModel
    "通过平台提供服务的餐饮经营者须提供页面信息。"
    "定位第10条第1款，适用条件由本模块另行求值。" [.menuDetails]

@[legal_model] def menuDetailsMap : LegalModel.EnumerationMapping menuDetails :=
  menuDetails.mapSingle "餐饮服务经营者通过餐饮外卖平台提供服务的，应当在平台页面上向消费者提供食品分量、规格或者建议消费人数等信息。"

@[norm_projection] def menuDetailsProjection : LegalModel.EnumerationProjection menuDetails :=
  menuDetailsMap.statement .duty "餐饮服务经营者"
    (decode := menuDetailsMap.decodeExact "在平台页面上向消费者提供食品分量、规格或者建议消费人数等信息"
      "餐饮服务经营者通过餐饮外卖平台提供服务的，应当在平台页面上向消费者提供食品分量、规格或者建议消费人数等信息。")
    (prerequisites := ["通过餐饮外卖平台提供服务的"])

@[legal_model] def missingReminder : LegalModel (List OrderClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 28) "1"
    "违反本法规定，餐饮服务经营者未主动对消费者进行防止食品浪费提示提醒的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告。").literalModel
    "未主动提示提醒的餐饮经营者须改正并受警告。"
    "定位第28条第1款，适用条件由本模块另行求值。" [.missingReminder]

@[legal_model] def missingReminderMap : LegalModel.EnumerationMapping missingReminder :=
  missingReminder.mapSingle "违反本法规定，餐饮服务经营者未主动对消费者进行防止食品浪费提示提醒的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告。"

@[norm_projection] def missingReminderProjection : LegalModel.EnumerationProjection missingReminder :=
  missingReminderMap.statement .penalty "餐饮服务经营者"
    (decode := missingReminderMap.decodeExact "未主动对消费者进行防止食品浪费提示提醒的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告"
      "违反本法规定，餐饮服务经营者未主动对消费者进行防止食品浪费提示提醒的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告。")
    (prerequisites := ["违反本法规定", "未主动对消费者进行防止食品浪费提示提醒"])

@[legal_model] def excessOrder : LegalModel (List OrderClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 28) "2"
    "违反本法规定，餐饮服务经营者诱导、误导消费者超量点餐造成明显浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告；拒不改正的，处一千元以上一万元以下罚款。").literalModel
    "诱导或误导超量点餐造成明显浪费须改正并受警告，拒改处罚款。"
    "定位第28条第2款，适用条件由本模块另行求值。" [.excessOrder]

@[legal_model] def excessOrderMap : LegalModel.EnumerationMapping excessOrder :=
  excessOrder.mapSingle "违反本法规定，餐饮服务经营者诱导、误导消费者超量点餐造成明显浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告；拒不改正的，处一千元以上一万元以下罚款。"

@[norm_projection] def excessOrderProjection : LegalModel.EnumerationProjection excessOrder :=
  excessOrderMap.statement .penalty "餐饮服务经营者"
    (decode := excessOrderMap.decodeExact "诱导、误导消费者超量点餐造成明显浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告；拒不改正的，处一千元以上一万元以下罚款"
      "违反本法规定，餐饮服务经营者诱导、误导消费者超量点餐造成明显浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，给予警告；拒不改正的，处一千元以上一万元以下罚款。")
    (prerequisites := ["违反本法规定", "诱导、误导消费者超量点餐造成明显浪费"])
    (proceduralTiming := some "拒不改正时")
    (quantityConstraint := some "一千元以上一万元以下罚款")

@[legal_model] def seriousWaste : LegalModel (List OrderClause) :=
  art28p3.literalModel
    "生产经营中造成严重浪费须改正，拒改处罚款。"
    "定位第28条第3款，适用条件由本模块另行求值。" [.seriousWaste]

@[legal_model] def seriousWasteMap : LegalModel.EnumerationMapping seriousWaste :=
  seriousWaste.mapSingle "违反本法规定，食品生产经营者在食品生产经营过程中造成严重食品浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，拒不改正的，处五千元以上五万元以下罚款。"

@[norm_projection] def seriousWasteProjection : LegalModel.EnumerationProjection seriousWaste :=
  seriousWasteMap.statement .penalty "食品生产经营者"
    (decode := seriousWasteMap.decodeExact "在食品生产经营过程中造成严重食品浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，拒不改正的，处五千元以上五万元以下罚款"
      "违反本法规定，食品生产经营者在食品生产经营过程中造成严重食品浪费的，由县级以上地方人民政府市场监督管理部门或者县级以上地方人民政府指定的部门责令改正，拒不改正的，处五千元以上五万元以下罚款。")
    (prerequisites := ["违反本法规定", "在食品生产经营过程中造成严重食品浪费"])
    (proceduralTiming := some "拒不改正时")
    (quantityConstraint := some "五千元以上五万元以下罚款")

/-- 同一被评价者可以兼有两种身份。信息项均指已在平台页面向消费者提供，
otherAdequate 保留“等”的开放范围。 -/
@[legal_model] structure Delivery where
  platform : FactStatus
  conspicuousPrompt : FactStatus
  restaurant : FactStatus
  viaPlatform : FactStatus
  portion : FactStatus
  specification : FactStatus
  diners : FactStatus
  otherAdequate : FactStatus

@[legal_model] def platformBreach : LegalModel (Delivery → FactStatus) :=
  platformNotice.reading.source.literalModel
    "平台欠缺显著的适量点餐提示时违反第一句。" "提示及显著性合并外核。"
    (fun d => d.platform.and d.conspicuousPrompt.not)

@[legal_model] def pageBreach : LegalModel (Delivery → FactStatus) :=
  menuDetails.reading.source.literalModel
    "通过平台服务的餐饮经营者未提供任何合格信息时违反第二句。"
    "按列举择一理解，其他信息是否足够另核。"
    (fun d => (d.restaurant.and d.viaPlatform).and
      (FactStatus.any [d.portion, d.specification, d.diners, d.otherAdequate]).not)

/-- 两种义务各有独立主体和履行方式，任一合格信息足以排除页面缺失。 -/
theorem delivery_criteria (d : Delivery) :
    (platformBreach.expected d = .established ↔
      d.platform = .established ∧ d.conspicuousPrompt = .negated) ∧
    (platformBreach.expected d = .negated ↔
      d.platform = .negated ∨ d.conspicuousPrompt = .established) ∧
    (pageBreach.expected d = .established ↔
      (d.restaurant = .established ∧ d.viaPlatform = .established) ∧
      d.portion = .negated ∧ d.specification = .negated ∧
      d.diners = .negated ∧ d.otherAdequate = .negated) ∧
    (pageBreach.expected d = .negated ↔
      (d.restaurant = .negated ∨ d.viaPlatform = .negated) ∨
      d.portion = .established ∨ d.specification = .established ∨
      d.diners = .established ∨ d.otherAdequate = .established) := by
  simp [platformBreach, pageBreach, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.any, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 两项资格均限定县级以上地方人民政府，针对同一拟执法部门。 -/
@[legal_model] structure ReminderCase where
  delivery : Delivery
  /-- 独立于页面信息另行查明的主动防浪费提醒，不从平台提示推定。 -/
  activeReminder : FactStatus
  marketRegulator : FactStatus
  designated : FactStatus

@[legal_model, legal_non_action] inductive ReminderReading where
  | separate
  | includePage
  deriving DecidableEq, Repr

attribute [legal_auxiliary "研究假设，单独评价主动提醒，并非法条列举项"] ReminderReading.separate
attribute [legal_auxiliary "研究假设，将页面信息纳入线上提醒，并非法条列举项"] ReminderReading.includePage

/-- 结果为责令改正并警告，两项同进同出。 -/
@[legal_model] def reminderOrder : LegalModel (ReminderReading → ReminderCase → FactStatus) :=
  missingReminder.reading.source.literalModel
    "仅对餐饮服务经营者评价未主动提醒，比较页面遗漏是否也构成提醒欠缺。"
    "两种假设均待复核，本款不产生罚款档。"
    (fun reading c =>
      let omission := c.delivery.restaurant.and c.activeReminder.not
      let breach := match reading with
        | .separate => omission
        | .includePage => omission.or (pageBreach.expected c.delivery)
      breach.and (c.marketRegulator.or c.designated))
    (methods := [.literal, .systematic])
    (externalFacts := ["同一经营者的主动防浪费提醒、页面信息及拟执法部门的两种资格均须另核。"])
    (supporting := [.related menuDetails.reading.source "第10条第二句限定页面义务的主体和场景。"])

@[legal_model] def separateReminder : Interpretation.Candidate ReminderCase where
  id := "food-waste-reminder-separate"
  provisionId := "cn_04_074:2021-04-29:28.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国反食品浪费法》第28条第1款"
             scopeNote := "主动提醒独立判断，页面信息欠缺不当然触发警告。" }
  status := .unverified
  applies := fun c => c.delivery.restaurant = .established
  holds := fun c => reminderOrder.expected .separate c = .established

@[legal_model] def integratedReminder : Interpretation.Candidate ReminderCase where
  id := "food-waste-reminder-integrated"
  provisionId := "cn_04_074:2021-04-29:28.1"
  methods := [.systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国反食品浪费法》第10条、第28条第1款"
             scopeNote := "假定页面信息也是线上主动提醒的必要内容。" }
  status := .unverified
  applies := fun c => c.delivery.restaurant = .established
  holds := fun c => reminderOrder.expected .includePage c = .established

/-- 将三态计算对应到候选解释。holds 只表示已证成，未证成时须回查原三态。 -/
@[legal_model] def reminderCandidate :
    LegalModel (ReminderReading → Interpretation.Candidate ReminderCase) :=
  missingReminder.reading.source.literalModel
    "两种读法均以经营者为对象，分歧在页面信息是否属于线上主动提醒的必要内容。"
    "仅比较第28条第1款，未确认任何一种读法获采纳。"
    (fun r => match r with
      | .separate => separateReminder
      | .includePage => integratedReminder)
    (methods := [.literal, .systematic])
    (supporting := [.related menuDetails.reading.source "第10条第二句规定线上经营者的页面义务。"])

theorem reminder_disagreement :
    Interpretation.DisagreeOn (fun c => separateReminder.applies c ∧ integratedReminder.applies c)
      separateReminder.holds integratedReminder.holds ∧
    separateReminder.isCurrent = false ∧ integratedReminder.isCurrent = false := by
  refine ⟨⟨⟨⟨.negated, .undetermined, .established, .established,
    .negated, .negated, .negated, .negated⟩, .established, .established, .negated⟩,
    ⟨rfl, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩, rfl, rfl⟩
  intro h
  change FactStatus.negated = .established at h
  contradiction

/-- 即使市场监管资格待查，指定资格成立也足够。未兼营餐饮的平台不受两种读法影响。 -/
theorem reminder_routes (c : ReminderCase) :
    let authority := c.marketRegulator.or c.designated
    let missed := c.delivery.restaurant.and c.activeReminder.not
    reminderOrder.expected .separate c = missed.and authority ∧
    reminderOrder.expected .includePage c =
      (missed.or (pageBreach.expected c.delivery)).and authority ∧
    (c.delivery.restaurant = .negated → ∀ r, reminderOrder.expected r c = .negated) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h r
  cases r <;> simp [reminderOrder, pageBreach, LawSource.SourceText.literalModel,
    LegalModel.literal, h, FactStatus.negated_and, FactStatus.negated_or]

/-- 第28条第2款，因果项指该超量点餐造成的浪费，明显性另核。 -/
@[legal_model] structure ExcessCase where
  restaurant : FactStatus
  induced : FactStatus
  misled : FactStatus
  excessiveOrder : FactStatus
  causedWaste : FactStatus
  obvious : FactStatus
  marketRegulator : FactStatus
  designated : FactStatus
  refused : FactStatus

/-- 依次输出改正并警告、须罚款、拟罚数额可用。 -/
@[legal_model] def excessResponse :
    LegalModel (ExcessCase → Nat → FactStatus × FactStatus × FactStatus) :=
  excessOrder.reading.source.literalModel
    "餐饮经营者诱导或误导超量点餐造成明显浪费，主管部门责令改正并警告，拒改才罚。"
    "仅检验本款通常罚款，金额为分。"
    (fun c proposedFen =>
      let action := FactStatus.all [c.restaurant, c.induced.or c.misled, c.excessiveOrder,
        c.causedWaste, c.obvious, c.marketRegulator.or c.designated]
      let fine := action.and c.refused
      (action, fine, fine.and (.ofBool (accepts (.band false 1000 10000) proposedFen))))
    (externalFacts := ["同一经营者、该诱导或误导与超量点餐的联系、浪费因果及明显性、县级以上地方人民政府市场监管或指定资格、拒改。"])

/-- 任一路径成立即可，两个路径均否定才否定对应的选择要件。 -/
theorem excess_action (c : ExcessCase) (proposedFen : Nat) :
    let act := (excessResponse.expected c proposedFen).1
    (act = .established ↔ c.restaurant = .established ∧
      (c.induced = .established ∨ c.misled = .established) ∧ c.excessiveOrder = .established ∧
      c.causedWaste = .established ∧ c.obvious = .established ∧
      (c.marketRegulator = .established ∨ c.designated = .established)) ∧
    (act = .negated ↔ c.restaurant = .negated ∨
      (c.induced = .negated ∧ c.misled = .negated) ∨ c.excessiveOrder = .negated ∨
      c.causedWaste = .negated ∨ c.obvious = .negated ∨
      (c.marketRegulator = .negated ∧ c.designated = .negated)) := by
  simp [excessResponse, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 以分计价的强制罚款在闭区间内保留事实状态，越界则排除该金额。 -/
@[legal_auxiliary "共享金额闭区间与三态合取的换算，不判断任何具体法律的适用"]
private theorem required_band_status (status : FactStatus) (lo hi n : Nat) :
    status.and (.ofBool (accepts (.band false lo hi) n)) =
      if max 1 (lo * 100) ≤ n ∧ n ≤ hi * 100 then status else .negated := by
  split
  · rename_i h
    rw [(accepts_band false lo hi n).mpr (.inr h)]
    exact FactStatus.and_established _
  · rename_i h
    have hno : accepts (.band false lo hi) n = false := by
      simp [Bool.eq_false_iff, accepts_band, h]
    rw [hno]
    exact FactStatus.and_negated _

/-- 对所有分值，越界直接否定金额方案，界内保留处罚条件的三态。 -/
theorem excess_range (c : ExcessCase) (proposedFen : Nat) :
    let out := excessResponse.expected c proposedFen
    out.2.1 = out.1.and c.refused ∧
    out.2.2 = if 100000 ≤ proposedFen ∧ proposedFen ≤ 1000000 then out.2.1 else .negated := by
  refine ⟨rfl, ?_⟩
  exact required_band_status _ 1000 10000 proposedFen

/-- 公开首项完整保留改正条件的三态；肯定状态由各法定要件独立刻画。 -/
theorem production_first (c : ProductionFacts) (proposedFen : Nat) :
    (sanctions.expected c proposedFen).1 = correction c ∧
    ((sanctions.expected c proposedFen).1 = .established ↔
      (c.operator = .established ∧ c.causedWasteInProcess = .established ∧
        c.serious = .established) ∧
      (c.marketRegulator = .established ∨ c.designated = .established)) := by
  exact ⟨rfl, correction_iff c⟩

/-- 第三款没有警告分量。严重浪费与拒改分别控制改正和罚款。 -/
theorem production_status (c : ProductionFacts) (proposedFen : Nat) :
    let out := sanctions.expected c proposedFen
    (out.1 = .negated ↔ (c.operator = .negated ∨ c.causedWasteInProcess = .negated ∨
      c.serious = .negated) ∨ (c.marketRegulator = .negated ∧ c.designated = .negated)) ∧
    out.2.1 = out.1.and c.refusal ∧
    out.2.2 = if 500000 ≤ proposedFen ∧ proposedFen ≤ 5000000 then out.2.1 else .negated := by
  refine ⟨?_, rfl, ?_⟩
  · simp [sanctions, production, correction, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff]
  exact required_band_status _ 5000 50000 proposedFen

/-- 已主动提醒且主管部门资格成立时，两种口径的差别完全由页面义务决定。 -/
theorem page_effect (c : ReminderCase) (ha : c.activeReminder = .established)
    (hq : c.marketRegulator = .established ∨ c.designated = .established) :
    reminderOrder.expected .separate c = .negated ∧
    reminderOrder.expected .includePage c = pageBreach.expected c.delivery := by
  have auth := (FactStatus.or_eq_established_iff _ _).mpr hq
  obtain ⟨hs, hi, _⟩ := reminder_routes c
  rw [hs, hi, ha, auth]
  simp [FactStatus.not, FactStatus.and_negated, FactStatus.negated_or, FactStatus.and_established]

example (c : ReminderCase) (r : ReminderReading) :
    (reminderCandidate.expected r).holds c ↔ reminderOrder.expected r c = .established := by
  cases r <;> rfl

/-- 单纯平台未显著提示，不能借商户页面义务对其发出本款警告。 -/
example :
    let d : Delivery := ⟨.established, .negated, .negated, .established,
      .negated, .negated, .negated, .negated⟩
    let c : ReminderCase := ⟨d, .negated, .established, .negated⟩
    platformBreach.expected d = .established ∧ pageBreach.expected d = .negated ∧
    reminderOrder.expected .includePage c = .negated := by decide

/-- 只给建议人数、尚待认定其他信息和已确认缺失三者不同。 -/
example :
    let d : Delivery := ⟨.negated, .undetermined, .established, .established,
      .negated, .negated, .negated, .undetermined⟩
    let c : ReminderCase := ⟨d, .established, .undetermined, .established⟩
    reminderOrder.expected .includePage c = .undetermined ∧
    reminderOrder.expected .includePage
      { c with delivery := { d with diners := .established } } = .negated ∧
    reminderOrder.expected .includePage
      { c with delivery := { d with otherAdequate := .negated } } = .established ∧
    reminderOrder.expected .separate { c with activeReminder := .negated } = .established := by
  decide

/-- 页面合格不代替主动提醒。已查明没有提醒时，执法资格仍可能待定。 -/
example :
    let d : Delivery := ⟨.negated, .undetermined, .established, .established,
      .established, .negated, .negated, .negated⟩
    let c : ReminderCase := ⟨d, .undetermined, .established, .negated⟩
    ∀ r, reminderOrder.expected r c = .undetermined ∧
      reminderOrder.expected r { c with activeReminder := .negated } = .established ∧
      reminderOrder.expected r { c with activeReminder := .negated, marketRegulator := .undetermined } = .undetermined ∧
      reminderOrder.expected r { c with activeReminder := .negated, marketRegulator := .negated } = .negated := by
  intro d c r
  cases r <;> decide

/-- 仅误导、仅有指定资格。拒改未定时仍警告，缺乏因果时连警告也不触发。 -/
example :
    let c : ExcessCase := ⟨.established, .negated, .established, .established,
      .established, .established, .negated, .established, .undetermined⟩
    excessResponse.expected c 100000 = (.established, .undetermined, .undetermined) ∧
    excessResponse.expected c 99999 = (.established, .undetermined, .negated) ∧
    excessResponse.expected { c with causedWaste := .negated } 100000 =
      (.negated, .negated, .negated) ∧
    excessResponse.expected { c with refused := .negated } 100000 =
      (.established, .negated, .negated) ∧
    [0, 1, 99999, 100000, 100001, 999999, 1000000, 1000001].map
      (fun n => (excessResponse.expected { c with refused := .established } n).2.2) =
      [.negated, .negated, .negated, .established, .established, .established, .established, .negated] := by
  decide

end CnLaw.Semantics.FoodWaste
