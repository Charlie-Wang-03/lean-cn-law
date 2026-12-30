import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.PeoplePolice.Powers

/-!
# 人民警察在非工作时间遇险情，又收到越权指令时应如何处理？

《中华人民共和国人民警察法》第19条、第33条，2012-10-26修正，修改决定自2013-01-01施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201301/t20130101_1162187.html

对同一名人民警察，遇到的紧急情况是否在其职责内，与收到的指令是否越出法定职责
分别取证。能够拒绝某项指令，不消灭本来就应履行的职责。
-/

namespace CnLaw.Semantics.PeoplePolice.DutyScope
open CnLaw CnLaw.Organization FactStatus

/-- 同次核查。身份、紧急情况、指令及拒绝行为各自取证。证据欠缺或抵触记未定。 -/
@[legal_model] structure Facts where
  police : FactStatus
  offHours : FactStatus
  /-- 所遇险情是否在这名警察的职责范围内。 -/
  withinDuties : FactStatus
  encounteredEmergency : FactStatus
  /-- 已收到本条意义上的指令。普通请求是否构成指令须另核。 -/
  receivedInstruction : FactStatus
  /-- 该指令内容是否超越法律、法规规定的人民警察职责范围。 -/
  exceedsLegalDuties : FactStatus
  refused : FactStatus

/-- 复用既有履职判断。版别按修正日定位，施行时间另列。 -/
@[legal_model] def emergency : LegalModel (Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_023", "2012-10-26"⟩ (.ordinary 19) "1"
      "人民警察在非工作时间，遇有其职责范围内的紧急情况，应当履行职责。")
    "在非工作时间遇有职责范围内的紧急情况，人民警察仍应当履行职责。"
    "只核本条特别义务是否发生，不判断工作时间的义务、具体措施或实际履职。"
    (fun f => Powers.offDuty.expected f.police f.offHours f.withinDuties f.encounteredEmergency)
    (assumptions := ["仅对已确认的人民警察作肯定或否定判断。"])
    (externalFacts := ["人民警察身份、是否在非工作时间、是否属本人职责范围、是否遇有紧急情况。"])

/-- 第33条的指令不以查明发令者系上级为条件。第二项仅表示报告要求是否触发。 -/
@[legal_model] def instruction : LegalModel (Facts → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_023", "2012-10-26"⟩ (.ordinary 33) "1"
      "人民警察对超越法律、法规规定的人民警察职责范围的指令，有权拒绝执行，并同时向上级机关报告。")
    "对越出法律、法规所定职责范围的指令有权拒绝执行。行使拒绝权时同时向上级机关报告。"
    "上级机关是报告对象。拒绝权不产生拒绝义务。不判断指令的一般执行要求、报告实际履行或责任归属。"
    (fun f =>
      if f.police = established ∧ f.receivedInstruction = established then
        (f.exceedsLegalDuties, f.exceedsLegalDuties.and f.refused)
      else (undetermined, undetermined))
    (assumptions := ["仅对已确认收到该指令的人民警察判断。本条的同时报告按实际行使拒绝权时触发理解。"])
    (externalFacts := ["人民警察身份、是否收到本条意义上的指令、指令是否超越法律法规规定的人民警察职责范围、是否实际拒绝执行该指令。"])

/-- 三项依次是非工作时间履职义务、拒绝权和同时报告要求。 -/
@[legal_model] def assessment : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal emergency.reading.source
    "分别判断履职义务、拒绝权与同时报告要求，三者可以并存。"
    "同一名警察面对的险情和指令分别核实，不推定二者要求同一行为。"
    (fun f =>
      let response := instruction.expected f
      (emergency.expected f, response.1, response.2))
    (methods := [.literal, .systematic])
    (supporting := [instruction.asRelatedSupport "指令是否越权，独立于紧急情况是否在本人职责范围内。"])
    (assumptions := emergency.reading.assumptions ++ instruction.reading.assumptions)
    (externalFacts := emergency.reading.externalFacts ++ instruction.reading.externalFacts)

/-! ## 把固定版本的条文与抽取记录对应起来 -/

/-- 条文中各项限定与法律效果的语义位置。 -/
@[legal_model, legal_non_action] inductive Element where
  | officer
  | offHours
  | emergencyInScope
  | duty
  | instructionBeyondScope
  | refusalRight
  | simultaneousReport
  deriving DecidableEq, Repr

@[legal_model] def emergencyElements : LegalModel (List Element) :=
  emergency.withExpected [.officer, .offHours, .emergencyInScope, .duty]

@[legal_model] def emergencyTerms : LegalModel.EnumerationMapping emergencyElements :=
  emergencyElements.mapAtoms [
    ("人民警察", .officer), ("在非工作时间", .offHours),
    ("遇有其职责范围内的紧急情况", .emergencyInScope), ("应当履行职责", .duty)]

/-- 第19条的主体、两个条件和义务类型分别核对，事项字段只存履职内容。 -/
@[norm_projection] def emergencyProjection : LegalModel.EnumerationProjection emergencyElements :=
  emergencyTerms.statement .duty "人民警察"
    (prerequisites := ["在非工作时间", "遇有其职责范围内的紧急情况"])
    (decode := fun text => emergencyTerms.decodeChain
      ["人民警察", "在非工作时间", "遇有其职责范围内的紧急情况"]
      ("人民警察在非工作时间遇有其职责范围内的紧急情况应当" ++ text))
    (wrongActors := ["公安机关的人民警察"])
    (variants := [(fun t => t.replace "履行" "拒绝履行", none),
                  (fun t => t.replace "履行职责" "履行职务", none)])

@[legal_model] def instructionElements : LegalModel (List Element) :=
  instruction.withExpected [.officer, .instructionBeyondScope, .refusalRight, .simultaneousReport]

@[legal_model] def instructionTerms : LegalModel.EnumerationMapping instructionElements :=
  instructionElements.mapEntries [
    ("人民警察对超越法律、法规规定的人民警察职责范围的指令", [.officer, .instructionBeyondScope]),
    ("有权拒绝执行", [.refusalRight]), ("并同时向上级机关报告", [.simultaneousReport])]

/-- 第33条抽取为一项权利，事项含报告分句。实际拒绝这一解释前提不写入抽取条件。 -/
@[norm_projection] def instructionProjection : LegalModel.EnumerationProjection instructionElements :=
  instructionTerms.statement .right "人民警察"
    (prerequisites := ["指令超越法律、法规规定的人民警察职责范围"])
    (decode := instructionTerms.decodeSplit "，" "人民警察")
    (wrongActors := ["上级机关"])
    (wrongStatements := [
      "对超越法律、法规规定的人民警察职责范围的指令，有权拒绝执行",
      "对超越法律、法规规定的人民警察职责范围的指令，并同时向上级机关报告"])
    (variants := [(fun t => t.replace "有权" "应当", none),
                  (fun t => t.replace "同时" "事后", none),
                  (fun t => t.replace "上级机关" "发令者", none)])

-- 核对各词组的具体含义，避免互换拒绝权和报告分句。
example : instructionTerms.decode "有权拒绝执行" = some [.refusalRight] ∧
    instructionTerms.decode "并同时向上级机关报告" = some [.simultaneousReport] ∧
    instructionTerms.decode "应当拒绝执行" = none := by decide

example : emergencyTerms.decode "在非工作时间" = some [.offHours] ∧
    emergencyTerms.decode "遇有其职责范围内的紧急情况" = some [.emergencyInScope] ∧
    emergencyTerms.decode "应当履行职责" = some [.duty] := by decide

/-! ## 哪些事实改变实际输出 -/

/-- 仅对确认具有人民警察身份者作判断。身份成立后，排除任一情境要件即排除第19条的特别义务。 -/
theorem emergency_status (f : Facts) :
    ((assessment.expected f).1 = established ↔
      f.police = established ∧ f.offHours = established ∧
      f.withinDuties = established ∧ f.encounteredEmergency = established) ∧
    ((assessment.expected f).1 = negated ↔
      f.police = established ∧
      (f.offHours = negated ∨ f.withinDuties = negated ∨ f.encounteredEmergency = negated)) ∧
    ((assessment.expected f).1 = undetermined ↔
      f.police ≠ established ∨
      (f.offHours ≠ negated ∧ f.withinDuties ≠ negated ∧ f.encounteredEmergency ≠ negated ∧
        (f.offHours = undetermined ∨ f.withinDuties = undetermined ∨
         f.encounteredEmergency = undetermined))) := by
  refine ⟨Powers.emergency_iff _ _ _ _, ?_⟩
  simp only [assessment, emergency, LegalModel.literal, Powers.offDuty]
  split <;> simp_all [and_eq_negated_iff, and_eq_undetermined_iff] <;> grind

/-- 拒绝权取决于指令本身。是否已经拒绝不改变该权利。 -/
theorem refusal_status (f : Facts) :
    ((assessment.expected f).2.1 = established ↔
      f.police = established ∧ f.receivedInstruction = established ∧
      f.exceedsLegalDuties = established) ∧
    ((assessment.expected f).2.1 = negated ↔
      f.police = established ∧ f.receivedInstruction = established ∧
      f.exceedsLegalDuties = negated) ∧
    ((assessment.expected f).2.1 = undetermined ↔
      f.police ≠ established ∨ f.receivedInstruction ≠ established ∨
      f.exceedsLegalDuties = undetermined) := by
  simp only [assessment, instruction, LegalModel.literal]
  split <;> grind

/-- 已确认人民警察收到指令后，明确未拒绝即可排除此项报告要求，即使越权仍待查。 -/
theorem report_status (f : Facts) :
    ((assessment.expected f).2.2 = established ↔
      f.police = established ∧ f.receivedInstruction = established ∧
      f.exceedsLegalDuties = established ∧ f.refused = established) ∧
    ((assessment.expected f).2.2 = negated ↔
      f.police = established ∧ f.receivedInstruction = established ∧
      (f.exceedsLegalDuties = negated ∨ f.refused = negated)) ∧
    ((assessment.expected f).2.2 = undetermined ↔
      f.police ≠ established ∨ f.receivedInstruction ≠ established ∨
      (f.exceedsLegalDuties ≠ negated ∧ f.refused ≠ negated ∧
        (f.exceedsLegalDuties = undetermined ∨ f.refused = undetermined))) := by
  simp only [assessment, instruction, LegalModel.literal]
  split <;> simp only [and_eq_established_iff, and_eq_negated_iff, and_eq_undetermined_iff] <;> grind

/-- 只有确认属于上级决定或命令时才进入原合并判断。
此时后两项与第33条的独立判断一致。第一项只表示原模型中第32条的通常执行要求。 -/
theorem superior_order_agreement (f : Facts) (fromSuperior : FactStatus) :
    Powers.order.expected (f.police.and (f.receivedInstruction.and fromSuperior))
      f.exceedsLegalDuties f.refused =
    if fromSuperior = established then
      ((if f.police = established ∧ f.receivedInstruction = established
        then f.exceedsLegalDuties.not else undetermined), (assessment.expected f).2)
    else (undetermined, undetermined, undetermined) := by
  simp only [Powers.order, assessment, instruction, LegalModel.literal, and_eq_established_iff]
  grind

/-- 非工作时间遇紧急情况且已收到指令时，两个职责范围事实可各自取任一三态。 -/
theorem independent_scopes (withinDuties excess refused : FactStatus) :
    assessment.expected ⟨established, established, withinDuties, established,
      established, excess, refused⟩ = (withinDuties, excess, excess.and refused) := by
  cases withinDuties <;> rfl

-- 险情属于本人职责。另一个指令要求实施越权行为，拒绝该指令仍须履行独立职责。
example : assessment.expected ⟨established, established, established, established,
    established, established, established⟩ = (established, established, established) := by decide

-- 只改变实际拒绝的事实，拒绝权并不消失。
example : assessment.expected ⟨established, established, established, established,
    established, established, negated⟩ = (established, established, negated) := by decide

-- 险情不属本人职责。指令越权未明且明确未拒绝，只有拒绝权一项留待查明。
example : assessment.expected ⟨established, established, negated, established,
    established, undetermined, negated⟩ = (negated, undetermined, negated) := by decide

-- 收到的指令并非上级决定或命令。已确认越权，拒绝事实仍待查。
example : assessment.expected ⟨established, established, undetermined, established,
    established, established, undetermined⟩ = (undetermined, established, undetermined) ∧
    Powers.order.expected negated established undetermined =
      (undetermined, undetermined, undetermined) := by decide

-- 收到指令一事尚未查清，不影响已成立的紧急履职义务。
example : assessment.expected ⟨established, established, established, established,
    undetermined, negated, negated⟩ = (established, undetermined, undetermined) := by decide

/-- 规则、对照词表及合并判断沿用同一修正版本的两个不同条文。 -/
theorem duty_sources :
    emergency.reading.source =
      ⟨⟨.registered "cn_04_023", "2012-10-26", 19, "1"⟩,
        "人民警察在非工作时间，遇有其职责范围内的紧急情况，应当履行职责。"⟩ ∧
    instruction.reading.source =
      ⟨⟨.registered "cn_04_023", "2012-10-26", 33, "1"⟩,
        "人民警察对超越法律、法规规定的人民警察职责范围的指令，有权拒绝执行，并同时向上级机关报告。"⟩ ∧
    emergencyElements.reading.source = emergency.reading.source ∧
    instructionElements.reading.source = instruction.reading.source ∧
    assessment.reading.source = emergency.reading.source ∧
    assessment.reading.supporting.map (·.source) = [instruction.reading.source] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.PeoplePolice.DutyScope
