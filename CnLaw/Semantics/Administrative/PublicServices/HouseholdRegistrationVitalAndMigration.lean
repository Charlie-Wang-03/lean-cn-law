import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国户口登记条例》第 7 至 14 条：出生、死亡与迁移登记

- **法源身份**：`cn_04_001`（《中华人民共和国户口登记条例》）
- **版别与施行日期**：`1958-01-09`
- **已建模条款**：第 7 条（出生与弃婴登记）、第 8 条（死亡注销、暂住地死亡通知与意外或死因不明立即报告）、第 9 条（出生后申报前死亡双登记）、第 10 条（一般迁出、农村迁城市证明、迁往边防批准）、第 11 条（应征入伍注销且不发迁移证件）、第 12 条（逮捕机关同时通知注销）、第 13 条（迁入期限及无迁移证件三类替代凭证）、第 14 条（假释缓刑管制及剥夺政治权利人员迁移转报批准与到达后立即申报迁入）。
- **计量口径**：原文“一个月以内”一律采用 `CnLaw.TimePeriod.Ymd.addMonthsClamped?` 精确自然月运算；原文“三日以内”“十日以内”按到达日非递减区间精确比较，日期无效、倒置或缺失时保持未决。
-/

namespace CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "公历自然月期限判断：起止日期均合法且不倒置时按 `addMonthsClamped?` 核对是否未超过 n 个月。"]
private def withinCalendarMonths (months : Nat) (start? end? : Option Ymd) : FactStatus :=
  match start?, end? with
  | some s, some e =>
    if s.valid && e.valid && s.le e then
      match s.addMonthsClamped? months with
      | some deadline => FactStatus.ofBool (e.le deadline)
      | none => .undetermined
    else .undetermined
  | _, _ => .undetermined

/-! ## 第 7 条：出生登记（普通婴儿与弃婴） -/

@[legal_model, legal_non_action] inductive BirthCase where
  | ordinaryNewborn
  | foundling
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "婴儿是否属弃婴尚未核定的输入状态。"] BirthCase.unknown

@[legal_model, legal_non_action] inductive BirthDeclarant where
  | householdHead
  | relative
  | caretaker
  | neighbor
  | adopter
  | foundlingInstitution
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于第 7 条列举申报主体的范围外标记。"] BirthDeclarant.other
attribute [legal_auxiliary "出生申报主体尚未核定的输入状态。"] BirthDeclarant.unknown

/-- 第 7 条规则：输出 `(申报人符合该类出生登记法定主体, 普通婴儿出生后一个月以内申报)`。
弃婴不适用第 1 款“出生后一个月以内”硬性自然月窗口（第 2 款未设月限），第二分量对弃婴记 `.undetermined` 并由外部另核。 -/
@[legal_model] def birthRegistrationCheck (kind : BirthCase) (declarant : BirthDeclarant)
    (birthDate? reportDate? : Option Ymd) : FactStatus × FactStatus :=
  let declarantOk : FactStatus :=
    match kind, declarant with
    | .ordinaryNewborn, .householdHead | .ordinaryNewborn, .relative
    | .ordinaryNewborn, .caretaker | .ordinaryNewborn, .neighbor => .established
    | .ordinaryNewborn, .adopter | .ordinaryNewborn, .foundlingInstitution
    | .ordinaryNewborn, .other => .negated
    | .foundling, .adopter | .foundling, .foundlingInstitution => .established
    | .foundling, .householdHead | .foundling, .relative
    | .foundling, .caretaker | .foundling, .neighbor | .foundling, .other => .negated
    | _, .unknown | .unknown, _ => .undetermined
  let timely : FactStatus :=
    match kind with
    | .ordinaryNewborn => withinCalendarMonths 1 birthDate? reportDate?
    | .foundling | .unknown => .undetermined
  (declarantOk, timely)

@[legal_model] def art7BirthBinding :
    LegalModel (BirthCase → BirthDeclarant → Option Ymd → Option Ymd → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "1"
      "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。")
    "普通婴儿出生后一个月以内由户主、亲属、抚养人或邻居向婴儿常住地户口登记机关申报；弃婴由收养人或育婴机关向户口登记机关申报。"
    "自然月期限按 `addMonthsClamped? 1` 核验；弃婴条款未规定一个月期限，不将第 1 款期限强加于弃婴。"
    birthRegistrationCheck
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "2"
        "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。")
        "第 7 条第 2 款单独规定弃婴的法定申报人。"])
    (externalFacts := ["婴儿是否弃婴、申报人身份、出生日期与申报日期。"])

theorem art7_declarant_established (k : BirthCase) (d : BirthDeclarant) (b? r? : Option Ymd) :
    (birthRegistrationCheck k d b? r?).1 = .established ↔
      (k = .ordinaryNewborn ∧
        (d = .householdHead ∨ d = .relative ∨ d = .caretaker ∨ d = .neighbor)) ∨
      (k = .foundling ∧ (d = .adopter ∨ d = .foundlingInstitution)) := by
  unfold birthRegistrationCheck
  dsimp only
  cases k <;> cases d <;> decide

theorem art7_declarant_negated (k : BirthCase) (d : BirthDeclarant) (b? r? : Option Ymd) :
    (birthRegistrationCheck k d b? r?).1 = .negated ↔
      (k = .ordinaryNewborn ∧
        (d = .adopter ∨ d = .foundlingInstitution ∨ d = .other)) ∨
      (k = .foundling ∧
        (d = .householdHead ∨ d = .relative ∨ d = .caretaker ∨ d = .neighbor ∨ d = .other)) := by
  unfold birthRegistrationCheck
  dsimp only
  cases k <;> cases d <;> decide

theorem art7_timely_ordinary (d : BirthDeclarant) (b r : Ymd) :
    ((birthRegistrationCheck .ordinaryNewborn d (some b) (some r)).2 = .established ↔
      b.valid = true ∧ r.valid = true ∧ b.le r = true ∧
      ∃ dl, b.addMonthsClamped? 1 = some dl ∧ r.le dl = true) ∧
    ((birthRegistrationCheck .ordinaryNewborn d (some b) (some r)).2 = .negated ↔
      b.valid = true ∧ r.valid = true ∧ b.le r = true ∧
      ∃ dl, b.addMonthsClamped? 1 = some dl ∧ r.le dl = false) := by
  unfold birthRegistrationCheck withinCalendarMonths
  dsimp only
  cases hbv : b.valid <;> cases hrv : r.valid <;> cases hle : b.le r <;>
    cases hdl : b.addMonthsClamped? 1 with
    | none => simp [*]
    | some dl =>
      cases hrl : r.le dl <;> simp [*, FactStatus.ofBool]

theorem art7_month_boundary_examples :
    (birthRegistrationCheck .ordinaryNewborn .householdHead
      (some ⟨1958, 1, 31⟩) (some ⟨1958, 2, 28⟩)) = (.established, .established) ∧
    (birthRegistrationCheck .ordinaryNewborn .householdHead
      (some ⟨1958, 1, 31⟩) (some ⟨1958, 3, 1⟩)) = (.established, .negated) ∧
    (birthRegistrationCheck .foundling .adopter
      (some ⟨1958, 1, 31⟩) (some ⟨1958, 3, 1⟩)) = (.established, .undetermined) ∧
    (birthRegistrationCheck .ordinaryNewborn .adopter
      (some ⟨1958, 1, 10⟩) (some ⟨1958, 1, 20⟩)) = (.negated, .established) := by
  decide

@[legal_model] def art7p1CaseModel : LegalModel (List BirthCase) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "1"
    "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。").literalModel
    "第 7 条第 1 款适用对象为一般新生婴儿。" "仅用于类型构造子映射。" [.ordinaryNewborn]

@[legal_model] def art7p1CaseMap : LegalModel.EnumerationMapping art7p1CaseModel :=
  art7p1CaseModel.mapSingleExplicit "婴儿出生后" [.ordinaryNewborn]

@[legal_model] def art7p2CaseModel : LegalModel (List BirthCase) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "2"
    "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。").literalModel
    "第 7 条第 2 款适用对象为弃婴。" "仅用于类型构造子映射。" [.foundling]

@[legal_model] def art7p2CaseMap : LegalModel.EnumerationMapping art7p2CaseModel :=
  art7p2CaseModel.mapSingleExplicit "弃婴" [.foundling]

@[legal_model] def art7p1DeclarantModel : LegalModel (List BirthDeclarant) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "1"
    "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。").literalModel
    "第 7 条第 1 款明列四类出生申报人。" "仅用于申报人枚举核对。"
    [.householdHead, .relative, .caretaker, .neighbor]

@[legal_model] def art7p1DeclarantMap : LegalModel.EnumerationMapping art7p1DeclarantModel :=
  art7p1DeclarantModel.mapAtoms [
    ("户主", .householdHead),
    ("亲属", .relative),
    ("抚养人", .caretaker),
    ("邻居", .neighbor)]

@[legal_model] def art7p2DeclarantModel : LegalModel (List BirthDeclarant) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "2"
    "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。").literalModel
    "第 7 条第 2 款明列两类弃婴申报人。" "仅用于申报人枚举核对。"
    [.adopter, .foundlingInstitution]

@[legal_model] def art7p2DeclarantMap : LegalModel.EnumerationMapping art7p2DeclarantModel :=
  art7p2DeclarantModel.mapAtoms [
    ("收养人", .adopter),
    ("育婴机关", .foundlingInstitution)]

/-! ## 第 8 条：死亡登记注销、暂住地通知与意外/死因不明立即报告 -/

@[legal_model, legal_non_action] inductive DeathArea where
  | urban
  | rural
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "死亡登记地域（城市/农村）尚未核定的输入状态。"] DeathArea.unknown

@[legal_model, legal_non_action] inductive DeathCause where
  | accidental
  | unknownCause
  | normalKnown
  | unverified
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定属非意外且死因明确的范围外状态。"] DeathCause.normalKnown
attribute [legal_auxiliary "死因尚未核定的输入状态。"] DeathCause.unverified

@[legal_model, legal_non_action] inductive DeathReporter where
  | householdHead
  | relative
  | caretaker
  | neighbor
  | discoverer
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于第 8 条列举申报或报告主体的范围外标记。"] DeathReporter.other
attribute [legal_auxiliary "申报或报告主体尚未核定的输入状态。"] DeathReporter.unknown

/-- 第 8 条规则：输出 `(符合第 1 款死亡申报期限, 暂住地登记机关通知常住地机关注销义务, 第 2 款立即报告义务)`。 -/
@[legal_model] def deathRegistrationRules (citizenDied : FactStatus) (area : DeathArea)
    (beforeBurial : FactStatus) (deathDate? reportDate? : Option Ymd)
    (diedInTempResidence : FactStatus) (cause : DeathCause) (reporter : DeathReporter) :
    FactStatus × FactStatus × FactStatus :=
  let timelyWindow : FactStatus :=
    match area with
    | .urban => beforeBurial
    | .rural => withinCalendarMonths 1 deathDate? reportDate?
    | .unknown => .undetermined
  let timelyReport := citizenDied.and timelyWindow
  let tempNotifyDuty := citizenDied.and diedInTempResidence
  let causeTrigger : FactStatus :=
    match cause with
    | .accidental | .unknownCause => .established
    | .normalKnown => .negated
    | .unverified => .undetermined
  let reporterTrigger : FactStatus :=
    match reporter with
    | .householdHead | .discoverer => .established
    | .relative | .caretaker | .neighbor | .other => .negated
    | .unknown => .undetermined
  let immediateReport := citizenDied.and (causeTrigger.and reporterTrigger)
  (timelyReport, tempNotifyDuty, immediateReport)

@[legal_model] def art8DeathBinding :
    LegalModel (FactStatus → DeathArea → FactStatus → Option Ymd → Option Ymd →
      FactStatus → DeathCause → DeathReporter → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "1"
      "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。")
    "城市死亡申报限于葬前，农村限于一个月以内；在暂住地死亡的由暂住地登记机关通知常住地机关注销；因意外事故致死或死因不明时户主、发现人应当立即报告当地派出所或乡、镇人民委员会。"
    "三项后果独立判定：亲属、抚养人、邻居虽属第 1 款申报主体，但不自动等同于第 2 款的“发现人”。"
    deathRegistrationRules
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "2"
        "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。")
        "第 8 条第 2 款规定意外事故致死或死因不明时的立即报告义务主体与接收机关。"])
    (externalFacts := ["公民是否死亡、城市或农村、是否葬前、死亡与申报日期、是否在暂住地死亡、死因及报告人身份。"])

theorem art8_urban_and_temp_rules (died bb temp : FactStatus) (d? r? : Option Ymd)
    (c : DeathCause) (rep : DeathReporter) :
    ((deathRegistrationRules died .urban bb d? r? temp c rep).1 = .established ↔
      died = .established ∧ bb = .established) ∧
    ((deathRegistrationRules died .urban bb d? r? temp c rep).1 = .negated ↔
      died = .negated ∨ bb = .negated) ∧
    ((deathRegistrationRules died .urban bb d? r? temp c rep).2.1 = .established ↔
      died = .established ∧ temp = .established) ∧
    ((deathRegistrationRules died .urban bb d? r? temp c rep).2.1 = .negated ↔
      died = .negated ∨ temp = .negated) := by
  unfold deathRegistrationRules
  dsimp only
  cases died <;> cases bb <;> cases temp <;> decide

theorem art8_immediate_report_iff (died bb temp : FactStatus) (a : DeathArea)
    (d? r? : Option Ymd) (c : DeathCause) (rep : DeathReporter) :
    ((deathRegistrationRules died a bb d? r? temp c rep).2.2 = .established ↔
      died = .established ∧ (c = .accidental ∨ c = .unknownCause) ∧
      (rep = .householdHead ∨ rep = .discoverer)) ∧
    ((deathRegistrationRules died a bb d? r? temp c rep).2.2 = .negated ↔
      died = .negated ∨ c = .normalKnown ∨
      (rep = .relative ∨ rep = .caretaker ∨ rep = .neighbor ∨ rep = .other)) := by
  unfold deathRegistrationRules
  dsimp only
  cases died <;> cases c <;> cases rep <;> decide

theorem art8_rural_month_boundary :
    (deathRegistrationRules .established .rural .undetermined
      (some ⟨1958, 3, 15⟩) (some ⟨1958, 4, 15⟩) .established .normalKnown .discoverer) =
      (.established, .established, .negated) ∧
    (deathRegistrationRules .established .rural .undetermined
      (some ⟨1958, 3, 15⟩) (some ⟨1958, 4, 16⟩) .negated .accidental .discoverer) =
      (.negated, .negated, .established) := by
  decide

@[legal_model] def art8AreaModel : LegalModel (List DeathArea) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "1"
    "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。").literalModel
    "第 8 条第 1 款区分城市与农村两类死亡申报期限区域。" "仅用于区域枚举核对。"
    [.urban, .rural]

@[legal_model] def art8AreaMap : LegalModel.EnumerationMapping art8AreaModel :=
  art8AreaModel.mapAtoms [("城市", .urban), ("农村", .rural)]

@[legal_model] def art8CauseModel : LegalModel (List DeathCause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "2"
    "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。").literalModel
    "第 8 条第 2 款明列意外事故致死与死因不明两类事由。" "仅用于死因枚举核对。"
    [.accidental, .unknownCause]

@[legal_model] def art8CauseMap : LegalModel.EnumerationMapping art8CauseModel :=
  art8CauseModel.mapAtoms [("意外事故致死", .accidental), ("死因不明", .unknownCause)]

@[legal_model] def art8p1ReporterModel : LegalModel (List DeathReporter) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "1"
    "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。").literalModel
    "第 8 条第 1 款明列四类死亡登记申报人。" "仅用于第 1 款主体枚举核对。"
    [.householdHead, .relative, .caretaker, .neighbor]

@[legal_model] def art8p1ReporterMap : LegalModel.EnumerationMapping art8p1ReporterModel :=
  art8p1ReporterModel.mapAtoms [
    ("户主", .householdHead), ("亲属", .relative), ("抚养人", .caretaker), ("邻居", .neighbor)]

@[legal_model] def art8p2ReporterModel : LegalModel (List DeathReporter) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "2"
    "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。").literalModel
    "第 8 条第 2 款明列户主与发现人两类立即报告主体。" "仅用于第 2 款主体枚举核对。"
    [.householdHead, .discoverer]

@[legal_model] def art8p2ReporterMap : LegalModel.EnumerationMapping art8p2ReporterModel :=
  art8p2ReporterModel.mapAtoms [("户主", .householdHead), ("发现人", .discoverer)]

/-! ## 第 9 条：婴儿出生后申报前死亡的双项登记义务 -/

@[legal_model] structure NewbornPreRegDeathInput where
  infantBorn : FactStatus
  infantDied : FactStatus
  birthAlreadyDeclared : FactStatus

@[legal_model] def newbornDualRegistrationDuty (x : NewbornPreRegDeathInput) : FactStatus :=
  x.infantBorn.and (x.infantDied.and x.birthAlreadyDeclared.not)

@[legal_model] def art9Binding : LegalModel (NewbornPreRegDeathInput → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 9) "1"
      "婴儿出生后，在申报出生登记前死亡的，应当同时申报出生、死亡两项登记。")
    "婴儿已出生、在申报出生登记之前死亡的，触发同时申报出生与死亡两项登记义务；若生前已完成出生登记则不适用本条双报程序。"
    "仅判定本条双项申报义务的触发状态，具体申报主体与期限结合第 7、8 条核对。"
    newbornDualRegistrationDuty
    (externalFacts := ["婴儿是否活产出生、是否已死亡、死亡时是否已申报出生登记。"])

theorem art9_dual_duty_iff (x : NewbornPreRegDeathInput) :
    (newbornDualRegistrationDuty x = .established ↔
      x.infantBorn = .established ∧ x.infantDied = .established ∧ x.birthAlreadyDeclared = .negated) ∧
    (newbornDualRegistrationDuty x = .negated ↔
      x.infantBorn = .negated ∨ x.infantDied = .negated ∨ x.birthAlreadyDeclared = .established) := by
  rcases x with ⟨b, d, r⟩
  cases b <;> cases d <;> cases r <;> decide

/-! ## 第 10 条：迁出登记、农村迁往城市证明与迁往边防地区批准 -/

@[legal_model, legal_non_action] inductive MoveOutDeclarant where
  | self
  | householdHead
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定既非本人亦非户主的范围外申报主体标记。"] MoveOutDeclarant.other
attribute [legal_auxiliary "迁出申报主体尚未核定的输入状态。"] MoveOutDeclarant.unknown

@[legal_model, legal_non_action] inductive RuralToUrbanProof where
  | laborEmploymentCert
  | schoolAdmissionCert
  | urbanMoveInPermit
  | noneHeld
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定未持有三类法定证明任一种的否定状态。"] RuralToUrbanProof.noneHeld
attribute [legal_auxiliary "是否持有农村迁往城市法定证明尚未核定的状态。"] RuralToUrbanProof.unknown

@[legal_model] structure MoveOutRequest where
  leavingJurisdiction : FactStatus
  beforeDeparture : FactStatus
  declarant : MoveOutDeclarant
  ruralToUrban : FactStatus
  urbanProof : RuralToUrbanProof
  toBorderRegion : FactStatus
  borderPoliceApproved : FactStatus

/-- 第 10 条规则：输出 `(一般迁出申报条件齐备, 农村迁城市证明条件满足, 边防迁出审批条件满足)`。
当不涉及农村迁城市时，第二分量以 `.established` 表示无该项前置障碍；同理不涉及边防地区时第三分量无该项前置障碍。 -/
@[legal_model] def moveOutCheck (r : MoveOutRequest) : FactStatus × FactStatus × FactStatus :=
  let declOk : FactStatus :=
    match r.declarant with
    | .self | .householdHead => .established
    | .other => .negated
    | .unknown => .undetermined
  let ordinaryReady := r.leavingJurisdiction.and (r.beforeDeparture.and declOk)
  let proofOk : FactStatus :=
    match r.urbanProof with
    | .laborEmploymentCert | .schoolAdmissionCert | .urbanMoveInPermit => .established
    | .noneHeld => .negated
    | .unknown => .undetermined
  let ruralUrbanGate := r.ruralToUrban.not.or proofOk
  let borderGate := r.toBorderRegion.not.or r.borderPoliceApproved
  (ordinaryReady, ruralUrbanGate, borderGate)

@[legal_model] def art10Binding : LegalModel (MoveOutRequest → FactStatus × FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "1"
      "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。")
    "迁出本管辖区须由本人或户主在迁出前申报；由农村迁往城市须持有劳动录用、学校录取或城市准迁三类证明之一；迁往边防地区须经常住地县、市、市辖区公安机关批准。"
    "三个分量独立刻画一般迁出程序、农村迁城市证明要件与边防审批要件，避免混同不同附加门槛。"
    moveOutCheck
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "2"
        "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。")
        "第 10 条第 2 款规定农村迁往城市的三类择一证明要件。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "3"
        "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。")
        "第 10 条第 3 款规定迁往边防地区的县、市、市辖区公安机关批准要件。"])
    (externalFacts := ["是否迁出本管辖区、是否迁出前由本人或户主申报、是否农村迁城市及所持证明、是否迁往边防及批准结果。"])

theorem art10_gates_iff (r : MoveOutRequest) :
    ((moveOutCheck r).1 = .established ↔
      r.leavingJurisdiction = .established ∧ r.beforeDeparture = .established ∧
      (r.declarant = .self ∨ r.declarant = .householdHead)) ∧
    ((moveOutCheck r).2.1 = .established ↔
      r.ruralToUrban = .negated ∨
      r.urbanProof = .laborEmploymentCert ∨ r.urbanProof = .schoolAdmissionCert ∨
      r.urbanProof = .urbanMoveInPermit) ∧
    ((moveOutCheck r).2.1 = .negated ↔
      r.ruralToUrban = .established ∧ r.urbanProof = .noneHeld) ∧
    ((moveOutCheck r).2.2 = .established ↔
      r.toBorderRegion = .negated ∨ r.borderPoliceApproved = .established) ∧
    ((moveOutCheck r).2.2 = .negated ↔
      r.toBorderRegion = .established ∧ r.borderPoliceApproved = .negated) := by
  rcases r with ⟨lv, bd, dec, ru, pf, br, ba⟩
  unfold moveOutCheck
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases lv <;> cases bd <;> cases dec <;> decide
  · cases ru <;> cases pf <;> decide
  · cases ru <;> cases pf <;> decide
  · cases br <;> cases ba <;> decide
  · cases br <;> cases ba <;> decide

@[legal_model] def art10DeclarantModel : LegalModel (List MoveOutDeclarant) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "1"
    "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。").literalModel
    "第 10 条第 1 款明列本人与户主两类迁出申报人。" "仅用于迁出申报主体枚举核对。"
    [.self, .householdHead]

@[legal_model] def art10DeclarantMap : LegalModel.EnumerationMapping art10DeclarantModel :=
  art10DeclarantModel.mapAtoms [("本人", .self), ("户主", .householdHead)]

@[legal_model] def art10ProofModel : LegalModel (List RuralToUrbanProof) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "2"
    "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。").literalModel
    "第 10 条第 2 款明列三类农村迁往城市证明。" "仅用于证明枚举核对。"
    [.laborEmploymentCert, .schoolAdmissionCert, .urbanMoveInPermit]

@[legal_model] def art10ProofMap : LegalModel.EnumerationMapping art10ProofModel :=
  art10ProofModel.mapAtoms [
    ("城市劳动部门的录用证明", .laborEmploymentCert),
    ("学校的录取证明", .schoolAdmissionCert),
    ("城市户口登记机关的准予迁入的证明", .urbanMoveInPermit)]

/-! ## 第 11 条：应征服现役入伍前注销户口且不发迁移证件 -/

@[legal_model] structure ConscriptionMoveOutInput where
  conscriptedForActiveDuty : FactStatus
  beforeEnlistment : FactStatus
  holdsEnlistmentNotice : FactStatus
  declarant : MoveOutDeclarant

/-- 第 11 条规则：输出 `(应办理入伍迁出注销手续, 不发给迁移证件)`。 -/
@[legal_model] def conscriptionMoveOutCheck (x : ConscriptionMoveOutInput) :
    FactStatus × FactStatus :=
  let declOk : FactStatus :=
    match x.declarant with
    | .self | .householdHead => .established
    | .other => .negated
    | .unknown => .undetermined
  let ready := x.conscriptedForActiveDuty.and
    (x.beforeEnlistment.and (x.holdsEnlistmentNotice.and declOk))
  (ready, x.conscriptedForActiveDuty)

@[legal_model] def art11Binding :
    LegalModel (ConscriptionMoveOutInput → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 11) "1"
      "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。")
    "被征集服现役公民入伍前由本人或户主持入伍通知书向常住地登记机关申报迁出注销，与第 10 条一般迁出不同，依法不发迁移证件。"
    "两项输出区分申报材料/主体是否齐备与不发迁移证件这一特殊法律效果。"
    conscriptionMoveOutCheck
    (externalFacts := ["是否被征集服现役、是否处于入伍前、是否持入伍通知书、申报人是否本人或户主。"])

theorem art11_conscription_iff (x : ConscriptionMoveOutInput) :
    ((conscriptionMoveOutCheck x).1 = .established ↔
      x.conscriptedForActiveDuty = .established ∧ x.beforeEnlistment = .established ∧
      x.holdsEnlistmentNotice = .established ∧
      (x.declarant = .self ∨ x.declarant = .householdHead)) ∧
    ((conscriptionMoveOutCheck x).2 = .established ↔ x.conscriptedForActiveDuty = .established) ∧
    ((conscriptionMoveOutCheck x).2 = .negated ↔ x.conscriptedForActiveDuty = .negated) := by
  rcases x with ⟨c, b, n, d⟩
  unfold conscriptionMoveOutCheck
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases c <;> cases b <;> cases n <;> cases d <;> decide
  · cases c <;> decide
  · cases c <;> decide

/-! ## 第 12 条：逮捕机关通知注销户口 -/

@[legal_model] structure ArrestNoticeInput where
  personArrested : FactStatus
  notifyingFamily : FactStatus

@[legal_model] def arrestDeregistrationDuty (x : ArrestNoticeInput) : FactStatus :=
  x.personArrested.and x.notifyingFamily

@[legal_model] def art12Binding : LegalModel (ArrestNoticeInput → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 12) "1"
      "被逮捕的人犯，由逮捕机关在通知人犯家属的同时，通知人犯常住地户口登记机关注销户口。")
    "对被逮捕的人犯，逮捕机关在通知人犯家属的同时，负有通知其常住地户口登记机关注销户口的程序义务。"
    "仅刻画 1958 年条例规定的同步通知注销义务，不涉及后续刑事诉讼法关于羁押期限或通知例外的规则。"
    arrestDeregistrationDuty
    (externalFacts := ["涉案人是否已被依法逮捕、逮捕机关是否正通知其家属。"])

theorem art12_arrest_notice_iff (x : ArrestNoticeInput) :
    (arrestDeregistrationDuty x = .established ↔
      x.personArrested = .established ∧ x.notifyingFamily = .established) ∧
    (arrestDeregistrationDuty x = .negated ↔
      x.personArrested = .negated ∨ x.notifyingFamily = .negated) := by
  rcases x with ⟨a, f⟩
  cases a <;> cases f <;> decide

/-! ## 第 13 条：迁入登记期限与无迁移证件三类替代证件 -/

@[legal_model, legal_non_action] inductive MoveInArea where
  | urban
  | rural
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "迁入地属城市或农村尚未核定的输入状态。"] MoveInArea.unknown

@[legal_model, legal_non_action] inductive NoCertCategory where
  | dischargedServicemember
  | returningOverseasOrStudent
  | releasedPerson
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于第 13 条第 2 款三类无迁移证件人员的范围外标记。"] NoCertCategory.other
attribute [legal_auxiliary "无迁移证件人员类别尚未核定的输入状态。"] NoCertCategory.unknown

@[legal_model, legal_non_action] inductive SubstituteCredential where
  | militaryOrConscriptionCert
  | prcPassportOrEntryDoc
  | releaseOrganCert
  | noneHeld
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定未持有任何第 13 条第 2 款列举替代证件的否定状态。"] SubstituteCredential.noneHeld
attribute [legal_auxiliary "所持替代证件尚未核定的输入状态。"] SubstituteCredential.unknown

/-- 第 13 条第 1 款期限核验：从到达迁入地起算，城市 3 日以内、农村 10 日以内；若申报日早于到达日则失败关闭返回未决。 -/
@[legal_model] def moveInWithinDeadline (area : MoveInArea) (arrivalDay reportDay : Nat) :
    FactStatus :=
  if reportDay < arrivalDay then .undetermined
  else
    match area with
    | .urban => FactStatus.ofBool (decide (reportDay ≤ arrivalDay + 3))
    | .rural => FactStatus.ofBool (decide (reportDay ≤ arrivalDay + 10))
    | .unknown => .undetermined

/-- 第 13 条第 2 款：无迁移证件的三类人员与其各自法定替代证件严格一一对应。 -/
@[legal_model] def noCertCredentialMatches (cat : NoCertCategory) (cred : SubstituteCredential) :
    FactStatus :=
  match cat, cred with
  | .dischargedServicemember, .militaryOrConscriptionCert => .established
  | .returningOverseasOrStudent, .prcPassportOrEntryDoc => .established
  | .releasedPerson, .releaseOrganCert => .established
  | .unknown, _ | _, .unknown => .undetermined
  | _, _ => .negated

@[legal_model] def art13DeadlineBinding : LegalModel (MoveInArea → Nat → Nat → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "1"
      "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。")
    "公民到达迁入地后，城市须在 3 日以内、农村须在 10 日以内由本人或户主持迁移证件申报迁入登记并缴销迁移证件。"
    "日数按自然日差比较，起算点为到达日；若输入申报日早于到达日则返回未决而非静默认可。"
    moveInWithinDeadline
    (externalFacts := ["迁入地属城市或农村、到达迁入地日序号及申报迁入日序号。"])

@[legal_model] def art13NoCertBinding :
    LegalModel (NoCertCategory → SubstituteCredential → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "2"
      "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记：")
    "没有迁移证件的三类公民须分别凭其对应法定替代证件申报迁入登记，不得跨类别混用替代证件。"
    "仅核验第 13 条第 2 款列举的三类无证迁入主体与对应证件匹配关系。"
    noCertCredentialMatches
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "3"
        "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；")
        "第一项：复员、转业、退伍军人凭兵役机关或团以上军事机关证件。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "4"
        "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；")
        "第二项：回国华侨和留学生凭中国护照或入境证件。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "5"
        "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。")
        "第三项：被司法或公安机关释放的人凭释放机关证件。"])
    (externalFacts := ["申请人所属无迁移证件人员类别以及所持实际证件类别。"])

theorem art13_deadline_iff (area : MoveInArea) (a r : Nat) :
    (moveInWithinDeadline area a r = .established ↔
      (area = .urban ∧ a ≤ r ∧ r ≤ a + 3) ∨
      (area = .rural ∧ a ≤ r ∧ r ≤ a + 10)) ∧
    (moveInWithinDeadline area a r = .negated ↔
      (area = .urban ∧ a + 3 < r) ∨
      (area = .rural ∧ a + 10 < r)) ∧
    (moveInWithinDeadline area a r = .undetermined ↔
      r < a ∨ area = .unknown) := by
  unfold moveInWithinDeadline
  by_cases hlt : r < a
  · simp [hlt]
    cases area <;> omega
  · cases area with
    | unknown => simp [hlt]
    | urban =>
      by_cases hle : r ≤ a + 3
      · simp [hlt, hle, FactStatus.ofBool]
        omega
      · simp [hlt, hle, FactStatus.ofBool]
        omega
    | rural =>
      by_cases hle : r ≤ a + 10
      · simp [hlt, hle, FactStatus.ofBool]
        omega
      · simp [hlt, hle, FactStatus.ofBool]
        omega

theorem art13_nocert_match_iff (cat : NoCertCategory) (cred : SubstituteCredential) :
    (noCertCredentialMatches cat cred = .established ↔
      (cat = .dischargedServicemember ∧ cred = .militaryOrConscriptionCert) ∨
      (cat = .returningOverseasOrStudent ∧ cred = .prcPassportOrEntryDoc) ∨
      (cat = .releasedPerson ∧ cred = .releaseOrganCert)) ∧
    (noCertCredentialMatches cat cred = .undetermined ↔
      cat = .unknown ∨ cred = .unknown) := by
  cases cat <;> cases cred <;> decide

theorem art13_boundary_witnesses :
    moveInWithinDeadline .urban 10 13 = .established ∧
    moveInWithinDeadline .urban 10 14 = .negated ∧
    moveInWithinDeadline .rural 10 20 = .established ∧
    moveInWithinDeadline .rural 10 21 = .negated ∧
    moveInWithinDeadline .urban 10 9 = .undetermined ∧
    noCertCredentialMatches .dischargedServicemember .releaseOrganCert = .negated := by
  decide

@[legal_model] def art13AreaModel : LegalModel (List MoveInArea) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "1"
    "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。").literalModel
    "第 13 条第 1 款区分城市与农村两类迁入期限区域。" "仅用于区域枚举核对。"
    [.urban, .rural]

@[legal_model] def art13AreaMap : LegalModel.EnumerationMapping art13AreaModel :=
  art13AreaModel.mapAtoms [("城市", .urban), ("农村", .rural)]

@[legal_model] def art13Item1CatModel : LegalModel (List NoCertCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "3"
    "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；").literalModel
    "第 13 条第一项主体为复员、转业和退伍的军人。" "仅用于主体枚举核对。"
    [.dischargedServicemember]

@[legal_model] def art13Item1CatMap : LegalModel.EnumerationMapping art13Item1CatModel :=
  art13Item1CatModel.mapSingleExplicit "复员、转业和退伍的军人" [.dischargedServicemember]

@[legal_model] def art13Item2CatModel : LegalModel (List NoCertCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "4"
    "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；").literalModel
    "第 13 条第二项主体为从国外回来的华侨和留学生。" "仅用于主体枚举核对。"
    [.returningOverseasOrStudent]

@[legal_model] def art13Item2CatMap : LegalModel.EnumerationMapping art13Item2CatModel :=
  art13Item2CatModel.mapSingleExplicit "从国外回来的华侨和留学生" [.returningOverseasOrStudent]

@[legal_model] def art13Item3CatModel : LegalModel (List NoCertCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "5"
    "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。").literalModel
    "第 13 条第三项主体为被人民法院、人民检察院或者公安机关释放的人。" "仅用于主体枚举核对。"
    [.releasedPerson]

@[legal_model] def art13Item3CatMap : LegalModel.EnumerationMapping art13Item3CatModel :=
  art13Item3CatModel.mapSingleExplicit "被人民法院、人民检察院或者公安机关释放的人" [.releasedPerson]

@[legal_model] def art13Item1CredModel : LegalModel (List SubstituteCredential) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "3"
    "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；").literalModel
    "第 13 条第一项凭证为县、市兵役机关或团以上军事机关发给的证件。" "仅用于凭证枚举核对。"
    [.militaryOrConscriptionCert]

@[legal_model] def art13Item1CredMap : LegalModel.EnumerationMapping art13Item1CredModel :=
  art13Item1CredModel.mapSingleExplicit "县、市兵役机关或者团以上军事机关发给的证件"
    [.militaryOrConscriptionCert]

@[legal_model] def art13Item2CredModel : LegalModel (List SubstituteCredential) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "4"
    "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；").literalModel
    "第 13 条第二项凭证为中华人民共和国护照或入境证件。" "仅用于凭证枚举核对。"
    [.prcPassportOrEntryDoc]

@[legal_model] def art13Item2CredMap : LegalModel.EnumerationMapping art13Item2CredModel :=
  art13Item2CredModel.mapSingleExplicit "中华人民共和国护照或者入境证件" [.prcPassportOrEntryDoc]

@[legal_model] def art13Item3CredModel : LegalModel (List SubstituteCredential) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "5"
    "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。").literalModel
    "第 13 条第三项凭证为释放机关发给的证件。" "仅用于凭证枚举核对。"
    [.releaseOrganCert]

@[legal_model] def art13Item3CredMap : LegalModel.EnumerationMapping art13Item3CredModel :=
  art13Item3CredModel.mapSingleExplicit "释放机关发给的证件" [.releaseOrganCert]

/-! ## 第 14 条：假释、缓刑、管制及剥夺政治权利人员迁移审批与立即迁入 -/

@[legal_model, legal_non_action] inductive SupervisedCategory where
  | parolee
  | probationer
  | underSurveillance
  | deprivedOfPoliticalRights
  | none
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于第 14 条列举四类受监管人员的范围外标记。"] SupervisedCategory.none
attribute [legal_auxiliary "是否属于第 14 条受监管人员尚未核定的输入状态。"] SupervisedCategory.unknown

/-- 第 14 条规则：输出 `(可否办理本条受监管人员迁出登记, 到达迁入地后立即申报迁入义务)`。 -/
@[legal_model] def supervisedMigrationCheck (cat : SupervisedCategory)
    (migrating forwardedByOrgan approvedByCourtOrPolice arrivedAtDestination : FactStatus) :
    FactStatus × FactStatus :=
  let covered : FactStatus :=
    match cat with
    | .parolee | .probationer | .underSurveillance | .deprivedOfPoliticalRights => .established
    | .none => .negated
    | .unknown => .undetermined
  let moveOutAllowed := covered.and (migrating.and (forwardedByOrgan.and approvedByCourtOrPolice))
  let immediateMoveIn := covered.and arrivedAtDestination
  (moveOutAllowed, immediateMoveIn)

@[legal_model] def art14Binding :
    LegalModel (SupervisedCategory → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 14) "1"
      "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人，在迁移的时候，必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记；到达迁入地后，应当立即向户口登记机关申报迁入登记。")
    "被假释、缓刑、管制及其他依法剥夺政治权利人员迁移时须经户口登记机关转报县、市、市辖区法院或公安机关批准方可迁出，到达迁入地后应当立即申报迁入（不享有第 13 条 3 日/10 日宽限期）。"
    "迁出转报批准与到达后立即迁入义务分开判定，缺转报或未获批均不能办理本条迁出登记。"
    supervisedMigrationCheck
    (externalFacts := ["人员是否处于假释/缓刑/管制/剥夺政治权利状态、是否迁移、是否经登记机关转报并获法院或公安批准、是否已到达迁入地。"])

theorem art14_supervised_iff (cat : SupervisedCategory) (m f a arr : FactStatus) :
    ((supervisedMigrationCheck cat m f a arr).1 = .established ↔
      (cat = .parolee ∨ cat = .probationer ∨ cat = .underSurveillance ∨
        cat = .deprivedOfPoliticalRights) ∧
      m = .established ∧ f = .established ∧ a = .established) ∧
    ((supervisedMigrationCheck cat m f a arr).2 = .established ↔
      (cat = .parolee ∨ cat = .probationer ∨ cat = .underSurveillance ∨
        cat = .deprivedOfPoliticalRights) ∧
      arr = .established) ∧
    ((supervisedMigrationCheck cat m f a arr).1 = .negated ↔
      cat = .none ∨ m = .negated ∨ f = .negated ∨ a = .negated) ∧
    ((supervisedMigrationCheck cat m f a arr).2 = .negated ↔
      cat = .none ∨ arr = .negated) := by
  cases cat <;> cases m <;> cases f <;> cases a <;> cases arr <;> decide

@[legal_model] def art14CategoryModel : LegalModel (List SupervisedCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 14) "1"
    "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人，在迁移的时候，必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记；到达迁入地后，应当立即向户口登记机关申报迁入登记。").literalModel
    "第 14 条明列四类受特别迁移审批管制的人员。" "仅用于受监管人员枚举核对。"
    [.parolee, .probationer, .underSurveillance, .deprivedOfPoliticalRights]

@[legal_model] def art14CategoryMap : LegalModel.EnumerationMapping art14CategoryModel :=
  art14CategoryModel.mapAtoms [
    ("被假释", .parolee),
    ("缓刑的犯人", .probationer),
    ("被管制分子", .underSurveillance),
    ("其他依法被剥夺政治权利的人", .deprivedOfPoliticalRights)]

/-! ## 逐条原文—规则机器核验投影（第 7 至 14 条） -/

@[legal_model, legal_non_action] inductive VitalMigrationNormClause where
  | art7p1NewbornBirth
  | art7p2FoundlingBirth
  | art8p1DeathDeregister
  | art8p2AccidentalDeathReport
  | art9p1PreRegDeathDual
  | art10p1GeneralMoveOut
  | art10p2RuralToUrbanProof
  | art10p3BorderApproval
  | art11p1ConscriptionMoveOut
  | art12p1ArrestDeregister
  | art13p1MoveInDeadline
  | art13p2NoCertStem
  | art13p3NoCertMilitary
  | art13p4NoCertOverseas
  | art13p5NoCertReleased
  | art14p1SupervisedMoveOut
  | art14p1SupervisedMoveIn
  deriving DecidableEq, Repr

@[legal_model] def nvArt7p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "1"
    "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。").literalModel
    "定位第 7 条第 1 款婴儿出生登记程序。" "仅用于第 7 条第 1 款原文核对。" [.art7p1NewbornBirth]

@[legal_model] def nvArt7p1Map : LegalModel.EnumerationMapping nvArt7p1Model :=
  nvArt7p1Model.mapSingleExplicit
    "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。"
    [.art7p1NewbornBirth]

@[norm_projection] def nvArt7p1Proj : LegalModel.EnumerationProjection nvArt7p1Model :=
  nvArt7p1Map.statement .procedure "户主、亲属、抚养人或者邻居"
    (decode := nvArt7p1Map.decodeExact
      "向婴儿常住地户口登记机关申报出生登记"
      "婴儿出生后一个月以内，由户主、亲属、抚养人或者邻居向婴儿常住地户口登记机关申报出生登记。")
    (prerequisites := ["婴儿出生后一个月以内"])
    (proceduralTiming := some "婴儿出生后一个月以内")

@[legal_model] def nvArt7p2Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 7) "2"
    "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。").literalModel
    "定位第 7 条第 2 款弃婴出生登记程序。" "仅用于第 7 条第 2 款原文核对。" [.art7p2FoundlingBirth]

@[legal_model] def nvArt7p2Map : LegalModel.EnumerationMapping nvArt7p2Model :=
  nvArt7p2Model.mapSingleExplicit
    "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。" [.art7p2FoundlingBirth]

@[norm_projection] def nvArt7p2Proj : LegalModel.EnumerationProjection nvArt7p2Model :=
  nvArt7p2Map.statement .procedure "收养人或者育婴机关"
    (decode := nvArt7p2Map.decodeExact
      "向户口登记机关申报出生登记"
      "弃婴，由收养人或者育婴机关向户口登记机关申报出生登记。")
    (prerequisites := ["弃婴"])

@[legal_model] def nvArt8p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "1"
    "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。").literalModel
    "定位第 8 条第 1 款死亡登记注销及暂住地通知程序。" "仅用于第 8 条第 1 款原文核对。"
    [.art8p1DeathDeregister]

@[legal_model] def nvArt8p1Map : LegalModel.EnumerationMapping nvArt8p1Model :=
  nvArt8p1Model.mapSingleExplicit
    "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。"
    [.art8p1DeathDeregister]

@[norm_projection] def nvArt8p1Proj : LegalModel.EnumerationProjection nvArt8p1Model :=
  nvArt8p1Map.statement .procedure "户主、亲属、抚养人或者邻居"
    (decode := nvArt8p1Map.decodeExact
      "向户口登记机关申报死亡登记，注销户口；暂住地户口登记机关通知常住地户口登记机关注销户口"
      "公民死亡，城市在葬前，农村在一个月以内，由户主、亲属、抚养人或者邻居向户口登记机关申报死亡登记，注销户口。公民如果在暂住地死亡，由暂住地户口登记机关通知常住地户口登记机关注销户口。")
    (prerequisites := ["公民死亡"])
    (proceduralTiming := some "城市在葬前，农村在一个月以内")

@[legal_model] def nvArt8p2Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 8) "2"
    "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。").literalModel
    "定位第 8 条第 2 款意外事故致死或死因不明立即报告义务。" "仅用于第 8 条第 2 款原文核对。"
    [.art8p2AccidentalDeathReport]

@[legal_model] def nvArt8p2Map : LegalModel.EnumerationMapping nvArt8p2Model :=
  nvArt8p2Model.mapSingleExplicit
    "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。"
    [.art8p2AccidentalDeathReport]

@[norm_projection] def nvArt8p2Proj : LegalModel.EnumerationProjection nvArt8p2Model :=
  nvArt8p2Map.statement .duty "户主、发现人"
    (decode := nvArt8p2Map.decodeExact
      "立即报告当地公安派出所或者乡、镇人民委员会"
      "公民因意外事故致死或者死因不明，户主、发现人应当立即报告当地公安派出所或者乡、镇人民委员会。")
    (prerequisites := ["公民因意外事故致死或者死因不明"])
    (proceduralTiming := some "立即")

@[legal_model] def nvArt9p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 9) "1"
    "婴儿出生后，在申报出生登记前死亡的，应当同时申报出生、死亡两项登记。").literalModel
    "定位第 9 条第 1 款婴儿出生后申报前死亡双登记义务。" "仅用于第 9 条第 1 款原文核对。"
    [.art9p1PreRegDeathDual]

@[legal_model] def nvArt9p1Map : LegalModel.EnumerationMapping nvArt9p1Model :=
  nvArt9p1Model.mapSingleExplicit
    "婴儿出生后，在申报出生登记前死亡的，应当同时申报出生、死亡两项登记。"
    [.art9p1PreRegDeathDual]

@[norm_projection] def nvArt9p1Proj : LegalModel.EnumerationProjection nvArt9p1Model :=
  nvArt9p1Map.statement .duty "婴儿的户主、亲属、抚养人或者邻居"
    (decode := nvArt9p1Map.decodeExact
      "同时申报出生、死亡两项登记"
      "婴儿出生后，在申报出生登记前死亡的，应当同时申报出生、死亡两项登记。")
    (prerequisites := ["婴儿出生后", "在申报出生登记前死亡"])
    (proceduralTiming := some "申报出生登记前死亡时")

@[legal_model] def nvArt10p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "1"
    "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。").literalModel
    "定位第 10 条第 1 款一般迁出登记程序。" "仅用于第 10 条第 1 款原文核对。"
    [.art10p1GeneralMoveOut]

@[legal_model] def nvArt10p1Map : LegalModel.EnumerationMapping nvArt10p1Model :=
  nvArt10p1Model.mapSingleExplicit
    "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。"
    [.art10p1GeneralMoveOut]

@[norm_projection] def nvArt10p1Proj : LegalModel.EnumerationProjection nvArt10p1Model :=
  nvArt10p1Map.statement .procedure "本人或者户主"
    (decode := nvArt10p1Map.decodeExact
      "向户口登记机关申报迁出登记，领取迁移证件，注销户口"
      "公民迁出本户口管辖区，由本人或者户主在迁出前向户口登记机关申报迁出登记，领取迁移证件，注销户口。")
    (prerequisites := ["公民迁出本户口管辖区"])
    (proceduralTiming := some "迁出前")

@[legal_model] def nvArt10p2Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "2"
    "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。").literalModel
    "定位第 10 条第 2 款农村迁往城市证明义务。" "仅用于第 10 条第 2 款原文核对。"
    [.art10p2RuralToUrbanProof]

@[legal_model] def nvArt10p2Map : LegalModel.EnumerationMapping nvArt10p2Model :=
  nvArt10p2Model.mapSingleExplicit
    "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。"
    [.art10p2RuralToUrbanProof]

@[norm_projection] def nvArt10p2Proj : LegalModel.EnumerationProjection nvArt10p2Model :=
  nvArt10p2Map.statement .duty "公民"
    (decode := nvArt10p2Map.decodeExact
      "持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续"
      "公民由农村迁往城市，必须持有城市劳动部门的录用证明，学校的录取证明，或者城市户口登记机关的准予迁入的证明，向常住地户口登记机关申请办理迁出手续。")
    (prerequisites := ["公民由农村迁往城市"])

@[legal_model] def nvArt10p3Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 10) "3"
    "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。").literalModel
    "定位第 10 条第 3 款迁往边防地区审批义务。" "仅用于第 10 条第 3 款原文核对。"
    [.art10p3BorderApproval]

@[legal_model] def nvArt10p3Map : LegalModel.EnumerationMapping nvArt10p3Model :=
  nvArt10p3Model.mapSingleExplicit
    "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。"
    [.art10p3BorderApproval]

@[norm_projection] def nvArt10p3Proj : LegalModel.EnumerationProjection nvArt10p3Model :=
  nvArt10p3Map.statement .duty "公民"
    (decode := nvArt10p3Map.decodeExact
      "经过常住地县、市、市辖区公安机关批准"
      "公民迁往边防地区，必须经过常住地县、市、市辖区公安机关批准。")
    (prerequisites := ["公民迁往边防地区"])

@[legal_model] def nvArt11p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 11) "1"
    "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。").literalModel
    "定位第 11 条第 1 款应征入伍迁出注销且不发迁移证件程序。" "仅用于第 11 条第 1 款原文核对。"
    [.art11p1ConscriptionMoveOut]

@[legal_model] def nvArt11p1Map : LegalModel.EnumerationMapping nvArt11p1Model :=
  nvArt11p1Model.mapSingleExplicit
    "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。"
    [.art11p1ConscriptionMoveOut]

@[norm_projection] def nvArt11p1Proj : LegalModel.EnumerationProjection nvArt11p1Model :=
  nvArt11p1Map.statement .procedure "本人或者户主"
    (decode := nvArt11p1Map.decodeExact
      "持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件"
      "被征集服现役的公民，在入伍前，由本人或者户主持应征公民入伍通知书向常住地户口登记机关申报迁出登记，注销户口，不发迁移证件。")
    (prerequisites := ["被征集服现役的公民，在入伍前"])
    (proceduralTiming := some "入伍前")

@[legal_model] def nvArt12p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 12) "1"
    "被逮捕的人犯，由逮捕机关在通知人犯家属的同时，通知人犯常住地户口登记机关注销户口。").literalModel
    "定位第 12 条第 1 款逮捕机关通知注销程序。" "仅用于第 12 条第 1 款原文核对。"
    [.art12p1ArrestDeregister]

@[legal_model] def nvArt12p1Map : LegalModel.EnumerationMapping nvArt12p1Model :=
  nvArt12p1Model.mapSingleExplicit
    "被逮捕的人犯，由逮捕机关在通知人犯家属的同时，通知人犯常住地户口登记机关注销户口。"
    [.art12p1ArrestDeregister]

@[norm_projection] def nvArt12p1Proj : LegalModel.EnumerationProjection nvArt12p1Model :=
  nvArt12p1Map.statement .procedure "逮捕机关"
    (decode := nvArt12p1Map.decodeExact
      "在通知人犯家属的同时，通知人犯常住地户口登记机关注销户口"
      "被逮捕的人犯，由逮捕机关在通知人犯家属的同时，通知人犯常住地户口登记机关注销户口。")
    (prerequisites := ["被逮捕的人犯"])
    (proceduralTiming := some "通知人犯家属的同时")

@[legal_model] def nvArt13p1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "1"
    "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。").literalModel
    "定位第 13 条第 1 款迁入登记期限及缴销迁移证件义务。" "仅用于第 13 条第 1 款原文核对。"
    [.art13p1MoveInDeadline]

@[legal_model] def nvArt13p1Map : LegalModel.EnumerationMapping nvArt13p1Model :=
  nvArt13p1Model.mapSingleExplicit
    "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。"
    [.art13p1MoveInDeadline]

@[norm_projection] def nvArt13p1Proj : LegalModel.EnumerationProjection nvArt13p1Model :=
  nvArt13p1Map.statement .duty "公民（本人或户主）"
    (decode := nvArt13p1Map.decodeExact
      "持迁移证件向户口登记机关申报迁入登记，缴销迁移证件"
      "公民迁移，从到达迁入地的时候起，城市在三日以内，农村在十日以内，由本人或者户主持迁移证件向户口登记机关申报迁入登记，缴销迁移证件。")
    (prerequisites := ["公民迁移", "到达迁入地"])
    (proceduralTiming := some "城市在三日以内，农村在十日以内")

@[legal_model] def nvArt13p2Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "2"
    "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记：").literalModel
    "定位第 13 条第 2 款无迁移证件公民申报迁入统领句。" "仅用于第 13 条第 2 款原文核对。"
    [.art13p2NoCertStem]

@[legal_model] def nvArt13p2Map : LegalModel.EnumerationMapping nvArt13p2Model :=
  nvArt13p2Model.mapSingleExplicit
    "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记："
    [.art13p2NoCertStem]

@[norm_projection] def nvArt13p2Proj : LegalModel.EnumerationProjection nvArt13p2Model :=
  nvArt13p2Map.statement .duty "没有迁移证件的公民"
    (decode := nvArt13p2Map.decodeExact
      "凭相关证件到迁入地的户口登记机关申报迁入登记"
      "没有迁移证件的公民，凭下列证件到迁入地的户口登记机关申报迁入登记：")
    (prerequisites := ["没有迁移证件"])

@[legal_model] def nvArt13p3Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "3"
    "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；").literalModel
    "定位第 13 条第一项复员转业退伍军人凭证迁入义务。" "仅用于第 13 条第 3 段落原文核对。"
    [.art13p3NoCertMilitary]

@[legal_model] def nvArt13p3Map : LegalModel.EnumerationMapping nvArt13p3Model :=
  nvArt13p3Model.mapSingleExplicit
    "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；"
    [.art13p3NoCertMilitary]

@[norm_projection] def nvArt13p3Proj : LegalModel.EnumerationProjection nvArt13p3Model :=
  nvArt13p3Map.statement .duty "复员、转业和退伍的军人"
    (decode := nvArt13p3Map.decodeExact
      "凭县、市兵役机关或者团以上军事机关发给的证件申报迁入登记"
      "一、复员、转业和退伍的军人，凭县、市兵役机关或者团以上军事机关发给的证件；")
    (prerequisites := ["没有迁移证件", "属于复员、转业和退伍的军人"])

@[legal_model] def nvArt13p4Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "4"
    "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；").literalModel
    "定位第 13 条第二项回国华侨与留学生凭证迁入义务。" "仅用于第 13 条第 4 段落原文核对。"
    [.art13p4NoCertOverseas]

@[legal_model] def nvArt13p4Map : LegalModel.EnumerationMapping nvArt13p4Model :=
  nvArt13p4Model.mapSingleExplicit
    "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；"
    [.art13p4NoCertOverseas]

@[norm_projection] def nvArt13p4Proj : LegalModel.EnumerationProjection nvArt13p4Model :=
  nvArt13p4Map.statement .duty "从国外回来的华侨和留学生"
    (decode := nvArt13p4Map.decodeExact
      "凭中华人民共和国护照或者入境证件申报迁入登记"
      "二、从国外回来的华侨和留学生，凭中华人民共和国护照或者入境证件；")
    (prerequisites := ["没有迁移证件", "从国外回来的华侨和留学生"])

@[legal_model] def nvArt13p5Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 13) "5"
    "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。").literalModel
    "定位第 13 条第三项被释放人员凭证迁入义务。" "仅用于第 13 条第 5 段落原文核对。"
    [.art13p5NoCertReleased]

@[legal_model] def nvArt13p5Map : LegalModel.EnumerationMapping nvArt13p5Model :=
  nvArt13p5Model.mapSingleExplicit
    "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。"
    [.art13p5NoCertReleased]

@[norm_projection] def nvArt13p5Proj : LegalModel.EnumerationProjection nvArt13p5Model :=
  nvArt13p5Map.statement .duty "被人民法院、人民检察院或者公安机关释放的人"
    (decode := nvArt13p5Map.decodeExact
      "凭释放机关发给的证件申报迁入登记"
      "三、被人民法院、人民检察院或者公安机关释放的人，凭释放机关发给的证件。")
    (prerequisites := ["没有迁移证件", "被人民法院、人民检察院或者公安机关释放"])

@[legal_model] def nvArt14p1s1Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 14) "1"
    "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人，在迁移的时候，必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记；").literalModel
    "定位第 14 条第 1 款前半句受监管人员迁出转报批准程序。" "仅用于第 14 条第 1 款第一记录核对。"
    [.art14p1SupervisedMoveOut]

@[legal_model] def nvArt14p1s1Map : LegalModel.EnumerationMapping nvArt14p1s1Model :=
  nvArt14p1s1Model.mapSingleExplicit
    "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人，在迁移的时候，必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记；"
    [.art14p1SupervisedMoveOut]

@[norm_projection] def nvArt14p1s1Proj : LegalModel.EnumerationProjection nvArt14p1s1Model :=
  nvArt14p1s1Map.statement .procedure "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人"
    (decode := nvArt14p1s1Map.decodeExact
      "迁移时必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记"
      "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人，在迁移的时候，必须经过户口登记机关转报县、市、市辖区人民法院或者公安机关批准，才可以办理迁出登记；")
    (prerequisites := ["迁移"])

@[legal_model] def nvArt14p1s2Model : LegalModel (List VitalMigrationNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 14) "1"
    "到达迁入地后，应当立即向户口登记机关申报迁入登记。").literalModel
    "定位第 14 条第 1 款后半句受监管人员到达迁入地立即申报迁入义务。" "仅用于第 14 条第 1 款第二记录核对。"
    [.art14p1SupervisedMoveIn]

@[legal_model] def nvArt14p1s2Map : LegalModel.EnumerationMapping nvArt14p1s2Model :=
  nvArt14p1s2Model.mapSingleExplicit
    "到达迁入地后，应当立即向户口登记机关申报迁入登记。"
    [.art14p1SupervisedMoveIn]

@[norm_projection] def nvArt14p1s2Proj : LegalModel.EnumerationProjection nvArt14p1s2Model :=
  nvArt14p1s2Map.statement .duty "被假释、缓刑的犯人，被管制分子和其他依法被剥夺政治权利的人"
    (decode := nvArt14p1s2Map.decodeExact
      "到达迁入地后立即向户口登记机关申报迁入登记"
      "到达迁入地后，应当立即向户口登记机关申报迁入登记。")
    (prerequisites := ["到达迁入地"])
    (proceduralTiming := some "立即")

end CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationVitalAndMigration
