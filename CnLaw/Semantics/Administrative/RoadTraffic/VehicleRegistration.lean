import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国道路交通安全法》机动车登记、检验与上路限制
2021-04-29 第三次修正并施行。第8、9、10、11、13、14条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html

依次核对临时牌证、登记审查、申请时免检、号牌状态、定期检验和报废禁行。
每次只查同一机动车。三值分别表示成立、否定、未核定，否定某一触发条件不授予通行权。
-/

namespace CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration
open CnLaw CnLaw.Organization

/-- 尚未登记与临时上路需要共同决定取证义务。第二项另查该义务下是否缺证。 -/
@[legal_model] def temporaryPermit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 8 "1"
       "国家对机动车实行登记制度。机动车经公安机关交通管理部门登记后，方可上道路行驶。尚未登记的机动车，需要临时上道路行驶的，应当取得临时通行牌证。"
     methods := [.literal]
     conclusion := "已登记排除本句临时取证义务。已取得牌证只消除缺证状态。"
     scopeNote := "只查临时上路需要，不判断其他上路条件。"
     externalFacts := ["是否已由公安机关交通管理部门登记、是否需要临时上路、是否取得临时通行牌证。"] },
   fun registered needsTemporary hasPermit =>
     let duty := registered.not.and needsTemporary
     (duty, duty.and hasPermit.not)⟩

theorem temporary_permit_trigger (r t p : FactStatus) :
    ((temporaryPermit.expected r t p).1 = .established ↔ r = .negated ∧ t = .established) ∧
    ((temporaryPermit.expected r t p).1 = .negated ↔ r = .established ∨ t = .negated) := by
  cases r <;> cases t <;> cases p <;> decide

theorem temporary_permit_missing (r t p : FactStatus) :
    ((temporaryPermit.expected r t p).2 = .established ↔
      r = .negated ∧ t = .established ∧ p = .negated) ∧
    ((temporaryPermit.expected r t p).2 = .negated ↔
      r = .established ∨ t = .negated ∨ p = .established) := by
  cases r <;> cases t <;> cases p <;> decide

/-- 已受理且已完成审查。输入依法计入的工作日数，未知时不推定逾期。 -/
@[legal_model] def reviewInTime : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 9 "2"
       "公安机关交通管理部门应当自受理申请之日起五个工作日内完成机动车登记审查工作"
     methods := [.literal]
     conclusion := "五个工作日内包括第五个工作日。计时不随登记审查结论改变。"
     scopeNote := "限公安机关交通管理部门完成审查的时限，不核发证或说明理由。"
     externalFacts := ["从受理申请到完成审查，按适用起算规则和工作日历确定的计入日数。"] },
   fun days => match days with
     | none => .undetermined
     | some n => if n ≤ 5 then .established else .negated⟩

theorem registration_review_window (n : Nat) :
    (reviewInTime.expected (some n) = .established ↔ n < 6) ∧
    (reviewInTime.expected (some n) = .negated ↔ 5 < n) := by
  change ((if n ≤ 5 then FactStatus.established else .negated) = .established ↔ n < 6) ∧
    ((if n ≤ 5 then FactStatus.established else .negated) = .negated ↔ 5 < n)
  split <;> simp_all <;> omega

theorem registration_review_unknown (d : Option Nat) :
    reviewInTime.expected d = .undetermined ↔ d = none := by
  cases d with
  | none => decide
  | some n =>
    by_cases h : n < 6
    · rw [(registration_review_window n).1.mpr h]; simp
    · rw [(registration_review_window n).2.mpr (by omega)]; simp

example : [some 0, some 4, some 5, some 6, none].map reviewInTime.expected =
    [.established, .established, .established, .negated, .undetermined] := rfl

/-- 申请时是否仍须接受安全技术检验。企业认定须覆盖该车型的生产企业。 -/
@[legal_model] def applicationInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 10 "1"
       "申请机动车登记时，应当接受对该机动车的安全技术检验。但是，经国家机动车产品主管部门依据机动车国家安全技术标准认定的企业生产的机动车型，该车型的新车在出厂时经检验符合机动车国家安全技术标准，获得检验合格证的，免予安全技术检验。"
     methods := [.literal]
     conclusion := "免检要求企业认定、该车型新车、出厂检验达标、取得检验合格证同时成立。"
     scopeNote := "只核申请时检验义务。免检不免除安全技术标准要求。"
     externalFacts := ["企业是否经国家机动车产品主管部门依据国家安全技术标准认定。",
       "是否该车型新车、出厂时是否经检验符合国家安全技术标准、是否获得检验合格证。"] },
   fun recognized newCar passed certified =>
     ((recognized.and newCar).and (passed.and certified)).not⟩

theorem registration_exemption_iff (r n p c : FactStatus) :
    applicationInspection.expected r n p c = .negated ↔
      r = .established ∧ n = .established ∧ p = .established ∧ c = .established := by
  cases r <;> cases n <;> cases p <;> cases c <;> decide

theorem registration_inspection_required (r n p c : FactStatus) :
    applicationInspection.expected r n p c = .established ↔
      r = .negated ∨ n = .negated ∨ p = .negated ∨ c = .negated := by
  cases r <;> cases n <;> cases p <;> cases c <;> decide

/-- 核验机动车号牌的三项正面要求，不从状态推断故意。 -/
@[legal_model] def plateCondition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 11 "2"
       "机动车号牌应当按照规定悬挂并保持清晰、完整"
     methods := [.literal]
     conclusion := "按规定悬挂、保持清晰、保持完整须同时满足。"
     scopeNote := "仅核机动车号牌，不处理临时通行牌证的放置方式。"
     externalFacts := ["悬挂是否合规、号牌是否清晰、是否完整。"] },
   fun mounted clear intact => mounted.and (clear.and intact)⟩

theorem motor_plate_compliance (m c i : FactStatus) :
    (plateCondition.expected m c i = .established ↔
      m = .established ∧ c = .established ∧ i = .established) ∧
    (plateCondition.expected m c i = .negated ↔
      m = .negated ∨ c = .negated ∨ i = .negated) := by
  cases m <;> cases c <;> cases i <;> decide

/-- 第一项为定期检验义务，第二项为所列两件材料触发的检验机构应予检验的义务。
第二句沿用首句的车辆范围。本次是否自行上路送检单独记录，不影响两项义务。 -/
@[legal_model] def periodicInspection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 13 "1"
       "对登记后上道路行驶的机动车，应当依照法律、行政法规的规定，根据车辆用途、载客载货数量、使用年限等不同情况，定期进行安全技术检验。对提供机动车行驶证和机动车第三者责任强制保险单的，机动车安全技术检验机构应当予以检验"
     methods := [.literal]
     conclusion := "已登记且平时上道路行驶的机动车应定期检验。行驶证与强制保险单均提供时，检验机构应予检验。"
     scopeNote := "不计算检验日期或判断检验是否合格，不由材料不足推出可以拒检或附加条件。"
     externalFacts := ["是否登记、是否属于平时上道路行驶的机动车。",
       "本次是否自行上路送检。", "是否提供机动车行驶证、是否提供机动车第三者责任强制保险单。"] },
   fun registered roadUse _drivenToStation licence policy =>
     let periodic := registered.and roadUse
     (periodic, periodic.and (licence.and policy))⟩

theorem periodic_vehicle_scope (r roadUse trip l p : FactStatus) :
    ((periodicInspection.expected r roadUse trip l p).1 = .established ↔
      r = .established ∧ roadUse = .established) ∧
    ((periodicInspection.expected r roadUse trip l p).1 = .negated ↔
      r = .negated ∨ roadUse = .negated) := by
  cases r <;> cases roadUse <;> cases trip <;> cases l <;> cases p <;> decide

theorem inspection_station_trigger (r roadUse trip l p : FactStatus) :
    ((periodicInspection.expected r roadUse trip l p).2 = .established ↔
      r = .established ∧ roadUse = .established ∧ l = .established ∧ p = .established) ∧
    ((periodicInspection.expected r roadUse trip l p).2 = .negated ↔
      r = .negated ∨ roadUse = .negated ∨ l = .negated ∨ p = .negated) := by
  cases r <;> cases roadUse <;> cases trip <;> cases l <;> cases p <;> decide

/-- 申请时免检的车辆后来登记上路，材料未明也不消灭定期检验义务。 -/
theorem exempt_new_car_later_inspection (trip l p : FactStatus) :
    applicationInspection.expected .established .established .established .established = .negated ∧
    periodicInspection.expected .established .established trip l p = (.established, l.and p) := by
  cases trip <;> cases l <;> cases p <;> decide

/-- 区分达到报废标准与实际报废、注销。先判禁行，再核有无上路事实。 -/
@[legal_model] def retirementBan :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_044", "2021-04-29"⟩ 14 "3"
       "达到报废标准的机动车不得上道路行驶。"
     methods := [.literal]
     conclusion := "达到报废标准即禁行，实际驶上道路才构成本句所禁情形。"
     scopeNote := "不判断报废标准的具体内容、注销登记进度或处罚。"
     externalFacts := ["是否达到适用的报废标准、是否上道路行驶。"] },
   fun reached onRoad => (reached, reached.and onRoad)⟩

theorem retirement_road_use (s o : FactStatus) :
    (retirementBan.expected s o).1 = s ∧
    ((retirementBan.expected s o).2 = .established ↔ s = .established ∧ o = .established) ∧
    ((retirementBan.expected s o).2 = .negated ↔ s = .negated ∨ o = .negated) := by
  cases s <;> cases o <;> decide

/-- 即使仍有登记且号牌三项合规，也不能据此排除报废禁行。 -/
theorem registered_vehicle_still_barred (t p : FactStatus) :
    (temporaryPermit.expected .established t p).1 = .negated ∧
    plateCondition.expected .established .established .established = .established ∧
    retirementBan.expected .established .established = (.established, .established) := by
  cases t <;> cases p <;> decide

example : temporaryPermit.expected .negated .established .established =
    (.established, .negated) := rfl
example : applicationInspection.expected .established .established .established .undetermined =
    .undetermined := rfl
example : plateCondition.expected .established .established .negated = .negated := rfl
example : retirementBan.expected .established .negated = (.established, .negated) := rfl
-- 平板车送检或送检方式待核时，若额外要求本次自行上路，两项会误判为否或待核。
example : periodicInspection.expected .established .established .negated .established .established =
    (.established, .established) := rfl
example : periodicInspection.expected .established .established .undetermined .established .established =
    (.established, .established) := rfl
-- 对任意送检方式，仅保险单待核时不能将材料条件判为否。
example (trip : FactStatus) :
    periodicInspection.expected .established .established trip .established .undetermined =
    (.established, .undetermined) := rfl

-- 按条文次序同时锁定主引及每一项辅引的位置。
example :
    [temporaryPermit.reading, reviewInTime.reading, applicationInspection.reading,
     plateCondition.reading, periodicInspection.reading, retirementBan.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map fun s => (s.source.provision.article, s.source.provision.paragraph))) =
    [((8,"1"), []), ((9,"2"), []), ((10,"1"), []), ((11,"2"), []),
     ((13,"1"), []), ((14,"3"), [])] := rfl

/-! ### 第8条　登记制度适用于机动车，普通上路须先登记，临时通行另查牌证。
首项只标识登记制度下未登记的机动车，不把静置未登记认定为违法。登记指公安机关交通管理部门登记。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure RoadEntryFacts where
  motor : FactStatus := .undetermined
  ordinaryUse : FactStatus := .undetermined
  registered : FactStatus := .undetermined
  temporaryUse : FactStatus := .undetermined
  permit : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive RoadEntryPoint where
  | registrationMissing
  | ordinaryBreach
  | temporaryBreach
  deriving DecidableEq, Repr

@[legal_model] def roadEntryP1 : LegalModel (List RoadEntryPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 8) "1"
    "国家对机动车实行登记制度。机动车经公安机关交通管理部门登记后，方可上道路行驶。尚未登记的机动车，需要临时上道路行驶的，应当取得临时通行牌证。").literalModel
    "登记制度适用于机动车，普通上路须先登记，临时通行另查牌证。" "第8条第1款，问题顺序对应下列结果。"
    [.registrationMissing, .ordinaryBreach, .temporaryBreach]

@[legal_model] def roadEntryP1Terms : LegalModel.EnumerationMapping roadEntryP1 :=
  roadEntryP1.mapSingle
    "国家对机动车实行登记制度。机动车经公安机关交通管理部门登记后，方可上道路行驶。尚未登记的机动车，需要临时上道路行驶的，应当取得临时通行牌证。"

@[legal_model] def roadEntry : LegalModel (RoadEntryFacts → List FactStatus) :=
  ⟨{ source := roadEntryP1.reading.source
     methods := [.literal]
     supporting := []
     conclusion := "登记制度适用于机动车，普通上路须先登记，临时通行另查牌证。"
     scopeNote := "首项只标识登记制度下未登记的机动车，不把静置未登记认定为违法。登记指公安机关交通管理部门登记。" },
   fun x =>
     (roadEntryP1.expected).map fun
       | .registrationMissing => x.motor.and x.registered.not
       | .ordinaryBreach => x.ordinaryUse.and (x.motor.and x.registered.not)
       | .temporaryBreach => x.motor.and (temporaryPermit.expected x.registered x.temporaryUse x.permit).2⟩

theorem road_entry_results (x : RoadEntryFacts) :
    roadEntry.expected x =
      [x.motor.and x.registered.not,
       x.ordinaryUse.and (x.motor.and x.registered.not),
       x.motor.and (temporaryPermit.expected x.registered x.temporaryUse x.permit).2] := by rfl

example : (roadEntry.expected {motor := .established, ordinaryUse := .established, registered := .negated})[1]? =
    some .established := by decide
example : (roadEntry.expected {motor := .established, ordinaryUse := .established, registered := .established})[1]? =
    some .negated := by decide
example : (roadEntry.expected {
    motor := .established,
    registered := .negated,
    temporaryUse := .established,
    permit := .negated})[2]? =
    some .established := by decide

example :
    [roadEntryP1.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(8, "1")] := rfl

/-! ### 第9条　五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。
已受理申请，第一项核整体齐备，分项依次核缺身份、缺来历、合格或进口、完税或免税、缺其他材料。材料指相应有效凭证，无法定其他材料时视为齐备。审查日数沿用已完成口径。式样逐件核国务院公安部门规定、监制及其他主体越权。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure RegistrationFileFacts where
  identity : FactStatus := .undetermined
  origin : FactStatus := .undetermined
  factory : FactStatus := .undetermined
  imported : FactStatus := .undetermined
  tax : FactStatus := .undetermined
  exempt : FactStatus := .undetermined
  otherComplete : FactStatus := .undetermined
  days : Option Nat := none
  trafficAuthority : FactStatus := .undetermined
  issuesPlate : FactStatus := .undetermined
  demandsOther : FactStatus := .undetermined
  statutoryException : FactStatus := .undetermined
  setsDesign : FactStatus := .undetermined
  supervisesProduction : FactStatus := .undetermined
  ministry : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive RegistrationFilePoint where
  | complete
  | identityDefect
  | originDefect
  | manufactureOrImport
  | purchaseTax
  | otherDefect
  | timely
  | issueCertificatePlateLicence
  | explainRefusal
  | illegalIssue
  | illegalDemand
  | designAuthority
  | productionAuthority
  | ministryGap
  deriving DecidableEq, Repr

@[legal_model] def registrationFileP1 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1"
    "申请机动车登记，应当提交以下证明、凭证：").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款，问题顺序对应下列结果。"
    [.complete]

@[legal_model] def registrationFileP1Terms : LegalModel.EnumerationMapping registrationFileP1 :=
  registrationFileP1.mapSingle
    "申请机动车登记，应当提交以下证明、凭证："

@[legal_model] def registrationFileP1Item1 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1.1"
    "（一）机动车所有人的身份证明；").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款第1项，问题顺序对应下列结果。"
    [.identityDefect]

@[legal_model] def registrationFileP1Item1Terms : LegalModel.EnumerationMapping registrationFileP1Item1 :=
  registrationFileP1Item1.mapSingle
    "（一）机动车所有人的身份证明；"

@[legal_model] def registrationFileP1Item2 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1.2"
    "（二）机动车来历证明；").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款第2项，问题顺序对应下列结果。"
    [.originDefect]

@[legal_model] def registrationFileP1Item2Terms : LegalModel.EnumerationMapping registrationFileP1Item2 :=
  registrationFileP1Item2.mapSingle
    "（二）机动车来历证明；"

@[legal_model] def registrationFileP1Item3 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1.3"
    "（三）机动车整车出厂合格证明或者进口机动车进口凭证；").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款第3项，问题顺序对应下列结果。"
    [.manufactureOrImport]

@[legal_model] def registrationFileP1Item3Terms : LegalModel.EnumerationMapping registrationFileP1Item3 :=
  registrationFileP1Item3.mapSingle
    "（三）机动车整车出厂合格证明或者进口机动车进口凭证；"

@[legal_model] def registrationFileP1Item4 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1.4"
    "（四）车辆购置税的完税证明或者免税凭证；").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款第4项，问题顺序对应下列结果。"
    [.purchaseTax]

@[legal_model] def registrationFileP1Item4Terms : LegalModel.EnumerationMapping registrationFileP1Item4 :=
  registrationFileP1Item4.mapSingle
    "（四）车辆购置税的完税证明或者免税凭证；"

@[legal_model] def registrationFileP1Item5 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "1.5"
    "（五）法律、行政法规规定应当在机动车登记时提交的其他证明、凭证。").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第1款第5项，问题顺序对应下列结果。"
    [.otherDefect]

@[legal_model] def registrationFileP1Item5Terms : LegalModel.EnumerationMapping registrationFileP1Item5 :=
  registrationFileP1Item5.mapSingle
    "（五）法律、行政法规规定应当在机动车登记时提交的其他证明、凭证。"

@[legal_model] def registrationFileP2 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "2"
    "公安机关交通管理部门应当自受理申请之日起五个工作日内完成机动车登记审查工作，对符合前款规定条件的，应当发放机动车登记证书、号牌和行驶证；对不符合前款规定条件的，应当向申请人说明不予登记的理由。").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第2款，问题顺序对应下列结果。"
    [.timely, .issueCertificatePlateLicence, .explainRefusal]

@[legal_model] def registrationFileP2Terms : LegalModel.EnumerationMapping registrationFileP2 :=
  registrationFileP2.mapSingle
    "公安机关交通管理部门应当自受理申请之日起五个工作日内完成机动车登记审查工作，对符合前款规定条件的，应当发放机动车登记证书、号牌和行驶证；对不符合前款规定条件的，应当向申请人说明不予登记的理由。"

@[legal_model] def registrationFileP3 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "3"
    "公安机关交通管理部门以外的任何单位或者个人不得发放机动车号牌或者要求机动车悬挂其他号牌，本法另有规定的除外。").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第3款，问题顺序对应下列结果。"
    [.illegalIssue, .illegalDemand]

@[legal_model] def registrationFileP3Terms : LegalModel.EnumerationMapping registrationFileP3 :=
  registrationFileP3.mapSingle
    "公安机关交通管理部门以外的任何单位或者个人不得发放机动车号牌或者要求机动车悬挂其他号牌，本法另有规定的除外。"

@[legal_model] def registrationFileP4 : LegalModel (List RegistrationFilePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 9) "4"
    "机动车登记证书、号牌、行驶证的式样由国务院公安部门规定并监制。").literalModel
    "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。" "第9条第4款，问题顺序对应下列结果。"
    [.designAuthority, .productionAuthority, .ministryGap]

@[legal_model] def registrationFileP4Terms : LegalModel.EnumerationMapping registrationFileP4 :=
  registrationFileP4.mapSingle
    "机动车登记证书、号牌、行驶证的式样由国务院公安部门规定并监制。"

@[legal_model] def registrationFile : LegalModel (RegistrationFileFacts → List FactStatus) :=
  ⟨{ source := registrationFileP1.reading.source
     methods := [.literal]
     supporting := [⟨registrationFileP1Item1.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP1Item2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP1Item3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP1Item4.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP1Item5.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨registrationFileP4.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。"
     scopeNote := "已受理申请，第一项核整体齐备，分项依次核缺身份、缺来历、合格或进口、完税或免税、缺其他材料。材料指相应有效凭证，无法定其他材料时视为齐备。审查日数沿用已完成口径。式样逐件核国务院公安部门规定、监制及其他主体越权。" },
   fun x =>
     let file := (x.identity.and x.origin).and
       (((x.factory.or x.imported).and (x.tax.or x.exempt)).and x.otherComplete)
     let outside := x.trafficAuthority.not.and x.statutoryException.not
     (registrationFileP1.expected ++
      registrationFileP1Item1.expected ++
      registrationFileP1Item2.expected ++
      registrationFileP1Item3.expected ++
      registrationFileP1Item4.expected ++
      registrationFileP1Item5.expected ++
      registrationFileP2.expected ++
      registrationFileP3.expected ++
      registrationFileP4.expected).map fun
       | .complete => file
       | .identityDefect => x.identity.not
       | .originDefect => x.origin.not
       | .manufactureOrImport => x.factory.or x.imported
       | .purchaseTax => x.tax.or x.exempt
       | .otherDefect => x.otherComplete.not
       | .timely => reviewInTime.expected x.days
       | .issueCertificatePlateLicence => file
       | .explainRefusal => file.not
       | .illegalIssue => outside.and x.issuesPlate
       | .illegalDemand => outside.and x.demandsOther
       | .designAuthority => x.setsDesign.and x.ministry.not
       | .productionAuthority => x.supervisesProduction.and x.ministry.not
       | .ministryGap => x.ministry.and (x.setsDesign.and x.supervisesProduction).not⟩

theorem registration_file_results (x : RegistrationFileFacts) :
    registrationFile.expected x =
      let file := (x.identity.and x.origin).and
        (((x.factory.or x.imported).and (x.tax.or x.exempt)).and x.otherComplete)
      let outside := x.trafficAuthority.not.and x.statutoryException.not
      [file,
       x.identity.not,
       x.origin.not,
       x.factory.or x.imported,
       x.tax.or x.exempt,
       x.otherComplete.not,
       reviewInTime.expected x.days,
       file,
       file.not,
       outside.and x.issuesPlate,
       outside.and x.demandsOther,
       x.setsDesign.and x.ministry.not,
       x.supervisesProduction.and x.ministry.not,
       x.ministry.and (x.setsDesign.and x.supervisesProduction).not] := by rfl

example : (registrationFile.expected {
    identity := .established,
    origin := .established,
    factory := .negated,
    imported := .established,
    tax := .negated,
    exempt := .established,
    otherComplete := .established})[0]? =
    some .established := by decide
example : (registrationFile.expected {
    identity := .established,
    origin := .established,
    factory := .negated,
    imported := .negated})[8]? =
    some .established := by decide
example : (registrationFile.expected {
    trafficAuthority := .negated,
    issuesPlate := .established,
    statutoryException := .established})[9]? =
    some .negated := by decide
example : (registrationFile.expected {
    trafficAuthority := .negated,
    issuesPlate := .established,
    statutoryException := .negated})[9]? =
    some .established := by decide
example : (registrationFile.expected {setsDesign := .established, ministry := .negated})[11]? =
    some .established := by decide

example :
    [registrationFileP1.reading,
     registrationFileP1Item1.reading,
     registrationFileP1Item2.reading,
     registrationFileP1Item3.reading,
     registrationFileP1Item4.reading,
     registrationFileP1Item5.reading,
     registrationFileP2.reading,
     registrationFileP3.reading,
     registrationFileP4.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(9, "1"), (9, "1.1"), (9, "1.2"), (9, "1.3"), (9, "1.4"), (9, "1.5"), (9, "2"), (9, "3"), (9, "4")] := rfl

/-! ### 第10条　登记准入的安全标准独立于申请时免检。
在申请登记场景中核准予登记与国家安全技术标准的冲突，不由检验豁免推定达标。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure SafetyAdmissionFacts where
  approved : FactStatus := .undetermined
  meetsStandard : FactStatus := .undetermined
  recognized : FactStatus := .undetermined
  newCar : FactStatus := .undetermined
  passed : FactStatus := .undetermined
  certified : FactStatus := .undetermined
  inspected : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive SafetyAdmissionPoint where
  | unsafeApproval
  | inspectionDue
  | inspectionMissing
  deriving DecidableEq, Repr

@[legal_model] def safetyAdmissionP1 : LegalModel (List SafetyAdmissionPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 10) "1"
    "准予登记的机动车应当符合机动车国家安全技术标准。申请机动车登记时，应当接受对该机动车的安全技术检验。但是，经国家机动车产品主管部门依据机动车国家安全技术标准认定的企业生产的机动车型，该车型的新车在出厂时经检验符合机动车国家安全技术标准，获得检验合格证的，免予安全技术检验。").literalModel
    "登记准入的安全标准独立于申请时免检。" "第10条第1款，问题顺序对应下列结果。"
    [.unsafeApproval, .inspectionDue, .inspectionMissing]

@[legal_model] def safetyAdmissionP1Terms : LegalModel.EnumerationMapping safetyAdmissionP1 :=
  safetyAdmissionP1.mapSingle
    "准予登记的机动车应当符合机动车国家安全技术标准。申请机动车登记时，应当接受对该机动车的安全技术检验。但是，经国家机动车产品主管部门依据机动车国家安全技术标准认定的企业生产的机动车型，该车型的新车在出厂时经检验符合机动车国家安全技术标准，获得检验合格证的，免予安全技术检验。"

@[legal_model] def safetyAdmission : LegalModel (SafetyAdmissionFacts → List FactStatus) :=
  ⟨{ source := safetyAdmissionP1.reading.source
     methods := [.literal]
     supporting := []
     conclusion := "登记准入的安全标准独立于申请时免检。"
     scopeNote := "在申请登记场景中核准予登记与国家安全技术标准的冲突，不由检验豁免推定达标。" },
   fun x =>
     let due := applicationInspection.expected x.recognized x.newCar x.passed x.certified
     (safetyAdmissionP1.expected).map fun
       | .unsafeApproval => x.approved.and x.meetsStandard.not
       | .inspectionDue => due
       | .inspectionMissing => due.and x.inspected.not⟩

theorem safety_admission_results (x : SafetyAdmissionFacts) :
    safetyAdmission.expected x =
      let due := applicationInspection.expected x.recognized x.newCar x.passed x.certified
      [x.approved.and x.meetsStandard.not,
       due,
       due.and x.inspected.not] := by rfl

example : (safetyAdmission.expected {
    approved := .established,
    meetsStandard := .negated,
    recognized := .established,
    newCar := .established,
    passed := .established,
    certified := .established})[0]? =
    some .established := by decide
example : (safetyAdmission.expected {
    recognized := .established,
    newCar := .established,
    passed := .established,
    certified := .established})[1]? =
    some .negated := by decide
example : (safetyAdmission.expected {
    recognized := .established,
    newCar := .established,
    passed := .established,
    certified := .negated})[1]? =
    some .established := by decide

example :
    [safetyAdmissionP1.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(10, "1")] := rfl

/-! ### 第11条　核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。
第一项的悬挂指实际悬挂，第二项另核规定方式。故意作用于遮挡和污损。收缴扣留不限单位或个人。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure PlateUseFacts where
  driving : FactStatus := .undetermined
  mounted : FactStatus := .undetermined
  inspectionMark : FactStatus := .undetermined
  insuranceMark : FactStatus := .undetermined
  licence : FactStatus := .undetermined
  proper : FactStatus := .undetermined
  clear : FactStatus := .undetermined
  intact : FactStatus := .undetermined
  intentional : FactStatus := .undetermined
  covered : FactStatus := .undetermined
  defaced : FactStatus := .undetermined
  confiscated : FactStatus := .undetermined
  detained : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive PlateUsePoint where
  | roadBreach
  | condition
  | interference
  | seizure
  deriving DecidableEq, Repr

@[legal_model] def plateUseP1 : LegalModel (List PlateUsePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 11) "1"
    "驾驶机动车上道路行驶，应当悬挂机动车号牌，放置检验合格标志、保险标志，并随车携带机动车行驶证。").literalModel
    "核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。" "第11条第1款，问题顺序对应下列结果。"
    [.roadBreach]

@[legal_model] def plateUseP1Terms : LegalModel.EnumerationMapping plateUseP1 :=
  plateUseP1.mapSingle
    "驾驶机动车上道路行驶，应当悬挂机动车号牌，放置检验合格标志、保险标志，并随车携带机动车行驶证。"

@[legal_model] def plateUseP2 : LegalModel (List PlateUsePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 11) "2"
    "机动车号牌应当按照规定悬挂并保持清晰、完整，不得故意遮挡、污损。").literalModel
    "核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。" "第11条第2款，问题顺序对应下列结果。"
    [.condition, .interference]

@[legal_model] def plateUseP2Terms : LegalModel.EnumerationMapping plateUseP2 :=
  plateUseP2.mapSingle
    "机动车号牌应当按照规定悬挂并保持清晰、完整，不得故意遮挡、污损。"

@[legal_model] def plateUseP3 : LegalModel (List PlateUsePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 11) "3"
    "任何单位和个人不得收缴、扣留机动车号牌。").literalModel
    "核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。" "第11条第3款，问题顺序对应下列结果。"
    [.seizure]

@[legal_model] def plateUseP3Terms : LegalModel.EnumerationMapping plateUseP3 :=
  plateUseP3.mapSingle
    "任何单位和个人不得收缴、扣留机动车号牌。"

@[legal_model] def plateUse : LegalModel (PlateUseFacts → List FactStatus) :=
  ⟨{ source := plateUseP1.reading.source
     methods := [.literal]
     supporting := [⟨plateUseP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨plateUseP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。"
     scopeNote := "第一项的悬挂指实际悬挂，第二项另核规定方式。故意作用于遮挡和污损。收缴扣留不限单位或个人。" },
   fun x =>
     (plateUseP1.expected ++
      plateUseP2.expected ++
      plateUseP3.expected).map fun
       | .roadBreach => x.driving.and (x.mounted.and (x.inspectionMark.and (x.insuranceMark.and x.licence))).not
       | .condition => plateCondition.expected x.proper x.clear x.intact
       | .interference => x.intentional.and (x.covered.or x.defaced)
       | .seizure => x.confiscated.or x.detained⟩

theorem plate_use_results (x : PlateUseFacts) :
    plateUse.expected x =
      [x.driving.and (x.mounted.and (x.inspectionMark.and (x.insuranceMark.and x.licence))).not,
       plateCondition.expected x.proper x.clear x.intact,
       x.intentional.and (x.covered.or x.defaced),
       x.confiscated.or x.detained] := by rfl

example : (plateUse.expected {driving := .established, insuranceMark := .negated})[0]? =
    some .established := by decide
example : (plateUse.expected {
    driving := .established,
    mounted := .established,
    inspectionMark := .established,
    insuranceMark := .established,
    licence := .established})[0]? =
    some .negated := by decide
example : (plateUse.expected {intentional := .negated, covered := .established})[2]? =
    some .negated := by decide
example : (plateUse.expected {intentional := .established, covered := .established})[2]? =
    some .established := by decide
example : (plateUse.expected {confiscated := .negated, detained := .established})[3]? =
    some .established := by decide

example :
    [plateUseP1.reading,
     plateUseP2.reading,
     plateUseP3.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(11, "1"), (11, "2"), (11, "3")] := rfl

/-! ### 第13条　区分检验周期、受检、发标、社会化、指定场所限制及收费标准。
周期依法律、行政法规，核用途、载客载货数量和年限等因素，不自定周期。交管发标沿用首句车辆范围。办法核国务院，收费以国务院价格主管部门核定的本次应收额（分）比较。维修保养指要求到指定地点。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure InspectionPracticeFacts where
  registered : FactStatus := .undetermined
  road : FactStatus := .undetermined
  trip : FactStatus := .undetermined
  licence : FactStatus := .undetermined
  policy : FactStatus := .undetermined
  statutorySchedule : FactStatus := .undetermined
  useConsidered : FactStatus := .undetermined
  capacityConsidered : FactStatus := .undetermined
  ageConsidered : FactStatus := .undetermined
  extraConditions : FactStatus := .undetermined
  meetsStandard : FactStatus := .undetermined
  motorInspection : FactStatus := .undetermined
  socialized : FactStatus := .undetermined
  setsMeasures : FactStatus := .undetermined
  stateCouncil : FactStatus := .undetermined
  unit : FactStatus := .undetermined
  requiresSite : FactStatus := .undetermined
  trafficAuthority : FactStatus := .undetermined
  station : FactStatus := .undetermined
  requiresRepair : FactStatus := .undetermined
  requiresService : FactStatus := .undetermined
  charges : FactStatus := .undetermined
  approvedRate : Option Nat := none
  charged : Option Nat := none

@[legal_model, legal_non_action] inductive InspectionPracticePoint where
  | periodic
  | scheduleFault
  | stationDuty
  | extraBreach
  | issueMark
  | socializationGap
  | wrongRuleMaker
  | forcedInspectionSite
  | forcedServiceSite
  | feeDeviation
  deriving DecidableEq, Repr

@[legal_model] def inspectionPracticeP1 : LegalModel (List InspectionPracticePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 13) "1"
    "对登记后上道路行驶的机动车，应当依照法律、行政法规的规定，根据车辆用途、载客载货数量、使用年限等不同情况，定期进行安全技术检验。对提供机动车行驶证和机动车第三者责任强制保险单的，机动车安全技术检验机构应当予以检验，任何单位不得附加其他条件。对符合机动车国家安全技术标准的，公安机关交通管理部门应当发给检验合格标志。").literalModel
    "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。" "第13条第1款，问题顺序对应下列结果。"
    [.periodic, .scheduleFault, .stationDuty, .extraBreach, .issueMark]

@[legal_model] def inspectionPracticeP1Terms : LegalModel.EnumerationMapping inspectionPracticeP1 :=
  inspectionPracticeP1.mapSingle
    "对登记后上道路行驶的机动车，应当依照法律、行政法规的规定，根据车辆用途、载客载货数量、使用年限等不同情况，定期进行安全技术检验。对提供机动车行驶证和机动车第三者责任强制保险单的，机动车安全技术检验机构应当予以检验，任何单位不得附加其他条件。对符合机动车国家安全技术标准的，公安机关交通管理部门应当发给检验合格标志。"

@[legal_model] def inspectionPracticeP2 : LegalModel (List InspectionPracticePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 13) "2"
    "对机动车的安全技术检验实行社会化。具体办法由国务院规定。").literalModel
    "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。" "第13条第2款，问题顺序对应下列结果。"
    [.socializationGap, .wrongRuleMaker]

@[legal_model] def inspectionPracticeP2Terms : LegalModel.EnumerationMapping inspectionPracticeP2 :=
  inspectionPracticeP2.mapSingle
    "对机动车的安全技术检验实行社会化。具体办法由国务院规定。"

@[legal_model] def inspectionPracticeP3 : LegalModel (List InspectionPracticePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 13) "3"
    "机动车安全技术检验实行社会化的地方，任何单位不得要求机动车到指定的场所进行检验。").literalModel
    "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。" "第13条第3款，问题顺序对应下列结果。"
    [.forcedInspectionSite]

@[legal_model] def inspectionPracticeP3Terms : LegalModel.EnumerationMapping inspectionPracticeP3 :=
  inspectionPracticeP3.mapSingle
    "机动车安全技术检验实行社会化的地方，任何单位不得要求机动车到指定的场所进行检验。"

@[legal_model] def inspectionPracticeP4 : LegalModel (List InspectionPracticePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 13) "4"
    "公安机关交通管理部门、机动车安全技术检验机构不得要求机动车到指定的场所进行维修、保养。").literalModel
    "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。" "第13条第4款，问题顺序对应下列结果。"
    [.forcedServiceSite]

@[legal_model] def inspectionPracticeP4Terms : LegalModel.EnumerationMapping inspectionPracticeP4 :=
  inspectionPracticeP4.mapSingle
    "公安机关交通管理部门、机动车安全技术检验机构不得要求机动车到指定的场所进行维修、保养。"

@[legal_model] def inspectionPracticeP5 : LegalModel (List InspectionPracticePoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 13) "5"
    "机动车安全技术检验机构对机动车检验收取费用，应当严格执行国务院价格主管部门核定的收费标准。").literalModel
    "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。" "第13条第5款，问题顺序对应下列结果。"
    [.feeDeviation]

@[legal_model] def inspectionPracticeP5Terms : LegalModel.EnumerationMapping inspectionPracticeP5 :=
  inspectionPracticeP5.mapSingle
    "机动车安全技术检验机构对机动车检验收取费用，应当严格执行国务院价格主管部门核定的收费标准。"

@[legal_model] def inspectionPractice : LegalModel (InspectionPracticeFacts → List FactStatus) :=
  ⟨{ source := inspectionPracticeP1.reading.source
     methods := [.literal]
     supporting := [⟨inspectionPracticeP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨inspectionPracticeP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨inspectionPracticeP4.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨inspectionPracticeP5.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "区分检验周期、受检、发标、社会化、指定场所限制及收费标准。"
     scopeNote := "周期依法律、行政法规，核用途、载客载货数量和年限等因素，不自定周期。交管发标沿用首句车辆范围。办法核国务院，收费以国务院价格主管部门核定的本次应收额（分）比较。维修保养指要求到指定地点。" },
   fun x =>
     let duties := periodicInspection.expected x.registered x.road x.trip x.licence x.policy
     let schedule := x.statutorySchedule.and
       (x.useConsidered.and (x.capacityConsidered.and x.ageConsidered))
     let deviation : FactStatus := match x.approvedRate, x.charged with
       | some rate, some paid => .ofBool (decide (paid ≠ rate))
       | _, _ => .undetermined
     (inspectionPracticeP1.expected ++
      inspectionPracticeP2.expected ++
      inspectionPracticeP3.expected ++
      inspectionPracticeP4.expected ++
      inspectionPracticeP5.expected).map fun
       | .periodic => duties.1
       | .scheduleFault => duties.1.and schedule.not
       | .stationDuty => duties.2
       | .extraBreach => duties.2.and (x.unit.and x.extraConditions)
       | .issueMark => duties.1.and x.meetsStandard
       | .socializationGap => x.motorInspection.and x.socialized.not
       | .wrongRuleMaker => x.setsMeasures.and x.stateCouncil.not
       | .forcedInspectionSite => x.socialized.and (x.unit.and x.requiresSite)
       | .forcedServiceSite => (x.trafficAuthority.or x.station).and (x.requiresRepair.or x.requiresService)
       | .feeDeviation => (x.station.and x.charges).and deviation⟩

theorem inspection_practice_results (x : InspectionPracticeFacts) :
    inspectionPractice.expected x =
      let duties := periodicInspection.expected x.registered x.road x.trip x.licence x.policy
      let schedule := x.statutorySchedule.and
        (x.useConsidered.and (x.capacityConsidered.and x.ageConsidered))
      let deviation : FactStatus := match x.approvedRate, x.charged with
        | some rate, some paid => .ofBool (decide (paid ≠ rate))
        | _, _ => .undetermined
      [duties.1,
       duties.1.and schedule.not,
       duties.2,
       duties.2.and (x.unit.and x.extraConditions),
       duties.1.and x.meetsStandard,
       x.motorInspection.and x.socialized.not,
       x.setsMeasures.and x.stateCouncil.not,
       x.socialized.and (x.unit.and x.requiresSite),
       (x.trafficAuthority.or x.station).and (x.requiresRepair.or x.requiresService),
       (x.station.and x.charges).and deviation] := by rfl

example : (inspectionPractice.expected {registered := .established, road := .established, ageConsidered := .negated})[1]? =
    some .established := by decide
example : (inspectionPractice.expected {
    registered := .established,
    road := .established,
    licence := .established,
    policy := .established,
    extraConditions := .established,
    unit := .established})[3]? =
    some .established := by decide
example : (inspectionPractice.expected {registered := .established, road := .established, meetsStandard := .established})[4]? =
    some .established := by decide
example : (inspectionPractice.expected {motorInspection := .established, socialized := .negated})[5]? =
    some .established := by decide
example : (inspectionPractice.expected {setsMeasures := .established, stateCouncil := .negated})[6]? =
    some .established := by decide
example : (inspectionPractice.expected {socialized := .negated, unit := .established, requiresSite := .established})[7]? =
    some .negated := by decide
example : (inspectionPractice.expected {socialized := .established, unit := .established, requiresSite := .established})[7]? =
    some .established := by decide
example : (inspectionPractice.expected {socialized := .negated, station := .established, requiresService := .established})[8]? =
    some .established := by decide
example : (inspectionPractice.expected {
    station := .established,
    charges := .established,
    approvedRate := some 100,
    charged := some 100})[9]? =
    some .negated := by decide
example : (inspectionPractice.expected {
    station := .established,
    charges := .established,
    approvedRate := some 100,
    charged := some 101})[9]? =
    some .established := by decide

example :
    [inspectionPracticeP1.reading,
     inspectionPracticeP2.reading,
     inspectionPracticeP3.reading,
     inspectionPracticeP4.reading,
     inspectionPracticeP5.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(13, "1"), (13, "2"), (13, "3"), (13, "4"), (13, "5")] := rfl

/-! ### 第14条　强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。
标准制度与单车分开核实。大型客车、大型货车及其他营运车辆实际报废后须在交管部门监督下解体。
以下枚举为核对问题。结果按款项顺序排列，未提供的事实保留待核。 -/

@[legal_model] structure ScrapProcessFacts where
  motorScheme : FactStatus := .undetermined
  mandatory : FactStatus := .undetermined
  safetyBased : FactStatus := .undetermined
  useBased : FactStatus := .undetermined
  mustScrap : FactStatus := .undetermined
  timelyCancellation : FactStatus := .undetermined
  reached : FactStatus := .undetermined
  onRoad : FactStatus := .undetermined
  scrapped : FactStatus := .undetermined
  largePassenger : FactStatus := .undetermined
  largeFreight : FactStatus := .undetermined
  otherCommercial : FactStatus := .undetermined
  dismantled : FactStatus := .undetermined
  supervised : FactStatus := .undetermined

@[legal_model, legal_non_action] inductive ScrapProcessPoint where
  | schemeGap
  | cancellationGap
  | roadBreach
  | dismantlingDue
  | dismantlingGap
  deriving DecidableEq, Repr

@[legal_model] def scrapProcessP1 : LegalModel (List ScrapProcessPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 14) "1"
    "国家实行机动车强制报废制度，根据机动车的安全技术状况和不同用途，规定不同的报废标准。").literalModel
    "强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。" "第14条第1款，问题顺序对应下列结果。"
    [.schemeGap]

@[legal_model] def scrapProcessP1Terms : LegalModel.EnumerationMapping scrapProcessP1 :=
  scrapProcessP1.mapSingle
    "国家实行机动车强制报废制度，根据机动车的安全技术状况和不同用途，规定不同的报废标准。"

@[legal_model] def scrapProcessP2 : LegalModel (List ScrapProcessPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 14) "2"
    "应当报废的机动车必须及时办理注销登记。").literalModel
    "强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。" "第14条第2款，问题顺序对应下列结果。"
    [.cancellationGap]

@[legal_model] def scrapProcessP2Terms : LegalModel.EnumerationMapping scrapProcessP2 :=
  scrapProcessP2.mapSingle
    "应当报废的机动车必须及时办理注销登记。"

@[legal_model] def scrapProcessP3 : LegalModel (List ScrapProcessPoint) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_044", "2021-04-29"⟩ (.ordinary 14) "3"
    "达到报废标准的机动车不得上道路行驶。报废的大型客、货车及其他营运车辆应当在公安机关交通管理部门的监督下解体。").literalModel
    "强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。" "第14条第3款，问题顺序对应下列结果。"
    [.roadBreach, .dismantlingDue, .dismantlingGap]

@[legal_model] def scrapProcessP3Terms : LegalModel.EnumerationMapping scrapProcessP3 :=
  scrapProcessP3.mapSingle
    "达到报废标准的机动车不得上道路行驶。报废的大型客、货车及其他营运车辆应当在公安机关交通管理部门的监督下解体。"

@[legal_model] def scrapProcess : LegalModel (ScrapProcessFacts → List FactStatus) :=
  ⟨{ source := scrapProcessP1.reading.source
     methods := [.literal]
     supporting := [⟨scrapProcessP2.reading.source, .relatedProvision, "同条配套条件及效果。"⟩,
       ⟨scrapProcessP3.reading.source, .relatedProvision, "同条配套条件及效果。"⟩]
     conclusion := "强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。"
     scopeNote := "标准制度与单车分开核实。大型客车、大型货车及其他营运车辆实际报废后须在交管部门监督下解体。" },
   fun x =>
     let covered := x.scrapped.and (x.largePassenger.or (x.largeFreight.or x.otherCommercial))
     (scrapProcessP1.expected ++
      scrapProcessP2.expected ++
      scrapProcessP3.expected).map fun
       | .schemeGap => x.motorScheme.and (x.mandatory.and (x.safetyBased.and x.useBased)).not
       | .cancellationGap => x.mustScrap.and x.timelyCancellation.not
       | .roadBreach => (retirementBan.expected x.reached x.onRoad).2
       | .dismantlingDue => covered
       | .dismantlingGap => covered.and (x.dismantled.and x.supervised).not⟩

theorem scrap_process_results (x : ScrapProcessFacts) :
    scrapProcess.expected x =
      let covered := x.scrapped.and (x.largePassenger.or (x.largeFreight.or x.otherCommercial))
      [x.motorScheme.and (x.mandatory.and (x.safetyBased.and x.useBased)).not,
       x.mustScrap.and x.timelyCancellation.not,
       (retirementBan.expected x.reached x.onRoad).2,
       covered,
       covered.and (x.dismantled.and x.supervised).not] := by rfl

example : (scrapProcess.expected {
    motorScheme := .established,
    mandatory := .established,
    safetyBased := .established,
    useBased := .negated})[0]? =
    some .established := by decide
example : (scrapProcess.expected {mustScrap := .established, timelyCancellation := .negated})[1]? =
    some .established := by decide
example : (scrapProcess.expected {
    scrapped := .established,
    largePassenger := .negated,
    largeFreight := .negated,
    otherCommercial := .negated})[3]? =
    some .negated := by decide
example : (scrapProcess.expected {
    scrapped := .established,
    largeFreight := .established,
    dismantled := .established,
    supervised := .negated})[4]? =
    some .established := by decide
example : (scrapProcess.expected {
    scrapped := .established,
    largeFreight := .established,
    dismantled := .established,
    supervised := .established})[4]? =
    some .negated := by decide

example :
    [scrapProcessP1.reading,
     scrapProcessP2.reading,
     scrapProcessP3.reading].map
      (fun r => (r.source.provision.article, r.source.provision.paragraph)) =
    [(14, "1"), (14, "2"), (14, "3")] := rfl

end CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration
