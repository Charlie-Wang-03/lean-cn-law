import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》许可决定和监督检查手续
2013-06-29 通过，2014-01-01 施行。第58至60条、第62至67条选定规则。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

先核许可障碍和决定手续，再核设备监管、异地重复要求及单次检查。
范围参数核定主管部门及业务范围。冲突证据须在相应事实处报未定。
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.LicensingAndSupervision
open CnLaw CnLaw.Organization

/-- 只有主体和业务均在本条范围内，才能对该案作肯定或否定判断。 -/
@[legal_model] def inScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 条件、程序、安全技术规范的符合情况分开取证。 -/
@[legal_model] def grantBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 58 "1"
        "负责特种设备安全监督管理的部门实施本法规定的许可工作，应当依照本法和其他有关法律、行政法规规定的条件和程序以及安全技术规范的要求进行审查；不符合规定的，不得许可。"
     methods := [.literal]
     conclusion := "任一适用要求明确不符合即不得许可。全部符合只排除此项障碍。"
     scopeNote := "限主管部门办理本法许可，不评价实际审查动作或推定已经许可。"
     externalFacts := ["主体与事项，依法适用的条件、程序及安全技术规范各自是否符合。"] },
   fun scope conditions procedure technical =>
     inScope scope ((conditions.and procedure).and technical).not⟩

theorem equipment_grant_bar_cases (s c p t : FactStatus) :
    grantBar.expected s c p t =
      if s ≠ .established then .undetermined
      else if c = .negated ∨ p = .negated ∨ t = .negated then .established
      else if c = .established ∧ p = .established ∧ t = .established then .negated
      else .undetermined := by
  cases s <;> cases c <;> cases p <;> cases t <;> decide

/-- 对已作出的决定分别核期限、书面说明理由义务和该义务的违反。 -/
@[legal_model] def decisionCheck :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 59 "1"
        "负责特种设备安全监督管理的部门在办理本法规定的许可时，其受理、审查、许可的程序必须公开，并应当自受理申请之日起三十日内，作出许可或者不予许可的决定；不予许可的，应当书面向申请人说明理由。"
     methods := [.literal]
     conclusion := "准予与不予均受三十日限制。不予许可才触发向申请人书面说明理由的义务。"
     scopeNote := "仅核受理后已作决定的案件，程序公开另核。未核定日数不阻断理由判断。"
     assumptions := ["三十日内含第三十日。起算、扣除及顺延由外部依法核算。"]
     externalFacts := ["主管部门及案件范围，依法计入日数，是否不予许可，是否已向申请人书面说明理由。"] },
   fun scope days refused explained =>
     let timely := match days with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (n ≤ 30))
     (inScope scope timely, inScope scope refused, inScope scope (refused.and explained.not))⟩

theorem equipment_decision_days (n : Nat) (r e : FactStatus) :
    (decisionCheck.expected .established (some n) r e).1 =
      if n < 31 then .established else .negated := by
  simp only [decisionCheck, inScope, ite_true]
  by_cases h : n ≤ 30
  · simp [h, show n < 31 by omega, FactStatus.ofBool]
  · simp [h, show ¬ n < 31 by omega, FactStatus.ofBool]

theorem equipment_decision_endpoints (r e : FactStatus) :
    let check := fun d => (decisionCheck.expected .established d r e).1
    (check (some 29), check (some 30), check (some 31), check none) =
      (.established, .established, .negated, .undetermined) := rfl

theorem equipment_refusal_reasons (d : Option Nat) (r e : FactStatus) :
    (decisionCheck.expected .established d r e).2 =
      (r, if r = .negated ∨ e = .established then .negated
          else if r = .established ∧ e = .negated then .established else .undetermined) := by
  cases r <;> cases e <;> rfl

/-- 即使查明不得许可，也不能用这个结论替代实际不予许可的事实。 -/
theorem equipment_bar_without_refusal (p t : FactStatus) (d : Option Nat) :
    grantBar.expected .established .negated p t = .established ∧
    (decisionCheck.expected .established d .undetermined .negated).2 =
      (.undetermined, .undetermined) := by
  cases p <;> cases t <;> exact ⟨rfl, rfl⟩

/-- 同一设备上，建档及建立信息查询系统与及时督促报废分属两个触发条件。 -/
@[legal_model] def oversight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 60 "1"
        "负责特种设备安全监督管理的部门对依法办理使用登记的特种设备应当建立完整的监督管理档案和信息查询系统；对达到报废条件的特种设备，应当及时督促特种设备使用单位依法履行报废义务。"
     methods := [.literal]
     conclusion := "依法使用登记触发完整档案和信息查询系统要求。达到报废条件即须及时督促使用单位依法报废。"
     scopeNote := "依次核建档和查询系统义务、该组义务的违反、及时督促义务。督促是否及时另核。"
     externalFacts := ["主管范围，依法办理使用登记，达到报废条件，完整档案和信息查询系统是否分别建立。"] },
   fun scope registered scrap file system =>
     (inScope scope registered, inScope scope (registered.and (file.and system).not),
      inScope scope scrap)⟩

theorem equipment_oversight_triggers (r b f q : FactStatus) :
    oversight.expected .established r b f q =
      (r, (if r = .negated ∨ (f = .established ∧ q = .established) then .negated
           else if r = .established ∧ (f = .negated ∨ q = .negated) then .established
           else .undetermined), b) := by
  cases r <;> cases f <;> cases q <;> rfl

/-- 第62条第1款。依法履职的监管部门。违规整体外核，输出依次为书面指令与随后补发义务，不计算间隔。 -/
@[legal_model] def directive :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 62 "1"
        "负责特种设备安全监督管理的部门在依法履行职责过程中，发现违反本法规定和安全技术规范要求的行为或者特种设备存在事故隐患时，应当以书面形式发出特种设备安全监察指令，责令有关单位及时采取措施予以改正或者消除事故隐患。紧急情况下要求有关单位采取紧急处置措施的，应当随后补发特种设备安全监察指令。"
     methods := [.literal]
     conclusion := "发现规定的违规行为或事故隐患触发书面指令。紧急情况下已要求紧急处置另触发随后补发。"
     scopeNote := "依法履职的监管部门。违规整体外核，输出依次为书面指令与随后补发义务，不计算间隔。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor breach hazard emergency requested =>
     if actor = .established then
       (breach.or hazard, emergency.and requested)
     else (.undetermined, .undetermined)⟩

theorem directive_written_test (b h e r : FactStatus) :
    ((directive.expected .established b h e r).1 = .established ↔
      b = .established ∨ h = .established) ∧
    ((directive.expected .established b h e r).1 = .negated ↔
      b = .negated ∧ h = .negated) := by
  change (b.or h = _ ↔ _) ∧ (b.or h = _ ↔ _)
  cases b <;> cases h <;> decide

theorem directive_reissue_test (b h e r : FactStatus) :
    ((directive.expected .established b h e r).2 = .established ↔
      e = .established ∧ r = .established) ∧
    ((directive.expected .established b h e r).2 = .negated ↔
      e = .negated ∨ r = .negated) := by
  change (e.and r = _ ↔ _) ∧ (e.and r = _ ↔ _)
  cases e <;> cases r <;> decide

/-- 第63条第1款。首参核双方监管部门及依法履职场景。分别核上报与接报处理义务，不评价实际处置。 -/
@[legal_model] def escalation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 63 "1"
        "负责特种设备安全监督管理的部门在依法履行职责过程中，发现重大违法行为或者特种设备存在严重事故隐患时，应当责令有关单位立即停止违法行为、采取措施消除事故隐患，并及时向上级负责特种设备安全监督管理的部门报告。接到报告的负责特种设备安全监督管理的部门应当采取必要措施，及时予以处理。"
     methods := [.literal]
     conclusion := "重大违法或严重隐患触发及时上报。上级及时处理取决于实际接报，不能从应报推定。"
     scopeNote := "首参核双方监管部门及依法履职场景。分别核上报与接报处理义务，不评价实际处置。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor major serious received =>
     if actor = .established then
       (major.or serious, received)
     else (.undetermined, .undetermined)⟩

theorem escalation_report_test (m h r : FactStatus) :
    ((escalation.expected .established m h r).1 = .established ↔
      m = .established ∨ h = .established) ∧
    ((escalation.expected .established m h r).1 = .negated ↔
      m = .negated ∧ h = .negated) ∧
    (escalation.expected .established m h r).2 = r := by
  cases m <;> cases h <;> cases r <;> decide

/-- 已发现隐患且无重大违法，改变严重程度只改变上报条件。 -/
theorem hazard_directive_escalation (e r h : FactStatus) :
    directive.expected .established .negated .established e r =
      (.established, e.and r) ∧
    escalation.expected .established .negated h .undetermined =
      (h, .undetermined) := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- 第64条第1款。地方监管部门。就同一生产单位的许可、同一设备的检验分别核重复要求禁令。 -/
@[legal_model] def repeatBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 64 "1"
        "地方各级人民政府负责特种设备安全监督管理的部门不得要求已经依照本法规定在其他地方取得许可的特种设备生产单位重复取得许可，不得要求对已经依照本法规定在其他地方检验合格的特种设备重复进行检验。"
     methods := [.literal]
     conclusion := "两项禁止分别要求本法下已取得许可或检验合格，并且相应结果来自其他地方。"
     scopeNote := "地方监管部门。就同一生产单位的许可、同一设备的检验分别核重复要求禁令。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor licensed elsewhereLicensed passed elsewherePassed =>
     if actor = .established then
       (licensed.and elsewhereLicensed, passed.and elsewherePassed)
     else (.undetermined, .undetermined)⟩

theorem repeat_ban_components (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .established ↔
      l = .established ∧ a = .established) ∧
    ((repeatBan.expected .established l a p b).2 = .established ↔
      p = .established ∧ b = .established) := by
  exact ⟨FactStatus.and_eq_established_iff l a, FactStatus.and_eq_established_iff p b⟩

theorem repeat_ban_negated_iff (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .negated ↔
      l = .negated ∨ a = .negated) ∧
    ((repeatBan.expected .established l a p b).2 = .negated ↔
      p = .negated ∨ b = .negated) := by
  have neg (x y : FactStatus) :
      x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  exact ⟨neg l a, neg p b⟩

theorem repeat_ban_undetermined_iff (l a p b : FactStatus) :
    ((repeatBan.expected .established l a p b).1 = .undetermined ↔
      l ≠ .negated ∧ a ≠ .negated ∧ (l = .undetermined ∨ a = .undetermined)) ∧
    ((repeatBan.expected .established l a p b).2 = .undetermined ↔
      p ≠ .negated ∧ b ≠ .negated ∧ (p = .undetermined ∨ b = .undetermined)) := by
  have pending (x y : FactStatus) :
      x.and y = .undetermined ↔
        x ≠ .negated ∧ y ≠ .negated ∧ (x = .undetermined ∨ y = .undetermined) := by
    cases x <;> cases y <;> decide
  exact ⟨pending l a, pending p b⟩

-- 只确认异地检验合格或只确认异地许可，另一项均待核。把未知结果当成否定会分别破坏这两个等式。
example : repeatBan.expected .established .undetermined .undetermined .established .established =
    (.undetermined, .established) := rfl

example : repeatBan.expected .established .established .established .undetermined .undetermined =
    (.established, .undetermined) := rfl

theorem repeat_ban_locality (a b : FactStatus) :
    repeatBan.expected .established .established a .established b = (a, b) := by
  cases a <;> cases b <;> rfl

/-- 核两项禁止是否被违反。异地结果须对应同一许可或同一检验。 -/
@[legal_model] def repeatDemands :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 64 "1"
        "地方各级人民政府负责特种设备安全监督管理的部门不得要求已经依照本法规定在其他地方取得许可的特种设备生产单位重复取得许可，不得要求对已经依照本法规定在其他地方检验合格的特种设备重复进行检验。"
     methods := [.literal]
     conclusion := "地方主管部门的重复要求须分别与生产单位异地许可、设备异地检验合格相对应。"
     scopeNote := "生产单位和设备分别核对，不把不同事项或新周期检验自动认作重复。"
     externalFacts := ["地方主管部门与生产单位范围、地方主管部门与设备范围，依本法异地取得许可、重复许可要求、异地检验合格、重复检验要求。"] },
   fun unitScope deviceScope licensed demandLicense passed demandTest =>
     (inScope unitScope (licensed.and demandLicense), inScope deviceScope (passed.and demandTest))⟩

theorem equipment_repeat_license (s a b c d : FactStatus) :
    (repeatDemands.expected .established s a b c d).1 =
      if a = .negated ∨ b = .negated then .negated
      else if a = .established ∧ b = .established then .established else .undetermined := by
  cases a <;> cases b <;> rfl

theorem equipment_repeat_inspection (s a b c d : FactStatus) :
    (repeatDemands.expected s .established a b c d).2 =
      if c = .negated ∨ d = .negated then .negated
      else if c = .established ∧ d = .established then .established else .undetermined := by
  cases c <;> cases d <;> rfl

/-- 禁令适用与违反分开。异地结果已核实，仍须有相应的重复要求。 -/
theorem repeat_demand_stages (u v l a p b x y : FactStatus) :
    let bans := repeatBan.expected .established l a p b
    repeatDemands.expected u v bans.1 x bans.2 y =
      (if u = .established then (l.and a).and x else .undetermined,
       if v = .established then (p.and b).and y else .undetermined) := rfl

example : repeatDemands.expected .established .established .established .negated
    .established .established = (.negated, .established) := rfl

/-- 同一场检查分别核参加人数、有效证件出示及两者合取。 -/
@[legal_model] def inspectionTeam :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 65 "3"
        "负责特种设备安全监督管理的部门实施安全监督检查时，应当有二名以上特种设备安全监察人员参加，并出示有效的特种设备安全行政执法证件。"
     methods := [.literal]
     conclusion := "二名以上包含二名，达到人数下限仍须出示有效执法证件。"
     scopeNote := "限主管部门实施安全监督检查，人数只计参加的特种设备安全监察人员。"
     externalFacts := ["检查范围，实到监察人员确数，是否按要求出示有效证件。"] },
   fun scope count shown =>
     let enough := match count with
       | none => FactStatus.undetermined
       | some n => FactStatus.ofBool (decide (2 ≤ n))
     (inScope scope enough, inScope scope shown, inScope scope (enough.and shown))⟩

theorem equipment_team_count (n : Nat) (v : FactStatus) :
    inspectionTeam.expected .established (some n) v =
      if n < 2 then (.negated, v, .negated) else (.established, v, v) := by
  by_cases h : n < 2
  · cases v <;> simp [inspectionTeam, inScope, h, Nat.not_le.mpr h] <;> decide
  · simp [inspectionTeam, inScope, h, Nat.le_of_not_gt h, FactStatus.ofBool,
      FactStatus.established_and]

theorem equipment_team_endpoints (v : FactStatus) :
    let ok := fun n => (inspectionTeam.expected .established (some n) v).2.2
    (ok 1, ok 2, ok 3) = (.negated, v, v) := by cases v <;> rfl

theorem equipment_team_missing_count (v : FactStatus) :
    inspectionTeam.expected .established none v =
      (.undetermined, v, if v = .negated then .negated else .undetermined) := by
  cases v <;> rfl

example : inspectionTeam.expected .established (some 1) .established =
    (.negated, .established, .negated) ∧
    inspectionTeam.expected .established (some 2) .established =
    (.established, .established, .established) := by decide

theorem inspection_team_threshold (n : Nat) (v : FactStatus) :
    (inspectionTeam.expected .established (some n) v).2.2 =
      if n < 2 then .negated else v := by
  rw [equipment_team_count]
  split <;> rfl

theorem inspection_team_neighbors (v : FactStatus) :
    (inspectionTeam.expected .established (some 1) v).2.2 = .negated ∧
    (inspectionTeam.expected .established (some 2) v).2.2 = v ∧
    (inspectionTeam.expected .established (some 3) v).2.2 = v := by
  cases v <;> decide

theorem inspection_count_missing (v : FactStatus) :
    (inspectionTeam.expected .established none v).2.2 =
      if v = .negated then .negated else .undetermined := by
  cases v <;> decide

/-- 每次检查核三类记录是否齐备，以及负责人拒签时监察人员是否负有记明义务。 -/
@[legal_model] def inspectionRecord :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 66 "1"
        "负责特种设备安全监督管理的部门对特种设备生产、经营、使用单位和检验、检测机构实施监督检查，应当对每次监督检查的内容、发现的问题及处理情况作出记录，并由参加监督检查的特种设备安全监察人员和被检查单位的有关负责人签字后归档。被检查单位的有关负责人拒绝签字的，特种设备安全监察人员应当将情况记录在案。"
     methods := [.literal]
     conclusion := "检查内容、发现的问题和处理情况均须记录。负责人拒签另触发监察人员记录拒签情况的义务。"
     scopeNote := "限本条所列单位及机构的单次监督检查。不判断签字归档效力，不以缺少签名推定拒签。"
     externalFacts := ["主管部门及检查对象，三类事项各自是否已记录，有关负责人是否拒签。"] },
   fun scope content problems handling refused =>
     (inScope scope ((content.and problems).and handling), inScope scope refused)⟩

theorem equipment_record_and_refusal (c p h r : FactStatus) :
    inspectionRecord.expected .established c p h r =
      ((if c = .negated ∨ p = .negated ∨ h = .negated then .negated
        else if c = .established ∧ p = .established ∧ h = .established then .established
        else .undetermined), r) := by
  cases c <;> cases p <;> cases h <;> rfl

/-- 第66条第1款。本条监督检查。接收 inspectionRecord 的记录与拒签结果。同次签字与拒签均报成立视为冲突。第二项只核监察人员记载义务。 -/
@[legal_model] def filing :
    LegalModel (FactStatus → (FactStatus × FactStatus) → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 66 "1"
        "负责特种设备安全监督管理的部门对特种设备生产、经营、使用单位和检验、检测机构实施监督检查，应当对每次监督检查的内容、发现的问题及处理情况作出记录，并由参加监督检查的特种设备安全监察人员和被检查单位的有关负责人签字后归档。被检查单位的有关负责人拒绝签字的，特种设备安全监察人员应当将情况记录在案。"
     methods := [.literal]
     conclusion := "普通归档前须完成记录且双方签字。拒签另触发记载义务，不代替签字。"
     scopeNote := "本条监督检查。接收 inspectionRecord 的记录与拒签结果。同次签字与拒签均报成立视为冲突。第二项只核监察人员记载义务。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor record inspectors headSigned =>
     let (recorded, refused) := record
     if actor = .established then
       if headSigned = .established ∧ refused = .established then
         (.undetermined, .undetermined)
       else (recorded.and (inspectors.and headSigned), refused)
     else (.undetermined, .undetermined)⟩

theorem filing_without_refusal (d i h : FactStatus) :
    ((filing.expected .established (d, .negated) i h).1 = .established ↔
      d = .established ∧ i = .established ∧ h = .established) ∧
    ((filing.expected .established (d, .negated) i h).1 = .negated ↔
      d = .negated ∨ i = .negated ∨ h = .negated) := by
  cases d <;> cases i <;> cases h <;> decide

theorem inspection_refusal_record (d i : FactStatus) :
    filing.expected .established (d, .established) i .negated = (.negated, .established) ∧
    filing.expected .established (d, .established) i .established =
      (.undetermined, .undetermined) := by
  cases d <;> cases i <;> decide

theorem filing_components_of_no_conflict (d i h r : FactStatus)
    (consistent : ¬ (h = .established ∧ r = .established)) :
    (filing.expected .established (d, r) i h).1 = d.and (i.and h) ∧
    (filing.expected .established (d, r) i h).2 = r := by
  simp [filing, consistent]

-- 记录、签字齐全时，无拒签不能触发记载义务。拒签未明也不改变普通归档条件。
example : filing.expected .established (.established, .negated) .established .established =
    (.established, .negated) := rfl

example : filing.expected .established (.established, .undetermined) .established .established =
    (.established, .undetermined) := rfl

-- 负责人签字待核、拒签已确认，普通归档仍待核，拒签记载义务不能漏掉。
example : filing.expected .established (.established, .established) .established .undetermined =
    (.undetermined, .established) := rfl

theorem filing_from_record (s c p t r i h : FactStatus) :
    filing.expected s (inspectionRecord.expected s c p t r) i h =
      if s = .established then
        if h = .established ∧ r = .established then (.undetermined, .undetermined)
        else (((c.and p).and t).and (i.and h), r)
      else (.undetermined, .undetermined) := by
  cases s <;> rfl

/-- 第67条第1款。监管部门及其工作人员。只问本句保密义务。 -/
@[legal_model] def confidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 67 "1"
        "对履行职责过程中知悉的商业秘密负有保密义务。"
     methods := [.literal]
     conclusion := "须为商业秘密且在履职过程中知悉，单有秘密属性不足。"
     scopeNote := "监管部门及其工作人员。只问本句保密义务。"
     externalFacts := ["各项事实由外部核定，证据不足用未定。"] },
   fun actor tradeSecret onDuty =>
     if actor = .established then
       tradeSecret.and onDuty
     else .undetermined⟩

theorem supervision_secrecy_test (s d : FactStatus) :
    (confidentiality.expected .established s d = .established ↔
      s = .established ∧ d = .established) ∧
    (confidentiality.expected .established s d = .negated ↔
      s = .negated ∨ d = .negated) := by
  cases s <;> cases d <;> decide

theorem supervision_scope_guard (a b c d e : FactStatus) (n : Option Nat)
    (ha : a ≠ .established) :
    directive.expected a b c d e = (.undetermined, .undetermined) ∧
    escalation.expected a b c d = (.undetermined, .undetermined) ∧
    repeatBan.expected a b c d e = (.undetermined, .undetermined) ∧
    inspectionTeam.expected a n b = (.undetermined, .undetermined, .undetermined) ∧
    filing.expected a (b, e) c d = (.undetermined, .undetermined) ∧
    confidentiality.expected a b c = .undetermined := by
  simp [directive, escalation, repeatBan, inspectionTeam, inScope, filing, confidentiality, ha]

-- 按条文顺序锁定主引和全部辅引位置。
example :
    [directive.reading, escalation.reading, repeatBan.reading, inspectionTeam.reading,
     filing.reading, confidentiality.reading].map (fun r =>
      let pos := fun s : LawSource.SourceText => (s.provision.article, s.provision.paragraph)
      (pos r.source, r.supporting.map fun x => pos x.source)) =
    [((62, "1"), []), ((63, "1"), []), ((64, "1"), []), ((65, "3"), []),
     ((66, "1"), []), ((67, "1"), [])] := rfl

theorem equipment_unconfirmed_scope (s t a b c d : FactStatus) (n : Option Nat)
    (hs : s ≠ .established) :
    decisionCheck.expected s n a b = (.undetermined, .undetermined, .undetermined) ∧
    oversight.expected s a b c d = (.undetermined, .undetermined, .undetermined) ∧
    (repeatDemands.expected s t a b c d).1 = .undetermined ∧
    (repeatDemands.expected t s a b c d).2 = .undetermined ∧
    inspectionTeam.expected s n a = (.undetermined, .undetermined, .undetermined) ∧
    inspectionRecord.expected s a b c d = (.undetermined, .undetermined) := by
  simp [decisionCheck, oversight, repeatDemands, inspectionTeam, inspectionRecord, inScope, hs]

-- 异地许可待核时，即使设备范围已确认，也不能排除重复许可违反。
example : repeatDemands.expected .undetermined .established .undetermined
    .established .established .established = (.undetermined, .established) := rfl

-- 生产单位范围已确认也不能替代设备范围核定，重复检验违反仍待核。
example : repeatDemands.expected .established .undetermined .undetermined
    .established .established .established = (.undetermined, .undetermined) := rfl

-- 按法条次序同时固定主引和辅引位置。
example :
    [grantBar.reading, decisionCheck.reading, oversight.reading, repeatDemands.reading,
     inspectionTeam.reading, inspectionRecord.reading].map (fun r =>
       ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map (fun x => (x.source.provision.article, x.source.provision.paragraph)))) =
      [((58, "1"), []), ((59, "1"), []), ((60, "1"), []), ((64, "1"), []),
       ((65, "3"), []), ((66, "1"), [])] := rfl

example : (decisionCheck.expected .established (some 30) .negated .negated).1 = .established ∧
    (decisionCheck.expected .established (some 31) .negated .negated).1 = .negated := by decide

end CnLaw.Semantics.Social.SpecialEquipment.LicensingAndSupervision
