import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国特种设备安全法》使用现场的安全核查
2013-06-29 通过，2014-01-01 施行。第36、37、39、41、43条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

先查人员、场地和维保，再分作业人员的两项义务，最后核查客运设备的投用前检查和乘客安全提示。
每次核同一设备同一事项。各入口首参核定相应主体及适用场景，否定或未核均不作履行判断。
各项只查所引要求。事实由外部核定，否定一项不推导处罚，未核不等于否定。
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.OperationalChecks
open CnLaw CnLaw.Organization

/-- 三种设备名称，其他设备的公众服务属性另核。 -/
@[legal_model, legal_non_action] inductive Facility where
  | lift | ropeway | amusement
  deriving DecidableEq

@[legal_model] def publicExamples : LegalModel (List Facility) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 36 "1"
        "电梯、客运索道、大型游乐设施等为公众提供服务的特种设备"
     methods := [.literal]
     conclusion := "分别识别明列设备。"
     scopeNote := "只列明文，不据此类推其他设备。" },
   [.lift, .ropeway, .amusement]⟩

@[legal_model] def publicExamplesTerms : LegalModel.EnumerationMapping publicExamples :=
  { entries := [("电梯", [.lift]), ("客运索道", [.ropeway]), ("大型游乐设施", [.amusement])] }

@[legal_model] def staffing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 36 "1"
        "电梯、客运索道、大型游乐设施等为公众提供服务的特种设备的运营使用单位，应当对特种设备的使用安全负责，设置特种设备安全管理机构或者配备专职的特种设备安全管理人员；其他特种设备使用单位，应当根据情况设置特种设备安全管理机构或者配备专职、兼职的特种设备安全管理人员。"
     methods := [.literal]
     conclusion := "公众服务须有机构或专职。其他单位可选机构、专职或兼职，所选配置须适合实际情况。"
     scopeNote := "首参核使用单位，公众服务分支须核运营使用身份。末参按其他单位标准外核配置是否适合情况。只查配置，不评实际履职。" },
   fun user publicService office fullTime partTime suitable =>
     if user = .established then
       let publicForm := office.or fullTime
       let otherForm := (publicForm.or partTime).and suitable
       if publicService = .established then publicForm
       else if publicService = .negated then otherForm
       else if publicForm = otherForm then publicForm else .undetermined
     else .undetermined⟩

/-- 三种设备均在例示之内，是否为公众服务另核。 -/
theorem equipment_public_examples (k : Facility) : k ∈ publicExamples.expected := by
  cases k <;> decide

theorem equipment_staff_routes (u p o f t s : FactStatus) :
    let publicOK := o = .established ∨ f = .established
    let publicFail := o = .negated ∧ f = .negated
    let otherOK := (publicOK ∨ t = .established) ∧ s = .established
    let otherFail := (publicFail ∧ t = .negated) ∨ s = .negated
    (staffing.expected u p o f t s = .established ↔
      u = .established ∧ (p = .negated ∨ publicOK) ∧ (p = .established ∨ otherOK)) ∧
    (staffing.expected u p o f t s = .negated ↔
      u = .established ∧ (p = .negated ∨ publicFail) ∧ (p = .established ∨ otherFail)) := by
  cases u <;> cases p <;> cases o <;> cases f <;> cases t <;> cases s <;> decide

/-- 仅有兼职且其他单位的情况允许时，改变公众服务属性即可改变结果。 -/
theorem equipment_part_time_only (p : FactStatus) :
    staffing.expected .established p .negated .negated .established .established = p.not := by
  cases p <;> rfl

@[legal_model] def siteSafety : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 37 "1"
        "特种设备的使用应当具有规定的安全距离、安全防护措施。"
     methods := [.literal]
     conclusion := "距离与防护须同时符合规定。"
     scopeNote := "限适用本法的使用场景。规定的距离及措施另核。" },
   fun applicable distance protection =>
     if applicable = .established then distance.and protection else .undetermined⟩

theorem equipment_site_safeguards (u x y : FactStatus) :
    (siteSafety.expected u x y = .established ↔
      u = .established ∧ x = .established ∧ y = .established) ∧
    (siteSafety.expected u x y = .negated ↔
      u = .established ∧ (x = .negated ∨ y = .negated)) := by
  cases u <;> cases x <;> cases y <;> decide

@[legal_model] def routineCare : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 39 "1"
        "特种设备使用单位应当对其使用的特种设备进行经常性维护保养和定期自行检查，并作出记录。"
     methods := [.literal]
     conclusion := "经常性维保、定期自查和相应记录分别核实。"
     scopeNote := "限使用单位在相应周期内对在用设备的履行情况。" },
   fun applicable maintenance selfCheck records =>
     if applicable = .established then .all [maintenance, selfCheck, records] else .undetermined⟩

theorem equipment_care_records (u x y z : FactStatus) :
    (routineCare.expected u x y z = .established ↔
      u = .established ∧ x = .established ∧ y = .established ∧ z = .established) ∧
    (routineCare.expected u x y z = .negated ↔
      u = .established ∧ (x = .negated ∨ y = .negated ∨ z = .negated)) := by
  cases u <;> cases x <;> cases y <;> cases z <;> decide

@[legal_model] def deviceCare : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 39 "2"
        "特种设备使用单位应当对其使用的特种设备的安全附件、安全保护装置进行定期校验、检修，并作出记录。"
     methods := [.literal]
     conclusion := "定期校验与检修并列，记录不能替代实际工作。"
     scopeNote := "使用单位对每一适用的安全附件或安全保护装置逐件核验。" },
   fun applicable calibration servicing records =>
     if applicable = .established then .all [calibration, servicing, records] else .undetermined⟩

theorem equipment_device_records (u x y z : FactStatus) :
    (deviceCare.expected u x y z = .established ↔
      u = .established ∧ x = .established ∧ y = .established ∧ z = .established) ∧
    (deviceCare.expected u x y z = .negated ↔
      u = .established ∧ (x = .negated ∨ y = .negated ∨ z = .negated)) := by
  cases u <;> cases x <;> cases y <;> cases z <;> decide

@[legal_model] def workerDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 41 "2"
        "特种设备作业人员在作业过程中发现事故隐患或者其他不安全因素，应当立即向特种设备安全管理人员和单位有关负责人报告；特种设备运行不正常时，特种设备作业人员应当按照操作规程采取有效措施保证安全。"
     methods := [.literal]
     conclusion := "作业中发现任一种风险即须立即向两方报告。运行不正常独立触发按规程采取有效措施的义务。"
     scopeNote := "限作业人员，前两项风险均指作业中发现。依次返回报告和采取措施的义务是否触发。" },
   fun worker hazard otherUnsafe abnormal =>
     if worker = .established then (hazard.or otherUnsafe, abnormal)
     else (.undetermined, .undetermined)⟩

theorem equipment_worker_triggers (w h r a : FactStatus) :
    workerDuties.expected w h r a =
      (if w ≠ .established then (.undetermined, .undetermined) else
        (if h = .established ∨ r = .established then .established
         else if h = .negated ∧ r = .negated then .negated else .undetermined, a)) := by
  cases w <;> cases h <;> cases r <;> cases a <;> decide

@[legal_model] def reportDelivery : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 41 "2"
        "特种设备作业人员在作业过程中发现事故隐患或者其他不安全因素，应当立即向特种设备安全管理人员和单位有关负责人报告"
     methods := [.literal]
     conclusion := "只在报告义务确定触发后核两路即时报告。"
     scopeNote := "末两项分别为立即报告安全管理人员和单位有关负责人的事实。未触发时不评履行。" },
   fun worker hazard otherUnsafe manager principal =>
     if (workerDuties.expected worker hazard otherUnsafe .undetermined).1 = .established
     then manager.and principal else .undetermined⟩

theorem equipment_both_recipients (w h r m d : FactStatus) :
    reportDelivery.expected w h r m d =
      (if w = .established ∧ (h = .established ∨ r = .established) then
        if m = .negated ∨ d = .negated then .negated
        else if m = .established ∧ d = .established then .established else .undetermined
       else .undetermined) := by
  cases w <;> cases h <;> cases r <;> cases m <;> cases d <;> decide

-- 运行异常与否只影响处置义务，不会改变报告义务。
example (w h r a b : FactStatus) :
    (workerDuties.expected w h r a).1 = (workerDuties.expected w h r b).1 := by
  cases w <;> rfl

example : workerDuties.expected .established .negated .negated .established =
    (.negated, .established) ∧
    reportDelivery.expected .established .undetermined .established .established .negated =
      .negated := by decide

@[legal_model] def dailyKinds : LegalModel (List Facility) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 43 "1"
        "客运索道、大型游乐设施"
     methods := [.literal]
     conclusion := "分别识别明列设备。"
     scopeNote := "只列明文，不据此类推其他设备。" },
   [.ropeway, .amusement]⟩

@[legal_model] def dailyKindsTerms : LegalModel.EnumerationMapping dailyKinds :=
  { entries := [("客运索道", [.ropeway]), ("大型游乐设施", [.amusement])] }

@[legal_model] def beforeOpening : LegalModel (FactStatus → Facility → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 43 "1"
        "客运索道、大型游乐设施在每日投入使用前，其运营使用单位应当进行试运行和例行安全检查，并对安全附件和安全保护装置进行检查确认。"
     methods := [.literal]
     supporting := [⟨dailyKinds.reading.source, .relatedProvision, "据本款明列范围确定设备类别。"⟩]
     conclusion := "两类设备每日投用前须试运行、例行安全检查并分别检查确认两类装置。"
     scopeNote := "运营使用单位逐日核实，四项均以投用前完成为准。未列设备不评履行。" },
   fun operator k trial routine accessories guards =>
     if operator = .established ∧ k ∈ dailyKinds.expected then
       .all [trial, routine, accessories, guards]
     else .undetermined⟩

@[legal_model] def noticeKinds : LegalModel (List Facility) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 43 "2"
        "电梯、客运索道、大型游乐设施"
     methods := [.literal]
     conclusion := "分别识别明列设备。"
     scopeNote := "只列明文，不据此类推其他设备。" },
   [.lift, .ropeway, .amusement]⟩

@[legal_model] def noticeKindsTerms : LegalModel.EnumerationMapping noticeKinds :=
  { entries := [("电梯", [.lift]), ("客运索道", [.ropeway]), ("大型游乐设施", [.amusement])] }

@[legal_model] def passengerNotice : LegalModel (FactStatus → Facility → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 43 "2"
        "电梯、客运索道、大型游乐设施的运营使用单位应当将电梯、客运索道、大型游乐设施的安全使用说明、安全注意事项和警示标志置于易于为乘客注意的显著位置。"
     methods := [.literal]
     supporting := [⟨noticeKinds.reading.source, .relatedProvision, "据本款明列范围确定设备类别。"⟩]
     conclusion := "三类设备分别核实三项信息是否置于易于乘客注意的显著位置。"
     scopeNote := "只查运营使用单位的设置情况，不判断乘客实际阅读。" },
   fun operator k instructions precautions warnings =>
     if operator = .established ∧ k ∈ noticeKinds.expected then
       .all [instructions, precautions, warnings]
     else .undetermined⟩

/-- 电梯落在两款范围之差内，不据此排除其他规范规定的检查。 -/
theorem equipment_passenger_scopes (k : Facility) :
    (k ∈ dailyKinds.expected ↔ k = .ropeway ∨ k = .amusement) ∧
    k ∈ noticeKinds.expected := by
  cases k <;> decide

theorem equipment_preopening_steps (u : FactStatus) (k : Facility) (t r a g : FactStatus) :
    beforeOpening.expected u k t r a g =
      (if u ≠ .established ∨ k = .lift then .undetermined
       else if .negated ∈ [t, r, a, g] then .negated
       else if .undetermined ∈ [t, r, a, g] then .undetermined else .established) := by
  cases u <;> cases k <;> cases t <;> cases r <;> cases a <;> cases g <;> decide

theorem equipment_notice_visibility (u : FactStatus) (k : Facility) (i p w : FactStatus) :
    passengerNotice.expected u k i p w =
      (if u ≠ .established then .undetermined
       else if .negated ∈ [i, p, w] then .negated
       else if .undetermined ∈ [i, p, w] then .undetermined else .established) := by
  cases u <;> cases k <;> cases i <;> cases p <;> cases w <;> decide

example : beforeOpening.expected .established .lift .negated .negated .negated .negated =
    .undetermined ∧
    passengerNotice.expected .established .lift .established .established .negated =
      .negated := by decide

-- 按原文顺序核主引及全部辅引位置。
example :
    let pos := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    [publicExamples.reading,
     staffing.reading,
     siteSafety.reading,
     routineCare.reading,
     deviceCare.reading,
     workerDuties.reading,
     reportDelivery.reading,
     dailyKinds.reading,
     beforeOpening.reading,
     noticeKinds.reading,
     passengerNotice.reading].map
      (fun r => (pos r.source, r.supporting.map fun s => pos s.source)) =
    [((36, "1"), []),
     ((36, "1"), []),
     ((37, "1"), []),
     ((39, "1"), []),
     ((39, "2"), []),
     ((41, "2"), []),
     ((41, "2"), []),
     ((43, "1"), []),
     ((43, "1"), [(43, "1")]),
     ((43, "2"), []),
     ((43, "2"), [(43, "2")])] := rfl

end CnLaw.Semantics.Social.SpecialEquipment.OperationalChecks
