import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国渔业法（2025-12-27 修订，2026-05-01 施行）
生态环境部全文 https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml
版别按全国目录施行日定位。对本法适用范围内同一次捕捞，依次核对第44、45条
禁令和第78条第1款基础处罚，再提示第84条转致。金额用分，不推定最终处罚。
-/

namespace CnLaw.Semantics.Fisheries
open CnLaw CnLaw.Organization

@[legal_source] def art44p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 44, "2"⟩
  quotation := "禁止违反禁渔区、禁渔期的规定从事捕捞活动，禁止违规垂钓。禁止渔业船舶违反禁渔区、禁渔期的规定航行、停泊。"

/-- 区、期分别核对该次作业是否违反适用规定，地理或日期命中本身不够。 -/
@[legal_model] def closure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art44p2
     methods := [.literal]
     conclusion := "禁渔区、禁渔期并列，违反其中任一规定从事捕捞即触及禁令。"
     scopeNote := "限第一句捕捞活动部分，另列的违规垂钓、航行、停泊不在此判断中。"
     externalFacts := ["按适用公告的水域、期间、作业类型和例外分别核定两项违规事实。"] },
   FactStatus.or⟩

theorem closure_iff (a t : FactStatus) :
    closure.expected a t = .established ↔ a = .established ∨ t = .established := by
  cases a <;> cases t <;> decide

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 45, "2"⟩
  quotation := "禁止制造、销售、使用禁用的渔具。禁止使用小于最小网目尺寸的网具进行捕捞。国家鼓励、支持使用推荐渔具目录规定的渔具从事捕捞作业。"

@[legal_source] def art45p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 45, "3"⟩
  quotation := "禁止使用的捕捞方法、禁用渔具目录、最小网目尺寸和推荐渔具目录，由国务院渔业渔政主管部门或者省、自治区、直辖市人民政府渔业渔政主管部门规定，并及时调整。"

/-- 非网具、同单位精确整数刻度的网目实测值与适用下限、无法比较。 -/
@[legal_model, legal_non_action] inductive Mesh where
  | noNet
  | measured (actual minimum : Nat)
  | unknown

attribute [legal_auxiliary "未用网时尺寸比较不适用，属范围外输入"] Mesh.noNet
attribute [legal_auxiliary "实测值和适用下限是外部数值输入，第45条未列举具体数值对"] Mesh.measured
attribute [legal_auxiliary "缺少可比较的尺寸资料，仅记录证据状态"] Mesh.unknown

@[legal_model] def undersized : Mesh → FactStatus
  | .noNet => .negated
  | .measured x low => .ofBool (decide (x < low))
  | .unknown => .undetermined

/-- 未用网排除网目过小，缺少可比资料保留待核，实测值等于下限时不违规。 -/
theorem undersized_status (m : Mesh) :
    undersized m =
      match m with
      | .unknown => .undetermined
      | .noNet => .negated
      | .measured x low => if low ≤ x then .negated else .established := by
  cases m with
  | measured x low =>
    by_cases h : x < low
    · simp [undersized, FactStatus.ofBool, h, Nat.not_le_of_gt h]
    · simp [undersized, FactStatus.ofBool, h, Nat.le_of_not_gt h]
  | _ => rfl

@[legal_model] def gear : LegalModel (FactStatus → Mesh → FactStatus) :=
  ⟨{ source := art45p2
     supporting := [⟨art45p3, .relatedProvision, "同版目录和尺寸标准的制定主体与调整依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "使用禁用渔具与使用网目过小的网具各自受禁，达到下限只排除后者。"
     scopeNote := "仅使用行为，不含制造、销售。推荐目录不替代禁用目录核查。"
     assumptions := ["尺寸按共同精度换算，不作舍入。"]
     externalFacts := ["该次捕捞使用禁用渔具的事实、是否用网、实测值和当时当地适用的下限。"] },
   fun banned mesh => banned.or (undersized mesh)⟩

theorem gear_iff (b : FactStatus) (x low : Nat) :
    gear.expected b (.measured x low) = .established ↔ b = .established ∨ x < low := by
  cases b <;> by_cases h : x < low <;> simp [gear, undersized, h, FactStatus.ofBool, FactStatus.or]

theorem mesh_boundary (low : Nat) :
    gear.expected .negated (.measured low low) = .negated ∧
    gear.expected .established (.measured low low) = .established ∧
    gear.expected .negated (.measured low (low + 1)) = .established := by
  simp [gear, undersized, FactStatus.ofBool, FactStatus.or]

@[legal_source] def art45p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 45, "4"⟩
  quotation := "捕捞的渔获物中幼鱼不得超过规定的比例。"

/-- 实测幼鱼占比与规定上限共用的精确比例，分母正且分子不超过分母。 -/
@[legal_model] structure Share where
  part : Nat
  total : Nat
  positive : 0 < total
  bounded : part ≤ total

/-- 缺测、无有效分母或未核定标准均用 none 表示。 -/
@[legal_model] def excess : Option (Share × Share) → FactStatus
  | none => .undetermined
  | some (x, cap) => .ofBool (decide (cap.part * x.total < x.part * cap.total))

@[legal_model] def juvenile : LegalModel (Option (Share × Share) → FactStatus) :=
  ⟨{ source := art45p4
     methods := [.literal]
     conclusion := "“不得超过”允许相等，以交叉乘积严格比较实测占比和上限。"
     scopeNote := "仅比较同口径的比例，不决定幼鱼认定、计量方法或法定比例。"
     externalFacts := ["按适用标准核定的幼鱼量、渔获物总量和规定比例。"] }, excess⟩

theorem juvenile_iff (x cap : Share) :
    juvenile.expected (some (x, cap)) = .established ↔
      x.part * cap.total > cap.part * x.total := by
  by_cases h : cap.part * x.total < x.part * cap.total <;>
    simp [juvenile, excess, FactStatus.ofBool, gt_iff_lt, h]

theorem juvenile_equal (x cap : Share) (h : x.part * cap.total = cap.part * x.total) :
    juvenile.expected (some (x, cap)) = .negated := by
  simp [juvenile, excess, h, FactStatus.ofBool]

/- 复算全国审计第46项。固定幼鱼15千克，合成上限1/4，分母取100或50千克。
仅展示计量口径敏感性，不主张任一分母或上限在个案适用。 -/
example :
    let cap : Share := ⟨1, 4, by decide, by decide⟩
    juvenile.expected none = .undetermined ∧
    juvenile.expected (some (⟨15, 100, by decide, by decide⟩, cap)) = .negated ∧
    juvenile.expected (some (⟨15, 50, by decide, by decide⟩, cap)) = .established := by
  decide

@[legal_source] def art78p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 78, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，没收渔获物、违法所得和渔具，并处二十万元以下的罚款；情节严重的，并处二十万元以上二百万元以下的罚款，吊销捕捞许可证，可以没收船舶：\n（一）违反禁渔区、禁渔期的规定从事捕捞活动；\n（二）使用禁用的渔具、小于最小网目尺寸的网具进行捕捞；\n（三）渔获物中幼鱼超过规定比例。"

/-- 第78条第1款按项区分的触发条件。 -/
@[legal_model, legal_non_action] inductive Ground where
  | closureBreach | gearBreach | juvenileExcess
  deriving DecidableEq

@[legal_model] def grounds : LegalModel (List Ground) :=
  ⟨{ source := art78p1
     methods := [.literal]
     conclusion := "第1至3项分别列举禁渔规定、渔具和幼鱼比例三类违规情形。"
     scopeNote := "每项内部的判断由第44、45条模型给出，限本款。" },
   [.closureBreach, .gearBreach, .juvenileExcess]⟩

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds where
  entries := [("违反禁渔区、禁渔期的规定从事捕捞活动", [.closureBreach]),
              ("使用禁用的渔具、小于最小网目尺寸的网具进行捕捞", [.gearBreach]),
              ("渔获物中幼鱼超过规定比例", [.juvenileExcess])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 两档共同没收的客体。 -/
@[legal_model, legal_non_action] inductive ConfiscatedObject where
  | catchProduct | proceeds | gear
  deriving DecidableEq

@[legal_model] def commonObjects : LegalModel (List ConfiscatedObject) :=
  ⟨{ source := art78p1
     methods := [.literal]
     conclusion := "渔获物、违法所得和渔具均属共同没收范围。"
     scopeNote := "限两档均须没收的客体，严重时可以没收的船舶另行判断。" },
   [.catchProduct, .proceeds, .gear]⟩

@[legal_model] def commonObjectsMapping : LegalModel.EnumerationMapping commonObjects where
  entries := [("渔获物", [.catchProduct]),
              ("违法所得", [.proceeds]),
              ("渔具", [.gear])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 同次捕捞的三项独立事由。任一成立即可，不按命中项数累加。 -/
@[legal_model] structure Catch where
  areaBreach : FactStatus
  timeBreach : FactStatus
  bannedGear : FactStatus
  mesh : Mesh
  shares : Option (Share × Share)

@[legal_model] def trigger (c : Catch) : FactStatus :=
  ((closure.expected c.areaBreach c.timeBreach).or
    (gear.expected c.bannedGear c.mesh)).or (juvenile.expected c.shares)

/-- 基础档共同要求没收渔获物、违法所得和渔具并处罚款。
严重档另须吊销捕捞许可证，可以没收船舶。未定档仍保留共同后果。 -/
@[legal_model] structure Sanctions where
  confiscateCatchProceedsGear : FactStatus
  revokeLicence : FactStatus
  mayConfiscateVessel : FactStatus
  fineInBand : FactStatus
  deriving DecidableEq

/-- 0 分代表未处罚款。严重性未定时只报告两档一致的区间判断。 -/
@[legal_model] def inBand (serious : FactStatus) (n : Nat) : FactStatus :=
  match serious with
  | .negated => .ofBool (decide (0 < n ∧ n ≤ 20000000))
  | .established => .ofBool (decide (20000000 ≤ n ∧ n ≤ 200000000))
  | .undetermined =>
    if n = 20000000 then .established
    else if n = 0 ∨ n > 200000000 then .negated else .undetermined

@[legal_model] def penalties (c : Catch) (serious : FactStatus) (n : Nat) : Sanctions :=
  let hit := trigger c
  let aggravated := hit.and serious
  ⟨hit, aggravated, aggravated, hit.and (inBand serious n)⟩

@[legal_model] def baseline : LegalModel (Catch → FactStatus → Nat → Sanctions) :=
  ⟨{ source := art78p1
     methods := [.literal, .systematic]
     supporting := [⟨art44p2, .relatedProvision, "同版第1项所涉禁令。"⟩,
                    ⟨art45p2, .relatedProvision, "同版第2项的两类使用行为。"⟩,
                    ⟨art45p4, .relatedProvision, "同版第3项幼鱼比例限制。"⟩]
     conclusion := "三项择一触发共同没收与并处罚款。严重档替代普通档罚额，另区分吊销义务和没收船舶权限。"
     scopeNote := "仅第1款基础后果，否定仅排除相应路径。金额合档不代表整份处罚决定合法。"
     assumptions := ["以上、以下含本数，正整数分表示已处罚款，未定档取两档一致的判断。"]
     externalFacts := ["同一次捕捞的各项事实、情节严重与否及拟罚金额。"] }, penalties⟩

@[legal_auxiliary "三值事实析取的真值表引理，供嵌套析取逐层化简"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem confiscation_iff (c : Catch) (s : FactStatus) (n : Nat) :
    (baseline.expected c s n).confiscateCatchProceedsGear = .established ↔
      ((c.areaBreach = .established ∨ c.timeBreach = .established) ∨
       gear.expected c.bannedGear c.mesh = .established) ∨
       juvenile.expected c.shares = .established := by
  change trigger c = _ ↔ _
  rw [trigger, either_iff, either_iff, closure_iff]

theorem outside_iff (c : Catch) :
    trigger c = .negated ↔
      ((c.areaBreach = .negated ∧ c.timeBreach = .negated) ∧
        gear.expected c.bannedGear c.mesh = .negated) ∧
        juvenile.expected c.shares = .negated := by
  simp only [trigger, closure, FactStatus.or_eq_negated_iff]

theorem aggravated_iff (c : Catch) (s : FactStatus) (n : Nat) :
    ((baseline.expected c s n).revokeLicence = .established ∧
     (baseline.expected c s n).mayConfiscateVessel = .established) ↔
      trigger c = .established ∧ s = .established := by
  simp [baseline, penalties, FactStatus.and_eq_established_iff]

theorem fine_iff (c : Catch) (s : FactStatus) (n : Nat) :
    (baseline.expected c s n).fineInBand = .established ↔
      trigger c = .established ∧
        ((s = .negated ∧ 0 < n ∧ n ≤ 20000000) ∨
         (s = .established ∧ 20000000 ≤ n ∧ n ≤ 200000000) ∨
         (s = .undetermined ∧ n = 20000000)) := by
  change (trigger c).and (inBand s n) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases s <;> simp [inBand, FactStatus.ofBool] <;> split <;> simp_all

/-- 严重性未定时，恰好两档均认可或均排除的金额能定论。 -/
theorem unresolved_band (n : Nat) :
    (inBand .undetermined n = .established ↔
       inBand .negated n = .established ∧ inBand .established n = .established) ∧
    (inBand .undetermined n = .negated ↔
       inBand .negated n = .negated ∧ inBand .established n = .negated) := by
  by_cases a : 0 < n ∧ n ≤ 20000000 <;>
    by_cases b : 20000000 ≤ n ∧ n ≤ 200000000 <;>
    simp [inBand, a, b, FactStatus.ofBool] <;> (repeat' split) <;> simp_all <;> omega

example :
    inBand .negated 0 = .negated ∧ inBand .negated 1 = .established ∧
    inBand .established 19999999 = .negated ∧
    inBand .negated 20000000 = .established ∧ inBand .established 20000000 = .established ∧
    inBand .negated 20000001 = .negated ∧ inBand .undetermined 20000001 = .undetermined ∧
    inBand .established 200000000 = .established ∧
    inBand .established 200000001 = .negated := by decide

/- 合成标准：网目下限40刻度，幼鱼上限1/5。实测等值、超出、缺测及独立触发。 -/
example :
    let c : Catch := ⟨.negated, .negated, .negated, .measured 40 40,
      some (⟨20, 100, by decide, by decide⟩, ⟨1, 5, by decide, by decide⟩)⟩
    trigger c = .negated ∧
    trigger { c with shares := none } = .undetermined ∧
    trigger { c with mesh := .unknown } = .undetermined ∧
    trigger { c with shares := none, mesh := .measured 39 40 } = .established ∧
    (baseline.expected { c with shares := some (⟨21, 100, by decide, by decide⟩, ⟨1, 5, by decide, by decide⟩) } .negated 20000000) =
      ⟨.established, .negated, .negated, .established⟩ ∧
    (baseline.expected { c with timeBreach := .established, mesh := .noNet }
      .established 20000000) = ⟨.established, .established, .established, .established⟩ := by
  decide

@[legal_source] def art84p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_004", "2026-05-01", 84, "1"⟩
  quotation := "违反本法规定，具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚。"

/-- 分别提示三种转致，不自行认定行政处罚法上的要件或折算减轻幅度。 -/
@[legal_model, legal_non_action] inductive Treatment where
  | lighter
  | mitigated
  | noPenalty
  deriving DecidableEq

@[legal_model] def treatments : LegalModel (List Treatment) :=
  ⟨{ source := art84p1
     methods := [.literal]
     conclusion := "从轻、减轻、不予处罚分别作为转致所需的外部情形类别。"
     scopeNote := "仅列情形，不判断要件、优先顺序或最终处罚。" },
   [.lighter, .mitigated, .noPenalty]⟩

@[legal_model] def treatmentsMapping : LegalModel.EnumerationMapping treatments where
  entries := [("从轻", [.lighter]),
              ("减轻", [.mitigated]),
              ("不予处罚", [.noPenalty])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def referral : LegalModel (Catch → (Treatment → FactStatus) →
    Treatment → FactStatus) :=
  ⟨{ source := art84p1
     supporting := [⟨art78p1, .relatedProvision, "同版捕捞违法事实入口。"⟩]
     methods := [.literal, .systematic]
     conclusion := "违反本法且具备相应情形才转致。逐项保留核定结果，不从罚额或严重性推断。"
     scopeNote := "限第78条第1款事项，未排定数种情形的适用顺序，不决定最终处罚。"
     externalFacts := ["行政处罚法上从轻、减轻、不予处罚的各项情形是否具备。"] },
   fun c facts kind => (trigger c).and (facts kind)⟩

theorem referral_iff (c : Catch) (f : Treatment → FactStatus) (k : Treatment) :
    referral.expected c f k = .established ↔
      trigger c = .established ∧ f k = .established :=
  FactStatus.and_eq_established_iff _ _

theorem noPenalty_pending (c : Catch) (h : trigger c = .established)
    (f : Treatment → FactStatus) :
    referral.expected c f .noPenalty = f .noPenalty := by
  simp only [referral, h]
  cases f .noPenalty <;> rfl

end CnLaw.Semantics.Fisheries
