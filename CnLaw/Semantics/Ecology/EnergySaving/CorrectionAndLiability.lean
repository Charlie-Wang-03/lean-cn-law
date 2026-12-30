import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国节约能源法》改正程序与后续责任
2018-10-26 第二次修正并施行。第73条第2款、第74、77、84条比较罚款前提，
第78、81条分开核对单位与个人、纠正与赔偿。每次核同一主体的同一事项。
金额用整数分。事实未查明或单项证据冲突记未定，否定仅指该条条件不成立。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html
-/

namespace CnLaw.Semantics.EnergySaving.CorrectionAndLiability
open CnLaw CnLaw.Organization

/-- 即使主体不适用，也单列行为要件。后两项分别是应责令改正和罚款条件。
金额项只核拟处罚款是否在明文幅度内，不代表已经可以罚。 -/
@[legal_model] structure Response where
  conduct : FactStatus
  correction : FactStatus
  fine : FactStatus
  withinBand : Bool
  deriving DecidableEq

/-- order 查本事项实际责令，later 查针对该命令的后续事实。
未责令却记载针对命令的违抗，或事由已否却记载该事由成立的命令，罚款暂不判断。 -/
@[legal_model] def stages (subject conduct order later : FactStatus) (lo hi fen : Nat) : Response :=
  let correction := if subject = .established then conduct else .undetermined
  let fine :=
    if subject ≠ .established ∨ (order = .negated ∧ later = .established) ∨
        (conduct = .negated ∧ (order = .established ∨ later = .established)) then .undetermined
    else (conduct.and order).and later
  ⟨conduct, correction, fine, decide (lo ≤ fen ∧ fen ≤ hi)⟩

@[legal_model] def labelFiling : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 73 "2"
       "违反本法规定，未办理能源效率标识备案，或者使用的能源效率标识不符合规定的，由市场监督管理部门责令限期改正；逾期不改正的，处一万元以上三万元以下罚款。"
     methods := [.literal]
     conclusion := "未备案或所用标识不合规任一违法即应限改，逾期仍未改才进入罚款。"
     scopeNote := "仅市场监督管理部门适用的第二款，不判断漏标、冒用或虚假宣传。"
     externalFacts := ["本款适用主体、依法应备案而未办、违法使用不合规标识、实际限改、逾期仍未改。"] },
   fun actor missing improper order overdue fen =>
     stages actor (missing.or improper) order overdue 1000000 3000000 fen⟩

theorem energy_label_conduct (actor missing improper order overdue : FactStatus) (fen : Nat) :
    (labelFiling.expected actor missing improper order overdue fen).conduct = missing.or improper := by rfl

/-- 两种行为分别核实，任一成立即可，全部否定才排除。 -/
theorem energy_label_grounds (a b o d : FactStatus) (n : Nat) :
    ((labelFiling.expected .established a b o d n).correction = .established ↔
      a = .established ∨ b = .established) ∧
    ((labelFiling.expected .established a b o d n).correction = .negated ↔
      a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> simp only [labelFiling, stages] <;> decide

@[legal_model] def metering : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 74 "1"
       "用能单位未按照规定配备、使用能源计量器具的，由市场监督管理部门责令限期改正；逾期不改正的，处一万元以上五万元以下罚款。"
     methods := [.literal]
     conclusion := "配备和使用分别查，任一不合规即应限改，罚款还须逾期不改。"
     scopeNote := "仅市场监督管理部门对用能单位的计量器具事项。"
     externalFacts := ["用能单位、配备不合规、使用不合规、实际限改、逾期仍未改。"] },
   fun unit equipment use order overdue fen =>
     stages unit (equipment.or use) order overdue 1000000 5000000 fen⟩

theorem energy_meter_conduct (unit equipment use order overdue : FactStatus) (fen : Nat) :
    (metering.expected unit equipment use order overdue fen).conduct = equipment.or use := by rfl

/-- 两种行为分别核实，任一成立即可，全部否定才排除。 -/
theorem energy_meter_grounds (a b o d : FactStatus) (n : Nat) :
    ((metering.expected .established a b o d n).correction = .established ↔
      a = .established ∨ b = .established) ∧
    ((metering.expected .established a b o d n).correction = .negated ↔
      a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> simp only [metering, stages] <;> decide

@[legal_model] def staffSupply : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 77 "1"
       "违反本法规定，无偿向本单位职工提供能源或者对能源消费实行包费制的，由管理节能工作的部门责令限期改正；逾期不改正的，处五万元以上二十万元以下罚款。"
     methods := [.literal]
     conclusion := "两种违法方式各自足以引发限改，逾期不改另查。"
     scopeNote := "仅管理节能工作的部门处理的本条事项，不从收费方式自行推定违法。"
     externalFacts := ["适格主体、违法向本单位职工无偿供能、违法包费、实际限改、逾期仍未改。"] },
   fun actor free flat order overdue fen =>
     stages actor (free.or flat) order overdue 5000000 20000000 fen⟩

theorem staff_energy_conduct (actor free flat order overdue : FactStatus) (fen : Nat) :
    (staffSupply.expected actor free flat order overdue fen).conduct = free.or flat := by rfl

/-- 两种行为分别核实，任一成立即可，全部否定才排除。 -/
theorem staff_energy_grounds (a b o d : FactStatus) (n : Nat) :
    ((staffSupply.expected .established a b o d n).correction = .established ↔
      a = .established ∨ b = .established) ∧
    ((staffSupply.expected .established a b o d n).correction = .negated ↔
      a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> simp only [staffSupply, stages] <;> decide

/-- 电网企业的违反、责令改正与赔偿事由。 -/
@[legal_model] structure GridResult where
  conduct : FactStatus
  correction : FactStatus
  compensation : FactStatus
  deriving DecidableEq

@[legal_model] def gridRemedies : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → GridResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 78 "1"
       "电网企业未按照本法规定安排符合规定的热电联产和利用余热余压发电的机组与电网并网运行，或者未执行国家有关上网电价规定的，由国家电力监管机构责令改正；造成发电企业经济损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "两类违反均应由国家电力监管机构责令改正，赔偿另须该违反造成发电企业经济损失。"
     scopeNote := "仅查本条赔偿事由，不推算赔偿数额。无违反却归因于该违反的损失留待核实。"
     externalFacts := ["电网企业、未依法安排符合规定机组并网、未执行国家上网电价规定、因该违反造成的经济损失。"] },
   fun grid connection tariff caused =>
     let breach := connection.or tariff
     let order := if grid = .established then breach else .undetermined
     let liability := if grid ≠ .established ∨ (breach = .negated ∧ caused = .established)
       then .undetermined else breach.and caused
     ⟨breach, order, liability⟩⟩

theorem grid_energy_conduct (grid connection tariff caused : FactStatus) :
    (gridRemedies.expected grid connection tariff caused).conduct = connection.or tariff := by rfl

theorem grid_energy_order (a b l : FactStatus) :
    ((gridRemedies.expected .established a b l).correction = .established ↔
      a = .established ∨ b = .established) ∧
    ((gridRemedies.expected .established a b l).correction = .negated ↔
      a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> cases l <;> decide

theorem grid_energy_loss (a b l : FactStatus) :
    ((gridRemedies.expected .established a b l).compensation = .established ↔
      (a = .established ∨ b = .established) ∧ l = .established) ∧
    ((gridRemedies.expected .established a b l).compensation = .negated ↔
      l = .negated ∨ (a = .negated ∧ b = .negated ∧ l = .undetermined)) := by
  cases a <;> cases b <;> cases l <;> decide

/-- 警告、可以并罚、对所查个人处分并通报分别表示。 -/
@[legal_model] structure PurchaseResult where
  conduct : FactStatus
  warning : FactStatus
  mayAlsoFine : FactStatus
  disciplineAndNotify : FactStatus
  deriving DecidableEq

@[legal_model] def publicPurchase : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PurchaseResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 81 "1"
       "公共机构采购用能产品、设备，未优先采购列入节能产品、设备政府采购名录中的产品、设备，或者采购国家明令淘汰的用能产品、设备的，由政府采购监督管理部门给予警告，可以并处罚款；对直接负责的主管人员和其他直接责任人员依法给予处分，并予通报。"
     methods := [.literal]
     conclusion := "两种采购违反均应受警告且可并处罚款。个人处分并通报另查是否属于任一直接责任类别。"
     scopeNote := "政府采购监督管理部门对机构的并罚权限不表示实际罚款，个人判断限所查一人。"
     externalFacts := ["公共机构采购用能产品或设备、未按名录优先采购、采购明令淘汰品、直接负责的主管人员、其他直接责任人员。"] },
   fun scope priority obsolete supervisor other =>
     let breach := priority.or obsolete
     let warning := if scope = .established then breach else .undetermined
     let personnel := if scope = .established ∧ (supervisor.or other) = .established ∧
         ¬ (supervisor = .established ∧ other = .established) then breach else .undetermined
     ⟨breach, warning, warning, personnel⟩⟩

theorem energy_purchase_conduct (scope priority obsolete supervisor other : FactStatus) :
    (publicPurchase.expected scope priority obsolete supervisor other).conduct = priority.or obsolete := by rfl

theorem energy_purchase_warning (a b s t : FactStatus) :
    let r := publicPurchase.expected .established a b s t
    r.warning = r.mayAlsoFine ∧
    (r.warning = .established ↔ a = .established ∨ b = .established) ∧
    (r.warning = .negated ↔ a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> simp only [publicPurchase] <;> decide

/-- 同一人同时认定为主管及“其他”人员时，先核清身份。 -/
theorem energy_purchase_personnel (a b s t : FactStatus) :
    (publicPurchase.expected .established a b s t).disciplineAndNotify =
      if (s = .established ∧ t ≠ .established) ∨ (t = .established ∧ s ≠ .established)
      then a.or b else .undetermined := by
  cases s <;> cases t <;> rfl

theorem energy_remedies_scope (u a b s t : FactStatus) (h : u ≠ .established) :
    gridRemedies.expected u a b s = ⟨a.or b, .undetermined, .undetermined⟩ ∧
    publicPurchase.expected u a b s t =
      ⟨a.or b, .undetermined, .undetermined, .undetermined⟩ := by
  simp [gridRemedies, publicPurchase, h]

@[legal_model] def keyRefusal : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 84 "1"
       "重点用能单位未按照本法规定设立能源管理岗位，聘任能源管理负责人，并报管理节能工作的部门和有关部门备案的，由管理节能工作的部门责令改正；拒不改正的，处一万元以上三万元以下罚款。"
     methods := [.literal]
     conclusion := "管理节能工作的部门应责令改正，罚款另须拒不改正。未以单纯逾期替代拒不改正。"
     scopeNote := "设岗、聘任及向两类部门备案的整体违法认定由外部提供，不推定单一瑕疵的处罚效果。"
     externalFacts := ["重点用能单位、本条岗位管理违法、实际责令、拒不改正。"] },
   fun key violation order refusal fen =>
     stages key violation order refusal 1000000 3000000 fen⟩

theorem energy_key_conduct (key violation order refusal : FactStatus) (fen : Nat) :
    (keyRefusal.expected key violation order refusal fen).conduct = violation := by rfl

/-- 主体已确认时，是否应责令只看岗位管理违法事实。实际下令与拒改另用于判断罚款。 -/
theorem energy_key_correction (key violation order refusal : FactStatus) (fen : Nat) :
    (keyRefusal.expected key violation order refusal fen).correction =
      if key = .established then violation else .undetermined := by rfl

theorem energy_refusal_required (v o r : FactStatus) (n : Nat) :
    ((keyRefusal.expected .established v o r n).fine = .established ↔
      v = .established ∧ o = .established ∧ r = .established) ∧
    ((keyRefusal.expected .established v o r n).fine = .negated ↔
      (v = .negated ∨ o = .negated ∨ r = .negated) ∧
      ¬ (o = .negated ∧ r = .established) ∧
      ¬ (v = .negated ∧ (o = .established ∨ r = .established))) := by
  simp only [keyRefusal, stages]
  cases v <;> cases o <;> cases r <;> decide

/-- 同样的后续事实取值，在前三条指逾期不改，在第84条指拒不改正。 -/
theorem energy_default_routes (u a b o d : FactStatus) (n : Nat) :
    let result := (keyRefusal.expected u (a.or b) o d n).fine
    (labelFiling.expected u a b o d n).fine = result ∧
    (metering.expected u a b o d n).fine = result ∧
    (staffSupply.expected u a b o d n).fine = result := by
  exact ⟨rfl, rfl, rfl⟩

theorem energy_correction_scope (u a b o d : FactStatus) (n : Nat) (h : u ≠ .established) :
    (labelFiling.expected u a b o d n).correction = .undetermined ∧
    (metering.expected u a b o d n).correction = .undetermined ∧
    (staffSupply.expected u a b o d n).correction = .undetermined ∧
    (keyRefusal.expected u a o d n).correction = .undetermined ∧
    (keyRefusal.expected u a o d n).fine = .undetermined := by
  simp [labelFiling, metering, staffSupply, keyRefusal, stages, h]

/-- 两个事项均已责令改正。计量违法逾期未改可触发罚款，岗位事项仍要看拒改证据。 -/
theorem energy_delay_vs_refusal (b r : FactStatus) (n : Nat) :
    (metering.expected .established .established b .established .established n).fine =
      .established ∧
    keyRefusal.expected .established .established .established r n =
      ⟨.established, .established, r, decide (1000000 ≤ n ∧ n ≤ 3000000)⟩ := by
  cases b <;> cases r <;> exact ⟨rfl, rfl⟩

/-- 仅核金额。把元换为分后，“以上”“以下”均含本数。 -/
theorem energy_correction_bands (u a b o d : FactStatus) (n : Nat) :
    ((labelFiling.expected u a b o d n).withinBand = true ↔ 999999 < n ∧ n < 3000001) ∧
    ((metering.expected u a b o d n).withinBand = true ↔ 999999 < n ∧ n < 5000001) ∧
    ((staffSupply.expected u a b o d n).withinBand = true ↔ 4999999 < n ∧ n < 20000001) ∧
    ((keyRefusal.expected u a o d n).withinBand = true ↔ 999999 < n ∧ n < 3000001) := by
  simp only [labelFiling, metering, staffSupply, keyRefusal, stages, decide_eq_true_eq]
  omega

/-- 两种幅度恰在五万元相接。 -/
theorem energy_meter_supply_intersection (u a b o d : FactStatus) (n : Nat) :
    ((metering.expected u a b o d n).withinBand = true ∧
     (staffSupply.expected u a b o d n).withinBand = true) ↔ n = 5000000 := by
  rw [(energy_correction_bands u a b o d n).2.1, (energy_correction_bands u a b o d n).2.2.1]
  omega

-- 第84条已查实违法，尚未下令。若用实际命令代替应责令，改正判断会误为否定。
example : (keyRefusal.expected .established .established .negated .negated 1000000).correction =
    .established := rfl

-- 第73条第2款两项均否，行为不能恒为成立。
example : (labelFiling.expected .established .negated .negated .negated .negated 1000000).conduct =
    .negated := rfl

-- 第78条仅违反并网要求，不能因电网企业身份已确认就排除行为。
example : (gridRemedies.expected .established .established .negated .negated).conduct =
    .established := rfl

-- 第81条仅违反优先采购要求，公共机构的行为仍成立。
example : (publicPurchase.expected .established .established .negated .undetermined
    .undetermined).conduct = .established := rfl

example : (metering.expected .established .established .undetermined .established
    .established 5000000).fine = .established ∧
    (keyRefusal.expected .established .established .established .negated 3000000).fine =
      .negated := by decide

-- 五万元上下各一分，分别只有计量罚款和包费制罚款的幅度包含该金额。
example :
    let bands := fun n =>
      ((metering.expected .established .established .negated .established .established n).withinBand,
       (staffSupply.expected .established .negated .established .established .established n).withinBand)
    [bands 4999999, bands 5000000, bands 5000001] =
      [(true, false), (true, true), (false, true)] := rfl

example :
    [labelFiling.reading.source.provision,
     metering.reading.source.provision,
     staffSupply.reading.source.provision,
     gridRemedies.reading.source.provision,
     publicPurchase.reading.source.provision,
     keyRefusal.reading.source.provision].map (fun p => (p.article, p.paragraph)) =
      [(73, "2"), (74, "1"), (77, "1"), (78, "1"), (81, "1"), (84, "1")] := by rfl

example :
    [labelFiling.reading.supporting,
     metering.reading.supporting,
     staffSupply.reading.supporting,
     gridRemedies.reading.supporting,
     publicPurchase.reading.supporting,
     keyRefusal.reading.supporting].map
      (fun xs => xs.map (fun s => (s.source.provision.article, s.source.provision.paragraph))) =
      [[], [], [], [], [], []] := by rfl

end CnLaw.Semantics.EnergySaving.CorrectionAndLiability
