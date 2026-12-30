import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国乡村振兴促进法（2021-04-29 通过并公布，2021-06-01 施行）
全国人大常委会公报 2021 年第 4 号，第九章第70、71条
https://wb.flk.npc.gov.cn/flfg/PDF/52371e4997b84dfb8cc8deb27a5c40a9.pdf#page=9

依次核验乡村振兴促进工作情况的本级报告、逐年上报和向下监督检查。
主体均为人民政府。各项输出只针对相应要件，未知事实保留待定，不据此追责。
-/

namespace CnLaw.Semantics.RuralRevitalization
open CnLaw.Organization

@[legal_source] def art70 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_060", "2021-04-29", 70, "1"⟩
  quotation := "县级以上各级人民政府应当向本级人民代表大会或者其常务委员会报告乡村振兴促进工作情况。乡镇人民政府应当向本级人民代表大会报告乡村振兴促进工作情况。"

/-- 本法报告主体分组。县级计入第一组，乡镇单列。 -/
@[legal_model, legal_non_action] inductive Tier where
  | countyOrAbove
  | township
  deriving DecidableEq

/-- 第70条的本级受报机关。常委会限于该级人大的常委会。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | congress
  | standingCommittee
  deriving DecidableEq

/-- 两句分别绑定主体与受报机关，不能将两列自由组合。 -/
@[legal_model] def routes : LegalModel (List (Tier × Recipient)) :=
  ⟨{ source := art70
     methods := [.literal]
     conclusion := "县级以上两种本级受报机关均可，乡镇一句仅列本级人大。"
     scopeNote := "仅列第70条认可的组合，不断言其他机关存在或禁止另行报告。"
     externalFacts := ["核定政府层级及受报机关与其同级的关系。"] },
   [(.countyOrAbove, .congress), (.countyOrAbove, .standingCommittee), (.township, .congress)]⟩

@[legal_model] def routeMapping : LegalModel.EnumerationMapping routes where
  entries := [("县级以上各级人民政府应当向本级人民代表大会或者其常务委员会",
               [(.countyOrAbove, .congress), (.countyOrAbove, .standingCommittee)]),
              ("乡镇人民政府应当向本级人民代表大会", [(.township, .congress)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 两个事实分别指向本级人大、其常委会报告的情况。层级未知时只采两组共同结论。 -/
@[legal_model] def checkLocal (tier : Option Tier) (npc committee : FactStatus) : FactStatus :=
  let via := fun (t : Tier) (r : Recipient) (e : FactStatus) =>
    if routes.expected.contains (t, r) then e else FactStatus.negated
  let check := fun t => (via t .congress npc).or (via t .standingCommittee committee)
  match tier with
  | some t => check t
  | none => if check .countyOrAbove = check .township then check .township else .undetermined

/-- 县级以上可报人大或常委会，乡镇只看人大，层级未知时仅保留共同结论。 -/
theorem check_local_status (tier : Option Tier) (npc committee : FactStatus) :
    checkLocal tier npc committee =
      match tier with
      | some .countyOrAbove => npc.or committee
      | some .township => npc
      | none => if npc = .established then .established else if npc = .negated ∧ committee = .negated then .negated else .undetermined := by
  cases tier with
  | none => cases npc <;> cases committee <;> decide
  | some t => cases t <;> cases npc <;> cases committee <;> decide

@[legal_model] def localReport : LegalModel (Option Tier → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art70
     methods := [.literal]
     conclusion := "或者表示至少一条本级路径成立，兼报不排除。乡镇向其他机关报告不能替代向本级人大报告。"
     scopeNote := "仅核验报告对象，不给本级报告附加年度期限。"
     assumptions := ["未确定分组时保留两组共同的判断。"]
     externalFacts := ["政府分组及向各本级机关报告本条事项的证据。"] }, checkLocal⟩

/-- 两组的成立条件不同，向人大报告对两组都足够。 -/
theorem local_iff (t : Tier) (a b : FactStatus) :
    localReport.expected (some t) a b = .established ↔
      a = .established ∨ (t = .countyOrAbove ∧ b = .established) := by
  cases t <;> cases a <;> cases b <;> decide

/-- 未知层级时，单凭常委会收报不能确认满足本条。 -/
theorem unknown_tier_iff (a b : FactStatus) :
    localReport.expected none a b = .established ↔ a = .established := by
  cases a <;> cases b <;> decide

-- 同一份仅向常委会报告的记录，改变主体分组或缺少分组证据。
example :
    localReport.expected (some .countyOrAbove) .negated .established = .established ∧
    localReport.expected (some .township) .negated .established = .negated ∧
    localReport.expected none .negated .established = .undetermined := by decide

@[legal_source] def art71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_060", "2021-04-29", 71, "1"⟩
  quotation := "地方各级人民政府应当每年向上一级人民政府报告乡村振兴促进工作情况。"

/-- 同一地方政府某年度的报告记录。逐份核定受报者是否为直接上一级政府。
complete 表示是否查全该年度本事项的报告，缺卷时不能仅据空表认定未报。 -/
@[legal_model] structure YearFile where
  direct : List FactStatus
  complete : Bool

/-- 任一份向直接上级报告即满足该年度要求。仅在查全且逐份排除时认定未报。 -/
@[legal_model] def yearResult (file : YearFile) : FactStatus :=
  file.direct.foldr FactStatus.or (if file.complete then .negated else .undetermined)

/-- 针对同一地方政府，首个受查年度与其余受查年度逐年核验。 -/
@[legal_model] def checkYears (first : Nat) (rest : List Nat) (files : Nat → YearFile) :=
  FactStatus.all ((first :: rest).map fun y => yearResult (files y))

@[legal_model] def annual : LegalModel (Nat → List Nat → (Nat → YearFile) → FactStatus) :=
  ⟨{ source := art71p1
     methods := [.literal]
     conclusion := "每年分别要求向上一级政府报告，其他年度多报不能抵补漏报年度。"
     scopeNote := "限地方各级人民政府，不指定报告日、年度划分或首年过渡安排。"
     assumptions := ["核验至少一个适用年度，重复核验同一年不增加次数要求。"]
     externalFacts := ["地方政府身份、适用年度、各年报告的归属、直接上级关系及档案完整性。"] }, checkYears⟩

/-- 一份确定向直接上级报告的记录就足够，越级报告数量不能替代。 -/
theorem year_iff (f : YearFile) :
    yearResult f = .established ↔ .established ∈ f.direct := by
  obtain ⟨xs, c⟩ := f
  simp only [yearResult]
  induction xs with
  | nil => cases c <;> decide
  | cons x xs ih =>
    have hor (a b : FactStatus) : a.or b = .established ↔
        a = .established ∨ b = .established := by cases a <;> cases b <;> decide
    rw [List.foldr_cons, hor, ih, List.mem_cons, eq_comm (a := FactStatus.established)]

/-- 缺卷或受报者未核定时，即使没有已确认的合格记录，也不能据此认定漏报。 -/
theorem unreported_iff (f : YearFile) :
    yearResult f = .negated ↔ f.complete = true ∧ ∀ x ∈ f.direct, x = .negated := by
  obtain ⟨xs, c⟩ := f
  simp only [yearResult]
  induction xs with
  | nil => cases c <;> simp
  | cons x xs ih =>
    simp only [List.foldr_cons, FactStatus.or_eq_negated_iff, ih, List.forall_mem_cons]
    exact and_left_comm

/-- 任意受查年度均须有合格报告，顺序及重复年份不影响成立条件。 -/
theorem annual_iff (y : Nat) (ys : List Nat) (r : Nat → YearFile) :
    annual.expected y ys r = .established ↔ ∀ n ∈ y :: ys, .established ∈ (r n).direct := by
  change FactStatus.all ((y :: ys).map fun n => yearResult (r n)) = _ ↔ _
  rw [FactStatus.all_eq_established_iff]
  simp [year_iff]

/-- 任一年确认未报则全段不满足，即使其余年份证据未定。 -/
theorem missed_year (y n : Nat) (ys : List Nat) (r : Nat → YearFile)
    (h : n ∈ y :: ys) (miss : yearResult (r n) = .negated) :
    annual.expected y ys r = .negated := by
  have aux : ∀ xs : List FactStatus, .negated ∈ xs → FactStatus.all xs = .negated := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hx
      rcases List.mem_cons.mp hx with eq | tail
      · subst x
        rfl
      · simp only [FactStatus.all, ih tail]
        cases x <;> rfl
  apply aux
  exact List.mem_map.mpr ⟨n, h, miss⟩

-- 两份同年上报不能抵次年漏报；缺卷、查全但仅有越级报告、确认向直接上级报告分别核验。
example :
    let check := fun (f : YearFile) => annual.expected 2023 [2024]
      (fun n => if n = 2023 then ⟨[.established, .established], true⟩ else f)
    localReport.expected (some .township) .established .negated = .established ∧
    check ⟨[], false⟩ = .undetermined ∧ check ⟨[], true⟩ = .negated ∧
    check ⟨[.negated], true⟩ = .negated ∧ check ⟨[.established], false⟩ = .established := by decide

@[legal_source] def art71p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_060", "2021-04-29", 71, "2"⟩
  quotation := "县级以上人民政府定期对下一级人民政府乡村振兴促进工作情况开展监督检查。"

/-- 判断某项检查是否符合本款主体、相邻层级和定期性要求。 -/
@[legal_model] def inspection : LegalModel (Option Tier → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art71p2
     methods := [.literal]
     conclusion := "县级在内，检查对象限下一级政府。定期性另行核定，不能移用上款的每年。"
     scopeNote := "只判断本款所述检查，不评价其他检查权限或追责。"
     supporting := [⟨art71p1, .relatedProvision, "同版上款的年度要求针对上报。"⟩]
     externalFacts := ["检查政府层级、受查政府是否直接下一级、对本条事项的监督检查是否定期开展。"] },
   fun tier direct regular =>
     let eligible : FactStatus := match tier with
       | some .countyOrAbove => .established
       | some .township => .negated
       | none => .undetermined
     eligible.and (direct.and regular)⟩

/-- 定期检查须由县级以上政府针对下一级开展，层级不明时仍可由其他条件排除。 -/
theorem inspection_status (tier : Option Tier) (direct regular : FactStatus) :
    inspection.expected tier direct regular =
      match tier with
      | some .countyOrAbove => direct.and regular
      | some .township => .negated
      | none => if direct = .negated ∨ regular = .negated then .negated else .undetermined := by
  cases tier with
  | none => cases direct <;> cases regular <;> decide
  | some t => cases t <;> cases direct <;> cases regular <;> decide

/-- 越级检查或未经核实的定期性均不足以确认符合本款。 -/
theorem inspection_iff (tier : Option Tier) (direct regular : FactStatus) :
    inspection.expected tier direct regular = .established ↔
      tier = some .countyOrAbove ∧ direct = .established ∧ regular = .established := by
  cases tier with
  | none => cases direct <;> cases regular <;> decide
  | some t => cases t <;> cases direct <;> cases regular <;> decide

example :
    inspection.expected (some .countyOrAbove) .established .established = .established ∧
    inspection.expected (some .countyOrAbove) .negated .established = .negated ∧
    inspection.expected (some .countyOrAbove) .established .undetermined = .undetermined := by decide

end CnLaw.Semantics.RuralRevitalization
