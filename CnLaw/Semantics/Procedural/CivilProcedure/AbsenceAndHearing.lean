import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 2022年第二次修正的民事诉讼法司法解释，普通程序。事实与裁量由外部认定。 -/
namespace CnLaw.Semantics.Procedural.CivilProcedure.AbsenceAndHearing
open CnLaw CnLaw.Organization

@[legal_model] structure Absence where
  summoned : FactStatus
  refused : FactStatus
  noReason : FactStatus
  left : FactStatus
  noPermission : FactStatus

@[legal_model] def refusal (a : Absence) := a.summoned.and (a.refused.and a.noReason)
@[legal_model] def departure (a : Absence) := a.left.and a.noPermission
@[legal_model] def absent (a : Absence) := (refusal a).or (departure a)

@[legal_model] structure NoticeFacts where
  ordinary : FactStatus
  party : FactStatus
  listedOther : FactStatus
  participant : FactStatus
  away : FactStatus

@[legal_model] def notice : LegalModel (NoticeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 227, "1"⟩
                 quotation := "人民法院适用普通程序审理案件，应当在开庭三日前用传票传唤当事人。对诉讼代理人、证人、鉴定人、勘验人、翻译人员应当用通知书通知其到庭。当事人或者其他诉讼参与人在外地的，应当留有必要的在途时间。" }
     methods := [.literal], conclusion := "分别判断传票、通知和在途时间义务。", scopeNote := "期间计算和有效送达另核。", externalFacts := ["程序、身份和所在地。"] },
   fun f => (f.ordinary.and f.party, f.ordinary.and f.listedOther, f.ordinary.and (f.participant.and f.away))⟩

/-- 日数由外部依法计算；未知日数保持未知，比较本身不认定送达有效。 -/
@[legal_model] def noticeDays : LegalModel (Option Nat → Option Bool) :=
  ⟨{ source := notice.reading.source, methods := [.literal], conclusion := "已依法计算的提前日数至少为三日。", scopeNote := "不决定起算、截止、送达有效性或具体日期；日数未知时不作判断。", externalFacts := ["依适用规则核定的提前日数及有效送达。"] },
   fun days => days.map (fun n => decide (3 ≤ n))⟩

theorem noticeDays_spec (n : Nat) :
    noticeDays.expected (some n) = some true ↔ 3 ≤ n := by
  simp [noticeDays]

theorem noticeDays_false_spec (n : Nat) :
    noticeDays.expected (some n) = some false ↔ ¬ 3 ≤ n := by
  simp [noticeDays]

theorem noticeDays_none_spec (days : Option Nat) :
    noticeDays.expected days = none ↔ days = none := by
  cases days <;> simp [noticeDays]

example : noticeDays.expected none = none := rfl
example : noticeDays.expected (some 2) = some false := rfl
example : noticeDays.expected (some 3) = some true := rfl
example : noticeDays.expected (some 4) = some true := rfl

@[legal_model] structure RepFacts where
  ordinary : FactStatus
  incapable : FactStatus
  legalRep : FactStatus
  plaintiff : FactStatus
  defendant : FactStatus
  necessary : FactStatus
  absence : Absence

@[legal_model] def representative : LegalModel (RepFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 235, "1"⟩
                 quotation := "无民事行为能力的当事人的法定代理人，经传票传唤无正当理由拒不到庭，属于原告方的，比照民事诉讼法第一百四十六条的规定，按撤诉处理；属于被告方的，比照民事诉讼法第一百四十七条的规定，缺席判决。必要时，人民法院可以拘传其到庭。" }
     methods := [.literal], conclusion := "原告方撤诉路径、被告方缺席判决路径、必要时拘传权限。", scopeNote := "第238条及其他法源另核；拘传不是必须。", externalFacts := ["能力、法定代理、地位、缺席和必要性。"] },
   fun f => let base := f.ordinary.and (f.incapable.and (f.legalRep.and (refusal f.absence)))
     (base.and f.plaintiff, base.and f.defendant, base.and f.necessary)⟩

@[legal_model] structure ThirdFacts where
  ordinary : FactStatus
  independent : FactStatus
  nonIndependent : FactStatus
  absence : Absence

@[legal_model] def independentThird : LegalModel (ThirdFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 236, "1"⟩
                 quotation := "有独立请求权的第三人经人民法院传票传唤，无正当理由拒不到庭的，或者未经法庭许可中途退庭的，比照民事诉讼法第一百四十六条的规定，按撤诉处理。" }
     methods := [.literal], conclusion := "进入按撤诉处理路径。", scopeNote := "第238条可以不按撤诉处理，不是必然最终结果。", externalFacts := ["身份、传唤、理由与许可。"] },
   fun f => f.ordinary.and (f.independent.and (absent f.absence))⟩

@[legal_model] def nonIndependentThird : LegalModel (ThirdFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 240, "1"⟩
                 quotation := "无独立请求权的第三人经人民法院传票传唤，无正当理由拒不到庭，或者未经法庭许可中途退庭的，不影响案件的审理。" }
     methods := [.literal], conclusion := "该第三人缺席不影响审理。", scopeNote := "其他原因另核。", externalFacts := ["身份、传唤、理由与许可。"] },
   fun f => f.ordinary.and (f.nonIndependent.and (absent f.absence))⟩

@[legal_model] structure DefendantFacts where
  ordinary : FactStatus
  defendant : FactStatus
  absence : Absence
  claims : FactStatus
  arguments : FactStatus
  materials : FactStatus

@[legal_model] def hearing : LegalModel (DefendantFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 241, "1"⟩
                 quotation := "被告经传票传唤无正当理由拒不到庭，或者未经法庭许可中途退庭的，人民法院应当按期开庭或者继续开庭审理，对到庭的当事人诉讼请求、双方的诉辩理由以及已经提交的证据及其他诉讼材料进行审理后，可以依法缺席判决。" }
     methods := [.literal], conclusion := "按期开庭、继续开庭和审理完成后缺席判决许可。", scopeNote := "许可不等于必须判决；其他条件另核。", externalFacts := ["缺席、请求、双方诉辩及已提交材料的审理。"] },
   fun f => let scope := f.ordinary.and f.defendant
     let review := f.claims.and (f.arguments.and f.materials)
     (scope.and (refusal f.absence), scope.and (departure f.absence), scope.and ((absent f.absence).and review))⟩

theorem notice_spec (f : NoticeFacts) :
    ((notice.expected f).1 = .established ↔ f.ordinary = .established ∧ f.party = .established) ∧
    ((notice.expected f).2.1 = .established ↔ f.ordinary = .established ∧ f.listedOther = .established) ∧
    ((notice.expected f).2.2 = .established ↔ f.ordinary = .established ∧ f.participant = .established ∧ f.away = .established) := by
  simp [notice, FactStatus.and_eq_established_iff]

theorem representative_spec (f : RepFacts) :
    ((representative.expected f).1 = .established ↔ f.ordinary = .established ∧ f.incapable = .established ∧ f.legalRep = .established ∧ f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established ∧ f.plaintiff = .established) ∧
    ((representative.expected f).2.1 = .established ↔ f.ordinary = .established ∧ f.incapable = .established ∧ f.legalRep = .established ∧ f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established ∧ f.defendant = .established) ∧
    ((representative.expected f).2.2 = .established ↔ f.ordinary = .established ∧ f.incapable = .established ∧ f.legalRep = .established ∧ f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established ∧ f.necessary = .established) := by
  simp [representative, refusal, FactStatus.and_eq_established_iff, and_assoc]

theorem third_spec (f : ThirdFacts) :
    (independentThird.expected f = .established ↔ f.ordinary = .established ∧ f.independent = .established ∧ ((f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established) ∨ (f.absence.left = .established ∧ f.absence.noPermission = .established))) ∧
    (nonIndependentThird.expected f = .established ↔ f.ordinary = .established ∧ f.nonIndependent = .established ∧ ((f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established) ∨ (f.absence.left = .established ∧ f.absence.noPermission = .established))) := by
  simp [independentThird, nonIndependentThird, absent, refusal, departure, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem hearing_spec (f : DefendantFacts) :
    ((hearing.expected f).1 = .established ↔ f.ordinary = .established ∧ f.defendant = .established ∧ f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established) ∧
    ((hearing.expected f).2.1 = .established ↔ f.ordinary = .established ∧ f.defendant = .established ∧ f.absence.left = .established ∧ f.absence.noPermission = .established) ∧
    ((hearing.expected f).2.2 = .established ↔ f.ordinary = .established ∧ f.defendant = .established ∧ ((f.absence.summoned = .established ∧ f.absence.refused = .established ∧ f.absence.noReason = .established) ∨ (f.absence.left = .established ∧ f.absence.noPermission = .established)) ∧ f.claims = .established ∧ f.arguments = .established ∧ f.materials = .established) := by
  simp [hearing, absent, refusal, departure, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, and_assoc]

theorem absence_paths_spec (a : Absence) :
    (refusal a = .established ↔ a.summoned = .established ∧ a.refused = .established ∧ a.noReason = .established) ∧
    (refusal a = .negated ↔ a.summoned = .negated ∨ a.refused = .negated ∨ a.noReason = .negated) ∧
    (departure a = .established ↔ a.left = .established ∧ a.noPermission = .established) ∧
    (departure a = .negated ↔ a.left = .negated ∨ a.noPermission = .negated) ∧
    (absent a = .established ↔ (a.summoned = .established ∧ a.refused = .established ∧ a.noReason = .established) ∨ (a.left = .established ∧ a.noPermission = .established)) ∧
    (absent a = .negated ↔ (a.summoned = .negated ∨ a.refused = .negated ∨ a.noReason = .negated) ∧ (a.left = .negated ∨ a.noPermission = .negated)) := by
  simp [refusal, departure, absent, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem notice_negated_spec (f : NoticeFacts) :
    ((notice.expected f).1 = .negated ↔ f.ordinary = .negated ∨ f.party = .negated) ∧
    ((notice.expected f).2.1 = .negated ↔ f.ordinary = .negated ∨ f.listedOther = .negated) ∧
    ((notice.expected f).2.2 = .negated ↔ f.ordinary = .negated ∨ f.participant = .negated ∨ f.away = .negated) := by
  simp [notice, FactStatus.and_eq_negated_iff]

theorem representative_negated_spec (f : RepFacts) :
    ((representative.expected f).1 = .negated ↔ f.ordinary = .negated ∨ f.incapable = .negated ∨ f.legalRep = .negated ∨ f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated ∨ f.plaintiff = .negated) ∧
    ((representative.expected f).2.1 = .negated ↔ f.ordinary = .negated ∨ f.incapable = .negated ∨ f.legalRep = .negated ∨ f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated ∨ f.defendant = .negated) ∧
    ((representative.expected f).2.2 = .negated ↔ f.ordinary = .negated ∨ f.incapable = .negated ∨ f.legalRep = .negated ∨ f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated ∨ f.necessary = .negated) := by
  simp [representative, refusal, FactStatus.and_eq_negated_iff, or_assoc]

theorem third_negated_spec (f : ThirdFacts) :
    (independentThird.expected f = .negated ↔ f.ordinary = .negated ∨ f.independent = .negated ∨ ((f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated) ∧ (f.absence.left = .negated ∨ f.absence.noPermission = .negated))) ∧
    (nonIndependentThird.expected f = .negated ↔ f.ordinary = .negated ∨ f.nonIndependent = .negated ∨ ((f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated) ∧ (f.absence.left = .negated ∨ f.absence.noPermission = .negated))) := by
  simp [independentThird, nonIndependentThird, absent, refusal, departure, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem hearing_negated_spec (f : DefendantFacts) :
    ((hearing.expected f).1 = .negated ↔ f.ordinary = .negated ∨ f.defendant = .negated ∨ f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated) ∧
    ((hearing.expected f).2.1 = .negated ↔ f.ordinary = .negated ∨ f.defendant = .negated ∨ f.absence.left = .negated ∨ f.absence.noPermission = .negated) ∧
    ((hearing.expected f).2.2 = .negated ↔ f.ordinary = .negated ∨ f.defendant = .negated ∨ ((f.absence.summoned = .negated ∨ f.absence.refused = .negated ∨ f.absence.noReason = .negated) ∧ (f.absence.left = .negated ∨ f.absence.noPermission = .negated)) ∨ f.claims = .negated ∨ f.arguments = .negated ∨ f.materials = .negated) := by
  simp [hearing, absent, refusal, departure, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, or_assoc]

-- 可达输入：待核与否定分离，且各输出可取不同状态。
example : representative.expected ⟨.established, .established, .established, .established, .negated, .undetermined, ⟨.established, .established, .undetermined, .negated, .negated⟩⟩ = (.undetermined, .negated, .undetermined) := by decide
example : representative.expected ⟨.established, .established, .established, .established, .negated, .established, ⟨.established, .established, .established, .negated, .negated⟩⟩ = (.established, .negated, .established) := by decide
example : notice.expected ⟨.established, .undetermined, .negated, .established, .established⟩ = (.undetermined, .negated, .established) := by decide
example : independentThird.expected ⟨.established, .established, .negated, ⟨.established, .established, .undetermined, .negated, .negated⟩⟩ = .undetermined ∧ nonIndependentThird.expected ⟨.established, .negated, .established, ⟨.established, .established, .undetermined, .negated, .negated⟩⟩ = .undetermined := by decide
example : independentThird.expected ⟨.established, .established, .negated, ⟨.established, .established, .undetermined, .established, .established⟩⟩ = .established ∧ nonIndependentThird.expected ⟨.established, .negated, .established, ⟨.established, .established, .undetermined, .established, .established⟩⟩ = .established := by decide
example : independentThird.expected ⟨.established, .negated, .negated, ⟨.established, .established, .undetermined, .negated, .negated⟩⟩ = .negated ∧ nonIndependentThird.expected ⟨.established, .negated, .negated, ⟨.established, .established, .undetermined, .negated, .negated⟩⟩ = .negated := by decide

example : hearing.expected ⟨.established, .established, ⟨.established, .established, .undetermined, .negated, .negated⟩, .established, .established, .established⟩ = (.undetermined, .negated, .undetermined) := by decide
example : hearing.expected ⟨.established, .established, ⟨.established, .established, .established, .negated, .negated⟩, .established, .negated, .established⟩ = (.established, .negated, .negated) := by decide
example : hearing.expected ⟨.established, .established, ⟨.negated, .negated, .negated, .established, .established⟩, .established, .established, .established⟩ = (.negated, .established, .established) := by decide
example : independentThird.expected ⟨.established, .established, .negated, ⟨.established, .established, .established, .negated, .negated⟩⟩ = .established ∧ nonIndependentThird.expected ⟨.established, .established, .negated, ⟨.established, .established, .established, .negated, .negated⟩⟩ = .negated := by decide

theorem source_exact_1 :
    (notice.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧ notice.reading.source.provision.edition = "2022-04-10" ∧ notice.reading.source.provision.article = .ordinary 227 ∧ notice.reading.source.provision.paragraph = "1" ∧ notice.reading.source.quotation = "人民法院适用普通程序审理案件，应当在开庭三日前用传票传唤当事人。对诉讼代理人、证人、鉴定人、勘验人、翻译人员应当用通知书通知其到庭。当事人或者其他诉讼参与人在外地的，应当留有必要的在途时间。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_2 :
    (representative.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧ representative.reading.source.provision.edition = "2022-04-10" ∧ representative.reading.source.provision.article = .ordinary 235 ∧ representative.reading.source.provision.paragraph = "1" ∧ representative.reading.source.quotation = "无民事行为能力的当事人的法定代理人，经传票传唤无正当理由拒不到庭，属于原告方的，比照民事诉讼法第一百四十六条的规定，按撤诉处理；属于被告方的，比照民事诉讼法第一百四十七条的规定，缺席判决。必要时，人民法院可以拘传其到庭。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_3 :
    (independentThird.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧ independentThird.reading.source.provision.edition = "2022-04-10" ∧ independentThird.reading.source.provision.article = .ordinary 236 ∧ independentThird.reading.source.provision.paragraph = "1" ∧ independentThird.reading.source.quotation = "有独立请求权的第三人经人民法院传票传唤，无正当理由拒不到庭的，或者未经法庭许可中途退庭的，比照民事诉讼法第一百四十六条的规定，按撤诉处理。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_4 :
    (nonIndependentThird.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧ nonIndependentThird.reading.source.provision.edition = "2022-04-10" ∧ nonIndependentThird.reading.source.provision.article = .ordinary 240 ∧ nonIndependentThird.reading.source.provision.paragraph = "1" ∧ nonIndependentThird.reading.source.quotation = "无独立请求权的第三人经人民法院传票传唤，无正当理由拒不到庭，或者未经法庭许可中途退庭的，不影响案件的审理。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_5 :
    (hearing.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧ hearing.reading.source.provision.edition = "2022-04-10" ∧ hearing.reading.source.provision.article = .ordinary 241 ∧ hearing.reading.source.provision.paragraph = "1" ∧ hearing.reading.source.quotation = "被告经传票传唤无正当理由拒不到庭，或者未经法庭许可中途退庭的，人民法院应当按期开庭或者继续开庭审理，对到庭的当事人诉讼请求、双方的诉辩理由以及已经提交的证据及其他诉讼材料进行审理后，可以依法缺席判决。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Procedural.CivilProcedure.AbsenceAndHearing
