import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十、八十二至八十四条：无期徒刑减刑起算与假释程序、考验期、监督义务

2023 年修正、2024-03-01 施行的现行《中华人民共和国刑法》总则文本
（`cn_08_001`，`corpus/criminal_law_general.md`）第八十条、第八十二条至第八十四条：
无期徒刑减为有期徒刑的刑期从裁定减刑之日起计算；假释依照第七十九条程序进行，
非经法定程序不得假释；有期徒刑的假释考验期限为没有执行完毕的刑期，无期徒刑为十年，
考验期限从假释之日起计算；被宣告假释的犯罪分子应当遵守四项监督管理规定。

本模块只核上述条文明列的起算日、程序步骤、考验期限数值与四项监督义务；
减刑实体条件（第七十八条）、假释实体条件（第八十一条）、假释期满的效果（第八十五条）与撤销假释（第八十六条）
由既有模块或另行专题处理。判决、裁定、执行机关建议、假释之日与实际履行情况
由外部事实核定；本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CriminalParoleProcedure

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值布尔提升成立的充要条件"]
private theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值合取成立的通用展开"]
private theorem all_established_iff (xs : List FactStatus) :
    FactStatus.all xs = .established ↔ ∀ x ∈ xs, x = .established :=
  FactStatus.all_eq_established_iff xs

/-! ## 一、第八十条：无期徒刑减为有期徒刑的刑期起算 -/

@[legal_model] structure LifeReductionStartFacts where
  /-- 裁定减刑之日（日序号）。 -/
  reductionRulingDay : Nat
  /-- 拟记录的减为有期徒刑刑期起算日（日序号）。 -/
  recordedStartDay : Nat
  deriving DecidableEq, Repr

@[legal_model] def art80LifeReductionStart :
    LegalModel (LifeReductionStartFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 80 "1"
       "无期徒刑减为有期徒刑的刑期，从裁定减刑之日起计算。"
     methods := [.literal]
     conclusion := "无期徒刑减为有期徒刑的刑期，从裁定减刑之日起计算；拟记录的起算日必须等于裁定减刑之日。"
     scopeNote := "只核第八十条刑期起算日；减刑裁定日、减刑幅度与减刑后实际执行期限另核。"
     assumptions := ["日期以同一尺度日序号表示，不自行换算日历日。"],
     externalFacts := ["裁定减刑之日，拟记录的减为有期徒刑刑期起算日。"] },
   fun f => FactStatus.ofBool (decide (f.recordedStartDay = f.reductionRulingDay))⟩

theorem art80_life_reduction_start_iff (f : LifeReductionStartFacts) :
    art80LifeReductionStart.expected f = .established ↔
      f.recordedStartDay = f.reductionRulingDay := by
  unfold art80LifeReductionStart
  simp only [ofBool_established_iff, decide_eq_true_eq]

theorem art80_life_reduction_start_edges :
    art80LifeReductionStart.expected ⟨100, 100⟩ = .established ∧
    art80LifeReductionStart.expected ⟨100, 101⟩ = .negated := by
  decide

/-! ## 二、第八十二条：假释依照第七十九条程序，非经法定程序不得假释 -/

@[legal_model] structure ParoleProcedureFacts where
  /-- 执行机关向中级以上人民法院提出建议书。 -/
  executiveRecommendation : FactStatus
  /-- 向中级以上人民法院提出。 -/
  intermediateOrHigherCourt : FactStatus
  /-- 人民法院组成合议庭审理。 -/
  collegialPanelHearing : FactStatus
  /-- 人民法院裁定予以假释。 -/
  rulingMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art82ParoleProcedure :
    LegalModel (ParoleProcedureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 82 "1"
       "对于犯罪分子的假释，依照本法第七十九条规定的程序进行。非经法定程序不得假释。"
     methods := [.literal, .systematic]
     conclusion := "假释依照第七十九条程序进行：执行机关向中级以上人民法院提出建议书，人民法院组成合议庭审理并裁定；非经法定程序不得假释。"
     scopeNote := "只核第八十二条转引第七十九条的程序步骤；建议书内容、合议庭组成、审理方式与裁定实体条件另核。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 79 "1"
         "对于犯罪分子的减刑，由执行机关向中级以上人民法院提出减刑建议书。人民法院应当组成合议庭进行审理，对确有悔改或者立功事实的，裁定予以减刑。非经法定程序不得减刑。",
         .relatedProvision, "第八十二条转引第七十九条程序，将减刑程序适用于假释。"⟩]
     externalFacts := ["是否由执行机关提出建议、是否向中级以上人民法院提出、是否组成合议庭审理、是否作出裁定。"] },
   fun f =>
     FactStatus.all [f.executiveRecommendation, f.intermediateOrHigherCourt,
       f.collegialPanelHearing, f.rulingMade]⟩

theorem art82_parole_procedure_iff (f : ParoleProcedureFacts) :
    art82ParoleProcedure.expected f = .established ↔
      f.executiveRecommendation = .established ∧
      f.intermediateOrHigherCourt = .established ∧
      f.collegialPanelHearing = .established ∧ f.rulingMade = .established := by
  unfold art82ParoleProcedure
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq]

theorem art82_parole_procedure_negated_iff (f : ParoleProcedureFacts) :
    art82ParoleProcedure.expected f = .negated ↔
      f.executiveRecommendation = .negated ∨
      f.intermediateOrHigherCourt = .negated ∨
      f.collegialPanelHearing = .negated ∨ f.rulingMade = .negated := by
  unfold art82ParoleProcedure
  rw [FactStatus.all_eq_negated_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]

theorem art82_parole_procedure_edges :
    art82ParoleProcedure.expected
      ⟨.established, .established, .established, .established⟩ = .established ∧
    art82ParoleProcedure.expected
      ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art82ParoleProcedure.expected
      ⟨.established, .established, .established, .negated⟩ = .negated := by
  decide

/-! ## 三、第八十三条：假释考验期限与起算 -/

@[legal_model, legal_non_action] inductive ParoleSentenceKind where
  | fixedTerm
  | life
  deriving DecidableEq, Repr

@[legal_model] def paroleSentenceKinds : LegalModel (List ParoleSentenceKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 83 "1"
       "有期徒刑的假释考验期限，为没有执行完毕的刑期；无期徒刑的假释考验期限为十年。"
     methods := [.literal]
     conclusion := "假释考验期限按原判刑种区分：有期徒刑为没有执行完毕的刑期；无期徒刑为十年。"
     scopeNote := "只列有期徒刑与无期徒刑两类原判刑种；其他刑种是否适用假释由第八十一条及外部规范核定。"
     externalFacts := ["原判刑种属于有期徒刑还是无期徒刑。"] },
   [.fixedTerm, .life]⟩

@[legal_model] def paroleSentenceKindsMapping :
    LegalModel.EnumerationMapping paroleSentenceKinds where
  entries := [
    ("有期徒刑", [.fixedTerm]),
    ("无期徒刑", [.life])]

theorem parole_sentence_kinds_exact (k : ParoleSentenceKind) :
    k ∈ paroleSentenceKinds.expected ↔ k = .fixedTerm ∨ k = .life := by
  cases k <;> simp [paroleSentenceKinds]

@[legal_model] structure ParoleTermFacts where
  sentenceKind : ParoleSentenceKind
  /-- 有期徒刑尚未执行完毕的刑期（整月）。 -/
  unservedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art83ParoleTerm :
    LegalModel (ParoleTermFacts → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 83 "1"
       "有期徒刑的假释考验期限，为没有执行完毕的刑期；无期徒刑的假释考验期限为十年。"
     methods := [.literal]
     conclusion := "有期徒刑的假释考验期限等于没有执行完毕的刑期；无期徒刑的假释考验期限为十年（120个月）。"
     scopeNote := "只核第八十三条第一款的考验期限；未执行完毕刑期的计算与无期徒刑、有期徒刑的认定由外部核定。"
     assumptions := ["以整月计，十年按 120 个月计；未执行完毕刑期为外部给定。"],
     externalFacts := ["原判刑种，有期徒刑尚未执行完毕的整月数。"] },
   fun f =>
     match f.sentenceKind with
     | .fixedTerm => f.unservedMonths
     | .life => 120⟩

theorem art83_parole_term_fixed (unservedMonths : Nat) :
    art83ParoleTerm.expected ⟨.fixedTerm, unservedMonths⟩ = unservedMonths := by
  rfl

theorem art83_parole_term_life (n : Nat) :
    art83ParoleTerm.expected ⟨.life, n⟩ = 120 := by
  rfl

@[legal_model] structure ParoleStartFacts where
  /-- 假释之日（日序号）。 -/
  paroleDay : Nat
  /-- 拟记录的假释考验期限起算日（日序号）。 -/
  recordedStartDay : Nat
  deriving DecidableEq, Repr

@[legal_model] def art83ParoleStart :
    LegalModel (ParoleStartFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 83 "2"
       "假释考验期限，从假释之日起计算。"
     methods := [.literal]
     conclusion := "假释考验期限从假释之日起计算；拟记录的起算日必须等于假释之日。"
     scopeNote := "只核第八十三条第二款起算日；假释之日的认定与日期换算由外部核定，日序号为同一尺度。"
     assumptions := ["日期以同一尺度日序号表示，不自行换算日历日。"],
     externalFacts := ["假释之日，拟记录的假释考验期限起算日。"] },
   fun f => FactStatus.ofBool (decide (f.recordedStartDay = f.paroleDay))⟩

theorem art83_parole_start_iff (f : ParoleStartFacts) :
    art83ParoleStart.expected f = .established ↔
      f.recordedStartDay = f.paroleDay := by
  unfold art83ParoleStart
  simp only [ofBool_established_iff, decide_eq_true_eq]

theorem art83_parole_start_edges :
    art83ParoleStart.expected ⟨300, 300⟩ = .established ∧
    art83ParoleStart.expected ⟨300, 301⟩ = .negated := by
  decide

/-! ## 四、第八十四条：被宣告假释的犯罪分子应当遵守的四项规定 -/

@[legal_model] structure ParoleConductFacts where
  /-- 遵守法律、行政法规，服从监督。 -/
  obeyLawsAndSupervision : FactStatus
  /-- 按照监督机关的规定报告自己的活动情况。 -/
  reportActivities : FactStatus
  /-- 遵守监督机关关于会客的规定。 -/
  observeMeetingRules : FactStatus
  /-- 离开所居住的市、县或者迁居，报经监督机关批准。 -/
  approvalForLeaveOrMove : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art84Compliance :
    LegalModel (ParoleConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 84 "1"
       "被宣告假释的犯罪分子，应当遵守下列规定：（一）遵守法律、行政法规，服从监督；（二）按照监督机关的规定报告自己的活动情况；（三）遵守监督机关关于会客的规定；（四）离开所居住的市、县或者迁居，应当报经监督机关批准。"
     methods := [.literal]
     conclusion := "被宣告假释的犯罪分子应当同时遵守四项规定：遵守法律、行政法规并服从监督；按监督机关规定报告活动情况；遵守会客规定；离开所居住的市、县或者迁居报经批准。"
     scopeNote := "只核第八十四条四项义务的遵守状态；监督机关的具体规定、离开或迁居的审批程序及违反义务的后果由外部规范核定。"
     externalFacts := ["是否遵守法律、行政法规并服从监督，是否按规定报告活动情况，是否遵守会客规定，离开或迁居是否报经批准。"] },
   fun f =>
     FactStatus.all [f.obeyLawsAndSupervision, f.reportActivities,
       f.observeMeetingRules, f.approvalForLeaveOrMove]⟩

theorem art84_compliance_iff (f : ParoleConductFacts) :
    art84Compliance.expected f = .established ↔
      f.obeyLawsAndSupervision = .established ∧
      f.reportActivities = .established ∧
      f.observeMeetingRules = .established ∧
      f.approvalForLeaveOrMove = .established := by
  unfold art84Compliance
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq]

theorem art84_compliance_negated_iff (f : ParoleConductFacts) :
    art84Compliance.expected f = .negated ↔
      f.obeyLawsAndSupervision = .negated ∨
      f.reportActivities = .negated ∨
      f.observeMeetingRules = .negated ∨
      f.approvalForLeaveOrMove = .negated := by
  unfold art84Compliance
  rw [FactStatus.all_eq_negated_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]

theorem art84_compliance_edges :
    art84Compliance.expected
      ⟨.established, .established, .established, .established⟩ = .established ∧
    art84Compliance.expected
      ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art84Compliance.expected
      ⟨.negated, .established, .established, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号与主要辅助来源，防止条文错位。
example :
    [(art80LifeReductionStart.reading.source.provision.article.base,
        art80LifeReductionStart.reading.source.provision.paragraph),
      (art82ParoleProcedure.reading.source.provision.article.base,
        art82ParoleProcedure.reading.source.provision.paragraph),
      (paroleSentenceKinds.reading.source.provision.article.base,
        paroleSentenceKinds.reading.source.provision.paragraph),
      (art83ParoleTerm.reading.source.provision.article.base,
        art83ParoleTerm.reading.source.provision.paragraph),
      (art83ParoleStart.reading.source.provision.article.base,
        art83ParoleStart.reading.source.provision.paragraph),
      (art84Compliance.reading.source.provision.article.base,
        art84Compliance.reading.source.provision.paragraph)].map (fun p => (p.1, p.2)) =
      [(80, "1"), (82, "1"), (83, "1"), (83, "1"), (83, "2"), (84, "1")] := rfl

example :
    [art80LifeReductionStart.reading, art82ParoleProcedure.reading,
      paroleSentenceKinds.reading, art83ParoleTerm.reading,
      art83ParoleStart.reading, art84Compliance.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[], [(79, "1")], [], [], [], []] := rfl

end CnLaw.Semantics.CriminalParoleProcedure
