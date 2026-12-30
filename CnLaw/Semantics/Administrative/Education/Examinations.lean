import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教育法》第九章第79、80条 · 国家教育考试
2021年4月29日第三次修正，修正决定自2021年4月30日起施行。采用全国目录施行日。
全国人大常委会公报 https://wb.flk.npc.gov.cn/flfg/PDF/ba429593bd6a484e8ef5638ef89ab9e5.pdf
逐人、逐组织核对各条触发条件；待定保留，否定仅指该路径。以下例子均为合成回归。
-/
namespace CnLaw.Semantics.Education.Examinations
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件，供两组名单的折叠证明复用"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "可判定命题转为三值事实时保持真值，供年限、金额和日数证明复用"]
private theorem check_established (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

/-! ## 第79条 考生 -/
@[legal_source] def candidateText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", 79, "1"⟩
  quotation := "考生在国家教育考试中有下列行为之一的，由组织考试的教育考试机构工作人员在考试现场采取必要措施予以制止并终止其继续参加考试；组织考试的教育考试机构可以取消其相关考试资格或者考试成绩；情节严重的，由教育行政部门责令停止参加相关国家教育考试一年以上三年以下；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任：（一）非法获取考试试题或者答案的；（二）携带或者使用考试作弊器材、资料的；（三）抄袭他人答案的；（四）让他人代替自己参加考试的；（五）其他以不正当手段获得考试成绩的作弊行为。"

@[legal_model, legal_action] inductive CandidateAct where
  | illegalAccess | carriedOrUsed | copied | usedProxy | otherCheating
  deriving DecidableEq, Repr

@[legal_model] def candidateActs : LegalModel (List CandidateAct) :=
  ⟨{ source := candidateText, methods := [.literal]
     conclusion := "第79条明列五项，任一项成立即可满足行为要件。第五项须独立核定以不正当手段获得考试成绩的作弊行为。"
     scopeNote := "共享层只记录实施行为（conduct），不由让人代考推定请求方式或报酬。具体要件由本条各项保留，共享概念不用于认定行为。"
     assumptions := ["同一行为人可同时符合多项，未查明不等于符合第五项。"]
     externalFacts := ["同一场考试中归属于该行为人的各项事实。"] },
    [.illegalAccess, .carriedOrUsed, .copied, .usedProxy, .otherCheating]⟩

@[legal_model] def candidateActMapping : LegalModel.EnumerationMapping candidateActs where
  entries :=
    [("非法获取考试试题或者答案的", [.illegalAccess]),
      ("携带或者使用考试作弊器材、资料的", [.carriedOrUsed]),
      ("抄袭他人答案的", [.copied]),
      ("让他人代替自己参加考试的", [.usedProxy]),
      ("其他以不正当手段获得考试成绩的作弊行为", [.otherCheating])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def candidateActionConcepts :
    LegalModel (CandidateAct → List Shared.ActionVocabulary.Action) :=
  ⟨candidateActs.reading, (fun _ => [.conduct])⟩

/-- 同一考试与行为人；后五项依原文顺序分别核定，可同时成立。 -/
@[legal_model] structure CandidateFacts where
  nationalExam : FactStatus
  candidate : FactStatus
  illegalAccess : FactStatus
  carriedOrUsed : FactStatus
  copied : FactStatus
  usedProxy : FactStatus
  otherCheating : FactStatus

/-- 现场制止并终止的义务、可取消资格或成绩的权限、拟停考整年数是否符合严重情节档。 -/
@[legal_model] def candidateMeasures (f : CandidateFacts) (serious : FactStatus) (years : Nat) :
    FactStatus × FactStatus × FactStatus :=
  let status : CandidateAct → FactStatus := fun
    | .illegalAccess => f.illegalAccess
    | .carriedOrUsed => f.carriedOrUsed
    | .copied => f.copied
    | .usedProxy => f.usedProxy
    | .otherCheating => f.otherCheating
  let acts := candidateActs.expected.foldr (fun act rest => (status act).or rest) .negated
  let applies := f.nationalExam.and (f.candidate.and acts)
  (applies, applies, (applies.and serious).and (.ofBool (decide (1 ≤ years ∧ years ≤ 3))))

@[legal_model] def candidateBinding :
    LegalModel (CandidateFacts → FactStatus → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := candidateText, methods := [.literal]
     conclusion := "之一表示择一即足。组织考试的教育考试机构工作人员须现场制止并终止，机构可以取消相关资格或成绩；严重才由教育行政部门责令停止参加相关国家教育考试。"
     scopeNote := "只核这三项，权限成立不表示已经取消，不判断治安或刑事责任。"
     assumptions := ["停考按整年提案核对，含两端，不判断起止日期。让他人代考不要求有偿。"]
     externalFacts := ["考试性质、考生身份、五项行为（含兜底项完整要件）和严重程度。"] },
    candidateMeasures⟩

theorem candidate_iff (f : CandidateFacts) (s : FactStatus) (y : Nat) :
    let m := candidateMeasures f s y
    (m.1 = .established ↔ f.nationalExam = .established ∧ f.candidate = .established ∧
      (f.illegalAccess = .established ∨ f.carriedOrUsed = .established ∨ f.copied = .established ∨
       f.usedProxy = .established ∨ f.otherCheating = .established)) ∧
    m.2.1 = m.1 ∧
    (m.2.2 = .established ↔ m.1 = .established ∧ s = .established ∧ 1 ≤ y ∧ y ≤ 3) := by
  simp only [candidateMeasures, candidateActs, List.foldr, FactStatus.and_eq_established_iff,
    or_established, reduceCtorEq, or_false,
    check_established, and_assoc, and_self]

example :
    let f : CandidateFacts := ⟨.established, .established, .negated, .negated, .negated,
      .established, .undetermined⟩
    candidateMeasures f .negated 1 = (.established, .established, .negated) ∧
    (candidateMeasures f .undetermined 1).2.2 = .undetermined ∧
    (candidateMeasures f .established 0).2.2 = .negated ∧
    (candidateMeasures f .established 1).2.2 = .established ∧
    (candidateMeasures f .established 3).2.2 = .established ∧
    (candidateMeasures f .established 4).2.2 = .negated ∧
    (candidateMeasures { f with candidate := .negated } .established 1).1 = .negated := by decide

/-! ## 第80条 扰乱考试秩序 -/
@[legal_source] def orderText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_024", "2021-04-30", 80, "1"⟩
  quotation := "任何组织或者个人在国家教育考试中有下列行为之一，有违法所得的，由公安机关没收违法所得，并处违法所得一倍以上五倍以下罚款；情节严重的，处五日以上十五日以下拘留；构成犯罪的，依法追究刑事责任；属于国家机关工作人员的，还应当依法给予处分：（一）组织作弊的；（二）通过提供考试作弊器材等方式为作弊提供帮助或者便利的；（三）代替他人参加考试的；（四）在考试结束前泄露、传播考试试题或者答案的；（五）其他扰乱考试秩序的行为。"

@[legal_model, legal_action] inductive OrderAct where
  | organized | facilitated | satForAnother | disclosedOrSpread | otherDisruption
  deriving DecidableEq, Repr

@[legal_model] def orderActs : LegalModel (List OrderAct) :=
  ⟨{ source := orderText, methods := [.literal]
     conclusion := "第80条明列五项，任一项成立即可满足行为要件。第四项同时要求泄露或传播与结束前，末项须独立核定。"
     scopeNote := "组织、帮助和传递信息分别提取 organize、assist 和 convey，代考和兜底项仅提取实施行为（conduct）。具体要件由本条各项保留，共享概念不用于认定行为。"
     assumptions := ["同一行为人可同时符合多项，未查明不等于符合第五项。"]
     externalFacts := ["同一场考试中归属于该行为人的各项事实。"] },
    [.organized, .facilitated, .satForAnother, .disclosedOrSpread, .otherDisruption]⟩

@[legal_model] def orderActMapping : LegalModel.EnumerationMapping orderActs where
  entries :=
    [("组织作弊的", [.organized]),
      ("通过提供考试作弊器材等方式为作弊提供帮助或者便利的", [.facilitated]),
      ("代替他人参加考试的", [.satForAnother]),
      ("在考试结束前泄露、传播考试试题或者答案的", [.disclosedOrSpread]),
      ("其他扰乱考试秩序的行为", [.otherDisruption])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def orderActionConcepts :
    LegalModel (OrderAct → List Shared.ActionVocabulary.Action) :=
  ⟨orderActs.reading, (fun
      | .organized => [.organize]
      | .facilitated => [.assist]
      | .disclosedOrSpread => [.convey]
      | .satForAnother | .otherDisruption => [.conduct])⟩

/-- 组织或个人。第四项拆成泄露或传播事实与时点，末项须独立核定。 -/
@[legal_model] structure OrderFacts where
  nationalExam : FactStatus
  organized : FactStatus
  facilitated : FactStatus
  satForAnother : FactStatus
  disclosedOrSpread : FactStatus
  beforeEnd : FactStatus
  otherDisruption : FactStatus

@[legal_model] def disruption (f : OrderFacts) : FactStatus :=
  let status : OrderAct → FactStatus := fun
    | .organized => f.organized
    | .facilitated => f.facilitated
    | .satForAnother => f.satForAnother
    | .disclosedOrSpread => f.disclosedOrSpread.and f.beforeEnd
    | .otherDisruption => f.otherDisruption
  let acts := orderActs.expected.foldr (fun act rest => (status act).or rest) .negated
  f.nationalExam.and acts

@[legal_model] def disruptionBinding : LegalModel (OrderFacts → FactStatus) :=
  ⟨{ source := orderText, methods := [.literal]
     conclusion := "任何组织或个人均可进入行为判断。结束前只限定第四项的泄露或传播试题或者答案，其他四项各自足够。"
     scopeNote := "行为命中尚未判断所得、情节或责任；第二项不限于提供器材。"
     assumptions := ["恰在结束时不属结束前，不自动归入第五项。"]
     externalFacts := ["国家教育考试属性、各项行为、实际结束时点与行为先后关系。"] }, disruption⟩

theorem disruption_iff (f : OrderFacts) :
    disruption f = .established ↔ f.nationalExam = .established ∧
      (f.organized = .established ∨ f.facilitated = .established ∨ f.satForAnother = .established ∨
       (f.disclosedOrSpread = .established ∧ f.beforeEnd = .established) ∨
       f.otherDisruption = .established) := by
  simp only [disruption, orderActs, List.foldr, FactStatus.and_eq_established_iff,
    or_established, reduceCtorEq, or_false]

example :
    let f : OrderFacts := ⟨.established, .negated, .negated, .negated, .established, .negated, .negated⟩
    disruption f = .negated ∧
    disruption { f with beforeEnd := .established } = .established ∧
    disruption { f with beforeEnd := .undetermined } = .undetermined ∧
    disruption { f with otherDisruption := .established } = .established := by decide

/-- 违法所得和拟并处罚款均为分。返回没收触发状态及并处罚款提案是否合档。 -/
@[legal_model] def monetary (f : OrderFacts) (gain : Option Nat) (fine : Nat) :
    FactStatus × FactStatus :=
  match gain with
  | none => ((disruption f).and .undetermined,
      (disruption f).and (if fine = 0 then .negated else .undetermined))
  | some g =>
    let confiscate := (disruption f).and (.ofBool (decide (0 < g)))
    (confiscate, confiscate.and (.ofBool (decide (g ≤ fine ∧ fine ≤ 5 * g))))

/-- 违法所得未明时已排除扰乱行为则两项均否定，零罚款也不能满足并罚。 -/
theorem monetary_status (f : OrderFacts) (gain : Option Nat) (fine : Nat) :
    monetary f gain fine =
      match gain with
      | none =>
        let pending := if disruption f = .negated then FactStatus.negated else .undetermined
        (pending, if fine = 0 then .negated else pending)
      | some g =>
        let confiscate := if 0 < g then disruption f else FactStatus.negated
        (confiscate, if g ≤ fine ∧ fine ≤ 5 * g then confiscate else .negated) := by
  cases gain with
  | none =>
    simp only [monetary]
    cases disruption f <;> split <;> rfl
  | some g =>
    by_cases h : 0 < g <;> by_cases b : g ≤ fine ∧ fine ≤ 5 * g <;>
      simp [monetary, h, b, FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]

@[legal_model] def monetaryBinding :
    LegalModel (OrderFacts → Option Nat → Nat → FactStatus × FactStatus) :=
  ⟨{ source := orderText, methods := [.literal]
     conclusion := "有违法所得才由公安机关没收该所得并处一至五倍罚款。并处排除以零额省略罚款。"
     scopeNote := "仅本条普通财产处罚，不推断个案减免。"
     assumptions := ["some 0 表示确认无所得，none 表示有无及数额均待核；金额按分。"]
     externalFacts := ["行为是否命中及可归属于该行为人的违法所得。"] }, monetary⟩

theorem monetary_iff (f : OrderFacts) (g n : Nat) :
    ((monetary f (some g) n).1 = .established ↔ disruption f = .established ∧ 0 < g) ∧
    ((monetary f (some g) n).2 = .established ↔
      disruption f = .established ∧ 0 < g ∧ g ≤ n ∧ n ≤ 5 * g) := by
  simp only [monetary, FactStatus.and_eq_established_iff, check_established, and_assoc, and_self]

theorem unknown_gain (f : OrderFacts) (n : Nat) :
    (monetary f none n).1 ≠ .established ∧ (monetary f none n).2 ≠ .established := by
  simp [monetary, FactStatus.and_eq_established_iff]
  split <;> simp

/-- 拘留只查询个人本人，组织责任不转嫁。情节严重独立于违法所得。 -/
@[legal_model] def detention (f : OrderFacts) (individual serious : FactStatus) (days : Nat) :
    FactStatus :=
  (disruption f).and (individual.and (serious.and (.ofBool (decide (5 ≤ days ∧ days ≤ 15)))))

@[legal_model] def detentionBinding :
    LegalModel (OrderFacts → FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := orderText, methods := [.literal]
     conclusion := "分号后另列严重情节，故对个人核对五至十五日拘留时不再要求违法所得。"
     scopeNote := "只核本人拘留档，未推定组织负责人责任、犯罪或国家机关工作人员处分。"
     assumptions := ["按整日核对，拘留以自然人为对象。"]
     externalFacts := ["行为归属、个人身份及严重程度。"] }, detention⟩

theorem detention_iff (f : OrderFacts) (i s : FactStatus) (d : Nat) :
    detention f i s d = .established ↔ disruption f = .established ∧ i = .established ∧
      s = .established ∧ 5 ≤ d ∧ d ≤ 15 := by
  simp only [detention, FactStatus.and_eq_established_iff, check_established]

example :
    let f : OrderFacts := ⟨.established, .negated, .negated, .established, .negated, .negated, .negated⟩
    monetary f none 1 = (.undetermined, .undetermined) ∧
    monetary f (some 0) 0 = (.negated, .negated) ∧
    monetary f (some 1) 0 = (.established, .negated) ∧
    (monetary f (some 1) 1).2 = .established ∧
    (monetary f (some 1) 5).2 = .established ∧
    (monetary f (some 1) 6).2 = .negated ∧
    (monetary f (some 2) 1).2 = .negated ∧
    detention f .established .established 4 = .negated ∧
    detention f .established .established 5 = .established ∧
    detention f .established .established 15 = .established ∧
    detention f .established .established 16 = .negated ∧
    detention f .negated .established 5 = .negated ∧
    detention f .established .negated 5 = .negated := by decide

end CnLaw.Semantics.Education.Examinations
