import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.CopyrightOwnership

/-!
《中华人民共和国著作权法》第十七条及第十九条（2020 年修正，2021-06-01 起施行）。
https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html
https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html
限已定类的视听作品，排除另行转让。主体编号也可代表共同享有权利的一组主体。
-/

namespace CnLaw.Semantics.AudiovisualCopyright

open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive Kind where
  | film | televisionDrama | other
  deriving DecidableEq, Repr

/-- 尚未查明约定情况与已认定约定不明确分开。 -/
@[legal_model, legal_non_action] inductive Agreement where
  | absent | unclear | clear (holder : Nat) | unknown
  deriving DecidableEq, Repr

-- 第二款的约定归属规则见 agreedTitleModel。编号来自个案，不能用示例编号代替法定词项。
attribute [legal_auxiliary "外部查明的约定权利人编号载体，条文没有列举编号"] Agreement.clear
attribute [legal_auxiliary "尚未查明约定情况的证据状态，不触发第二款法定兜底"] Agreement.unknown

@[legal_model] structure Whole where
  kind : Kind
  producer : Nat
  agreement : Agreement
  deriving Repr

/-- 第一、二款仅处理整体归属，不据此判断署名权或报酬。 -/
@[legal_model] def owner (w : Whole) : Option Nat :=
  match w.kind, w.agreement with
  | .other, .clear h => some h
  | .other, .unknown => none
  | _, _ => some w.producer

/-- 每次核验一个内含作品及其作者的一项具体权利。剧本、音乐只是例示。 -/
@[legal_model] structure Component where
  author : Nat
  usableSeparately : FactStatus
  holdsRight : FactStatus
  deriving Repr

/-- 对指定主体，核验第三款单独行权的依据。否定仅表示该路径不成立。 -/
@[legal_model] def assess (w : Whole) (c : Component) (claimant : Nat) : Option Nat × FactStatus :=
  (owner w, (FactStatus.ofBool (decide (claimant = c.author))).and
    (c.usableSeparately.and c.holdsRight))

@[legal_model] def ownershipRule : LegalModel (Whole → Option Nat) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "1"
      "视听作品中的电影作品、电视剧作品的著作权由制作者享有，但编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬。").literalModel
    "电影和电视剧归制作者，其他视听作品依约定，未约定或约定不明确时依法由制作者享有。"
    "仅核整体初始归属。约定情况待查不等于约定不明确，作者署名、获酬另核。" owner
    (supporting := [⟨(LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "2"
      "前款规定以外的视听作品的著作权归属由当事人约定；没有约定或者约定不明确的，由制作者享有，但作者享有署名权和获得报酬的权利。"),
      .relatedProvision, "第二款适用于第一款以外的视听作品。"⟩])
    (externalFacts := ["类别、制作者和约定情况，明确约定时须已核定权利人。"])

@[legal_model] def componentRule : LegalModel (Whole → Component → Nat → Option Nat × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "3"
      "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权。").literalModel
    "内含作品的作者可以单独行使其对可单独使用的作品享有的著作权。"
    "独立核一项具体权利，整体归属沿用第一、二款。非作者仅排除第三款路径。" assess
    (supporting := [⟨(LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "1"
      "视听作品中的电影作品、电视剧作品的著作权由制作者享有，但编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬。"),
      .relatedProvision, "电影和电视剧的整体归属。"⟩,
      ⟨(LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "2"
      "前款规定以外的视听作品的著作权归属由当事人约定；没有约定或者约定不明确的，由制作者享有，但作者享有署名权和获得报酬的权利。"),
      .relatedProvision, "其他视听作品的整体归属。"⟩])
    (externalFacts := ["内含关系、已查明的作者和主张人身份、可单独使用性及该项权利归属。"])

theorem producer_for_film_or_drama (w : Whole)
    (h : w.kind = .film ∨ w.kind = .televisionDrama) :
    owner w = some w.producer := by
  rcases h with h | h <;> simp [owner, h]

theorem other_fallback (p : Nat) (a : Agreement) (h : a = .absent ∨ a = .unclear) :
    owner ⟨.other, p, a⟩ = some p := by
  rcases h with rfl | rfl <;> rfl

theorem unresolved_iff (w : Whole) :
    owner w = none ↔ w.kind = .other ∧ w.agreement = .unknown := by
  rcases w with ⟨k, p, a⟩
  cases k <;> cases a <;> simp [owner]

/-- 明确约给制作者本人仍按约定处理，不能从结果归制作者反推没有约定。 -/
theorem nonproducer_iff (w : Whole) (x : Nat) :
    (owner w = some x ∧ x ≠ w.producer) ↔
      w.kind = .other ∧ w.agreement = .clear x ∧ x ≠ w.producer := by
  rcases w with ⟨k, p, a⟩
  cases k <;> cases a <;> simp [owner] <;> grind

theorem separate_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .established ↔
      x = c.author ∧ c.usableSeparately = .established ∧ c.holdsRight = .established := by
  by_cases h : x = c.author <;>
    simp [assess, FactStatus.and_eq_established_iff, h, FactStatus.ofBool]

theorem negated_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .negated ↔
      x ≠ c.author ∨ c.usableSeparately = .negated ∨ c.holdsRight = .negated := by
  rcases c with ⟨y, u, r⟩
  by_cases h : x = y <;> cases u <;> cases r <;>
    simp [assess, h, FactStatus.ofBool, FactStatus.and]

theorem pending_iff (w : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = .undetermined ↔
      x = c.author ∧ c.usableSeparately ≠ .negated ∧ c.holdsRight ≠ .negated ∧
        (c.usableSeparately = .undetermined ∨ c.holdsRight = .undetermined) := by
  rcases c with ⟨y, u, r⟩
  by_cases h : x = y <;> cases u <;> cases r <;>
    simp [assess, h, FactStatus.ofBool, FactStatus.and]

theorem separate_invariant (w w' : Whole) (c : Component) (x : Nat) :
    (assess w c x).2 = (assess w' c x).2 := rfl

/-- 任意整体权利人都可与同一作者的单独行权并存，包括与制作者不同的主体。 -/
theorem agreement_and_separate (p h : Nat) (c : Component)
    (hu : c.usableSeparately = .established) (hr : c.holdsRight = .established) :
    assess ⟨.other, p, .clear h⟩ c c.author = (some h, .established) ∧
    assess ⟨.other, p, .unclear⟩ c c.author = (some p, .established) ∧
    assess ⟨.other, p, .absent⟩ c c.author = (some p, .established) := by
  simp [assess, owner, hu, hr, FactStatus.ofBool, FactStatus.and]

-- 已认定属于其他视听作品的短视频，制作者 0、甲 1、配乐作者乙 2。
example : assess ⟨.other, 0, .clear 1⟩ ⟨2, .established, .established⟩ 2 =
    (some 1, .established) := by decide

example : assess ⟨.other, 0, .unclear⟩ ⟨2, .established, .established⟩ 2 =
    (some 0, .established) := by decide

/-- 第十七条第三款与第十九条。限委托创作的内含作品中，初始单一归属
足以确定持有人的一项财产权。author 与 contractor 分别核定，不从受托推断作者。
clear 表示有明确归属条款，holder 仅填据此查明的权利人。 -/
@[legal_model] def commissionedComponent :
    LegalModel (Whole → Nat → Nat → FactStatus → FactStatus → Option Nat → Option Nat × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "3"
      "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权。").literalModel
    "以委托创作的初始归属核对作者是否持有该项权利，再核其单独行权依据。"
    "仅核已知作者本人主张。共有人、署名权、另有处分或归属竞合时另查。"
    (fun w author contractor usable clear holder =>
      let held := match CopyrightOwnership.commission.expected .established contractor clear holder with
        | none => FactStatus.undetermined
        | some x => FactStatus.ofBool (decide (x = author))
      assess w ⟨author, usable, held⟩ author)
    (methods := [.literal, .systematic])
    (supporting := [⟨(LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 19) "1"
      "受委托创作的作品，著作权的归属由委托人和受托人通过合同约定。合同未作明确约定或者没有订立合同的，著作权属于受托人。"),
      .relatedProvision, "没有合同或合同未作明确约定时归受托人，事实待查时不推定。"⟩])
    (externalFacts := ["已确认委托创作及第十九条适用，作者、受托人、独立使用性与合同事实。"])

theorem commissioned_established_iff (w : Whole) (a b : Nat) (u d : FactStatus) (h : Option Nat) :
    (commissionedComponent.expected w a b u d h).2 = .established ↔
      u = .established ∧ ((d = .negated ∧ h = none ∧ b = a) ∨
        (d = .established ∧ h = some a)) := by
  have he := CopyrightOwnership.commission_owner .established b d h a
  simp only [true_and, eq_self] at he
  rw [← he]
  simp only [commissionedComponent, LawSource.SourceText.literalModel, LegalModel.literal, separate_iff]
  cases CopyrightOwnership.commission.expected .established b d h with
  | none => simp
  | some x => by_cases hx : x = a <;> simp [hx, FactStatus.ofBool]

/-- 已核定单一权利人。归作者时取决于可单用性，归他人时不支持作者据此行权。 -/
theorem commissioned_known (w : Whole) (a b x : Nat) (u d : FactStatus) (h : Option Nat)
    (hp : CopyrightOwnership.commission.expected .established b d h = some x) :
    commissionedComponent.expected w a b u d h =
      (owner w, if x = a then u else .negated) := by
  by_cases hx : x = a <;> cases u <;>
    simp [commissionedComponent, LawSource.SourceText.literalModel, LegalModel.literal,
      hp, hx, assess, FactStatus.ofBool, FactStatus.and]

/-- 委托归属未定时，已否定可单用性仍排除本款依据。 -/
theorem commissioned_pending (w : Whole) (a b : Nat) (u d : FactStatus) (h : Option Nat)
    (hp : CopyrightOwnership.commission.expected .established b d h = none) :
    commissionedComponent.expected w a b u d h =
      (owner w, if u = .negated then .negated else .undetermined) := by
  cases u <;> simp [commissionedComponent, LawSource.SourceText.literalModel, LegalModel.literal,
    hp, assess, FactStatus.ofBool, FactStatus.and]

/-- 只改变委托合同归属信息。整体约定待查时仍可能分别得到三种单独行权结果。 -/
theorem independent_agreements (p a x : Nat) (hne : x ≠ a) :
    let w : Whole := ⟨.other, p, .unknown⟩
    commissionedComponent.expected w a a .established .negated none = (none, .established) ∧
    commissionedComponent.expected w a a .established .undetermined none = (none, .undetermined) ∧
    commissionedComponent.expected w a a .established .established (some x) = (none, .negated) := by
  simp [commissionedComponent, LawSource.SourceText.literalModel, LegalModel.literal,
    CopyrightOwnership.commission, assess, owner, FactStatus.ofBool, FactStatus.and, hne]

/-- 第十七条规范分句中的权利和归属依据。列举的是文字含义，不能据此认定合同事实。 -/
@[legal_model, legal_non_action] inductive Clause where
  | producerTitle (kind : Kind)
  | attribution | contractualPay
  | agreedTitle (kind : Kind)
  | fallbackTitle (reason : Agreement)
  | remuneration
  | separateExercise
  deriving DecidableEq

@[legal_model] def producerTitleModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "1"
      "视听作品中的电影作品、电视剧作品的著作权由制作者享有").literalModel
    "制作者享有视听作品中的电影作品、电视剧作品的著作权。" "电影、电视剧的整体初始归属。" [.producerTitle .film, .producerTitle .televisionDrama]

@[legal_model] def producerTitleMapping : LegalModel.EnumerationMapping producerTitleModel :=
  producerTitleModel.mapSingleExplicit
    "视听作品中的电影作品、电视剧作品的著作权由制作者享有" [.producerTitle .film, .producerTitle .televisionDrama]

@[norm_projection] def producerTitleProjection : LegalModel.EnumerationProjection producerTitleModel :=
  producerTitleMapping.statement .right "制作者"
    (decode := producerTitleMapping.decodeExact "享有视听作品中的电影作品、电视剧作品的著作权"
      "视听作品中的电影作品、电视剧作品的著作权由制作者享有")
    (prerequisites := ["视听作品中的电影作品、电视剧作品"])

@[legal_model] def contractualPayModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "1"
      "但编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬。").literalModel
    "编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬。" "电影、电视剧的作者范围开放。依与制作者签订的合同获酬，未判给付。" [.attribution, .contractualPay]

@[legal_model] def contractualPayMapping : LegalModel.EnumerationMapping contractualPayModel :=
  contractualPayModel.mapSingleExplicit
    "但编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬" [.attribution, .contractualPay]

@[norm_projection] def contractualPayProjection : LegalModel.EnumerationProjection contractualPayModel :=
  contractualPayMapping.statement .right "编剧、导演、摄影、作词、作曲等作者"
    (decode := contractualPayMapping.decodeExact "享有署名权，并有权按照与制作者签订的合同获得报酬"
      "但编剧、导演、摄影、作词、作曲等作者享有署名权，并有权按照与制作者签订的合同获得报酬")
    (prerequisites := ["视听作品中的电影作品、电视剧作品"])

@[legal_model] def agreedTitleModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "2"
      "前款规定以外的视听作品的著作权归属由当事人约定；").literalModel
    "当事人约定前款规定以外的视听作品的著作权归属。" "适用于电影、电视剧以外的视听作品。" [.agreedTitle .other]

@[legal_model] def agreedTitleMapping : LegalModel.EnumerationMapping agreedTitleModel :=
  agreedTitleModel.mapSingleExplicit
    "前款规定以外的视听作品的著作权归属由当事人约定" [.agreedTitle .other]

@[norm_projection] def agreedTitleProjection : LegalModel.EnumerationProjection agreedTitleModel :=
  agreedTitleMapping.statement .procedure "当事人"
    (decode := agreedTitleMapping.decodeExact "约定前款规定以外的视听作品的著作权归属"
      "前款规定以外的视听作品的著作权归属由当事人约定")
    (prerequisites := ["前款规定以外的视听作品"])

@[legal_model] def fallbackTitleModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "2"
      "没有约定或者约定不明确的，由制作者享有").literalModel
    "制作者享有著作权。" "承接第二款首句，限其他视听作品。约定情况未查明不触发本句。" [.fallbackTitle .absent, .fallbackTitle .unclear]

@[legal_model] def fallbackTitleMapping : LegalModel.EnumerationMapping fallbackTitleModel :=
  fallbackTitleModel.mapSingleExplicit
    "没有约定或者约定不明确的，由制作者享有" [.fallbackTitle .absent, .fallbackTitle .unclear]

@[norm_projection] def fallbackTitleProjection : LegalModel.EnumerationProjection fallbackTitleModel :=
  fallbackTitleMapping.statement .right "制作者"
    (decode := fallbackTitleMapping.decodeExact "享有著作权"
      "没有约定或者约定不明确的，由制作者享有")
    (prerequisites := ["没有约定或者约定不明确"])

@[legal_model] def remunerationModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "2"
      "但作者享有署名权和获得报酬的权利。").literalModel
    "作者享有署名权和获得报酬的权利。" "保留其他视听作品的但书，明确约定时的适用范围另核。" [.attribution, .remuneration]

@[legal_model] def remunerationMapping : LegalModel.EnumerationMapping remunerationModel :=
  remunerationModel.mapSingleExplicit
    "但作者享有署名权和获得报酬的权利" [.attribution, .remuneration]

@[norm_projection] def remunerationProjection : LegalModel.EnumerationProjection remunerationModel :=
  remunerationMapping.statement .right "作者"
    (decode := remunerationMapping.decodeExact "享有署名权和获得报酬的权利"
      "但作者享有署名权和获得报酬的权利")
    (prerequisites := ["前款规定以外的视听作品"])

@[legal_model] def separateExerciseModel : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_004", "2020-11-11"⟩ (.ordinary 17) "3"
      "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权。").literalModel
    "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权。" "剧本、音乐仅为例示。单独行使限作者自己的著作权。" [.separateExercise]

@[legal_model] def separateExerciseMapping : LegalModel.EnumerationMapping separateExerciseModel :=
  separateExerciseModel.mapSingleExplicit
    "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权" [.separateExercise]

@[norm_projection] def separateExerciseProjection : LegalModel.EnumerationProjection separateExerciseModel :=
  separateExerciseMapping.statement .right "视听作品中的剧本、音乐等可以单独使用的作品的作者"
    (decode := separateExerciseMapping.decodeExact "有权单独行使其著作权"
      "视听作品中的剧本、音乐等可以单独使用的作品的作者有权单独行使其著作权")
    (prerequisites := ["剧本、音乐等可以单独使用"])

/-- 用第一、二款三个归属分句的映射值刻画整体归属。第二款兜底承接款首作品范围。
约定指定的权利人取任意编号，包括制作者本人。 -/
theorem owner_from_clauses_iff (w : Whole) (x : Nat) :
    owner w = some x ↔
      (.producerTitle w.kind ∈ producerTitleModel.expected ∧ x = w.producer) ∨
      (.agreedTitle w.kind ∈ agreedTitleModel.expected ∧
        (w.agreement = .clear x ∨
          (.fallbackTitle w.agreement ∈ fallbackTitleModel.expected ∧ x = w.producer))) := by
  rcases w with ⟨k, p, a⟩
  cases k <;> cases a <;>
    simp [owner, producerTitleModel, agreedTitleModel, fallbackTitleModel,
      LawSource.SourceText.literalModel, LegalModel.literal, eq_comm]

end CnLaw.Semantics.AudiovisualCopyright
