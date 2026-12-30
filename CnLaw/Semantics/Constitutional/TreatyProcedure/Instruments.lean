import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国缔结条约程序法》（1990年12月28日通过、公布并施行）

第七条第四款、第八条第二款。先区分文书签署要求，再按双边、多边核对外交部的办理方式。
仅核对所提方案是否满足该款明列要素。适用款次已选定，批准或核准是否完成仍可待定。
不判断前置决定是否合法、条约何时生效或第十条的异种国内程序通知。
-/
namespace CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments
open CnLaw CnLaw.Organization

/-- 按本法对应款次区分两类程序。批准适用于条约和重要协定，
核准适用于协定和其他具有条约性质的文件。 -/
@[legal_model, legal_non_action] inductive Procedure where
  | ratification
  | approval
  deriving DecidableEq, Repr

/-- 仅区分对外手续涉及的双边和多边关系。 -/
@[legal_model, legal_non_action] inductive Parties where
  | bilateral
  | multilateral
  deriving DecidableEq, Repr

/-- 拟办理的完整动作。互换和照会均针对缔约另一方，交存区分两类法定受领者。
单方发照会未达到相互通知。其他对象或方式归入 other。 -/
@[legal_model, legal_action] inductive Action where
  | exchange
  | depositState
  | depositOrganization
  | mutualApprovalNotes
  | unilateralNote
  | other
  deriving DecidableEq, Repr

/-- 签署人身份。副署另行核实，不能代替签署。 -/
@[legal_model, legal_non_action] inductive Signer where
  | president
  | premier
  | foreignMinister
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "单方发出照会是检验相互通知条件的反例，未列为办理方式"] Action.unilateralNote
attribute [legal_auxiliary "容纳两款未列的办理方式或受领对象"] Action.other
attribute [legal_auxiliary "容纳两款明列签署人以外的身份"] Signer.other

/-- 只核对相应文书的明列签署要素。核准书不以外交部长另行副署为条件。 -/
@[legal_model] def signature (p : Procedure) (s : Signer) (ministerCountersigned : FactStatus) :
    FactStatus :=
  match p with
  | .ratification => (FactStatus.ofBool (s == .president)).and ministerCountersigned
  | .approval => .ofBool (s == .premier || s == .foreignMinister)

/-- 按适用款次和缔约方结构核对动作。互换、交存的标的为该程序对应的文书。 -/
@[legal_model] def listed (p : Procedure) (b : Parties) (a : Action) : Bool :=
  match b, a with
  | .bilateral, .exchange => true
  | .bilateral, .mutualApprovalNotes => decide (p = .approval)
  | .multilateral, .depositState | .multilateral, .depositOrganization => true
  | _, _ => false

/-- 完成相应批准或核准、由外交部办理、方式符合列举，三项分别核实。
照会分支不额外要求提交核准书。此处不鉴定所持文书的签名。 -/
@[legal_model] def handling (p : Procedure) (b : Parties) (a : Action)
    (completed byMinistry : FactStatus) : FactStatus :=
  FactStatus.all [completed, byMinistry, .ofBool (listed p b a)]

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_020", "1990-12-28", .ordinary 7, "4"⟩
  quotation := "双边条约和重要协定经批准后，由外交部办理与缔约另一方互换批准书的手续；多边条约和重要协定经批准后，由外交部办理向条约、协定的保存国或者国际组织交存批准书的手续。批准书由中华人民共和国主席签署，外交部长副署。"

@[legal_model] def ratificationRules :=
  LegalModel.mk
    { source := art7, methods := [.literal]
      conclusion := "按双边与多边分别匹配互换与交存。主席签署和外交部长副署分属两个角色，须同时具备。"
      scopeNote := "仅第七条批准后的明列手续及批准书签署，不推定完成批准。"
      assumptions := ["以单次拟办动作核对，交存对象限相应保存国或国际组织。"]
      externalFacts := ["条约或重要协定的双多边属性、批准状态、办理机关、受领者资格及签署副署事实。"] }
    (signature .ratification, listed .ratification, handling .ratification)

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_020", "1990-12-28", .ordinary 8, "2"⟩
  quotation := "协定和其他具有条约性质的文件经核准后，属于双边的，由外交部办理与缔约另一方互换核准书或者以外交照会方式相互通知业已核准的手续；属于多边的，由外交部办理向有关保存国或者国际组织交存核准书的手续。核准书由国务院总理签署，也可以由外交部长签署。"

@[legal_model] def approvalRules :=
  LegalModel.mk
    { source := art8, methods := [.literal]
      conclusion := "双边的或者连接互换与相互通知，未延伸至多边交存。也可以使外交部长成为可单独签署核准书的人选。"
      scopeNote := "仅第八条核准后的明列手续及核准书签署，不推断具体协定允许任意选用方式。引文采用仓内固定全国语料文本“交存核准书”（外交部网页版作“交存该核准书”，不影响核准书交存规则）。"
      assumptions := ["相互通知指以外交照会相互通知业已核准，区别于单方发出。"]
      externalFacts := ["协定或其他具有条约性质的文件的双多边属性、核准状态、办理机关、通知内容、交存对象和签署人。"] }
    (signature .approval, listed .approval, handling .approval)

/-! ## 两款明列范围

Procedure 标识适用程序，不表示作出批准或核准决定的行为。
办理方式按程序、缔约方结构和动作组合核对。签署人名单只列签署人，不含副署人，
以副署已核实来隔离身份条件，实际副署状态仍由 signature 单独核对。 -/

@[legal_model] def ratificationMethods : LegalModel (List (Procedure × Parties × Action)) :=
  LegalModel.mk ratificationRules.reading
    ([(.ratification, .bilateral, .exchange),
       (.ratification, .multilateral, .depositState),
       (.ratification, .multilateral, .depositOrganization)].filter fun (p, b, a) => listed p b a)

@[legal_model] def ratificationMethodsMapping : LegalModel.EnumerationMapping ratificationMethods where
  entries :=
    [("与缔约另一方互换批准书",
        [(.ratification, .bilateral, .exchange)]),
     ("向条约、协定的保存国或者国际组织交存批准书",
        [(.ratification, .multilateral, .depositState), (.ratification, .multilateral, .depositOrganization)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def approvalMethods : LegalModel (List (Procedure × Parties × Action)) :=
  LegalModel.mk approvalRules.reading
    ([(.approval, .bilateral, .exchange),
       (.approval, .bilateral, .mutualApprovalNotes),
       (.approval, .multilateral, .depositState),
       (.approval, .multilateral, .depositOrganization)].filter fun (p, b, a) => listed p b a)

@[legal_model] def approvalMethodsMapping : LegalModel.EnumerationMapping approvalMethods where
  entries :=
    [("与缔约另一方互换核准书或者以外交照会方式相互通知业已核准",
        [(.approval, .bilateral, .exchange), (.approval, .bilateral, .mutualApprovalNotes)]),
     ("向有关保存国或者国际组织交存核准书",
        [(.approval, .multilateral, .depositState), (.approval, .multilateral, .depositOrganization)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def ratificationSigners : LegalModel (List (Procedure × Signer)) :=
  LegalModel.mk ratificationRules.reading
    ([(.ratification, .president)].filter fun (p, s) => decide (signature p s .established = .established))

@[legal_model] def ratificationSignersMapping : LegalModel.EnumerationMapping ratificationSigners where
  entries :=
    [("批准书由中华人民共和国主席签署",
        [(.ratification, .president)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def approvalSigners : LegalModel (List (Procedure × Signer)) :=
  LegalModel.mk approvalRules.reading
    ([(.approval, .premier),
       (.approval, .foreignMinister)].filter fun (p, s) => decide (signature p s .established = .established))

@[legal_model] def approvalSignersMapping : LegalModel.EnumerationMapping approvalSigners where
  entries :=
    [("核准书由国务院总理签署",
        [(.approval, .premier)]),
     ("也可以由外交部长签署",
        [(.approval, .foreignMinister)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 共享词汇只记录外交部办理手续中的行为成分。 -/
@[legal_model] def actionConcepts : LegalModel (Action → List Shared.ActionVocabulary.Action) :=
  LegalModel.mk
    { source := art7, methods := [.literal]
      supporting := [⟨art8, .relatedProvision, "核准书的互换、交存及双边核准的相互通知。"⟩]
      conclusion := "互换含交付和接收文书，交存含向指定对象提交文书，相互通知含传达和接收核准消息。"
      scopeNote := "仅提取两款明列方式的动作成分，受领对象和双多边限制由 listed 判断。"
      assumptions := ["成分排列不表示先后顺序，未列方式不作适配。"]
      externalFacts := ["外交部实际办理的方式、文书或通知内容及受领对象。"] }
    (fun
      | .exchange => [.submit, .receive]
      | .depositState | .depositOrganization => [.submit]
      | .mutualApprovalNotes => [.convey, .receive]
      | .unilateralNote | .other => [])

/-! ## 全称刻画及合成边界回归 -/

/-- 主席签署且外交部长副署，缺一不可。 -/
theorem ratification_signature_iff (s : Signer) (c : FactStatus) :
    signature .ratification s c = .established ↔ s = .president ∧ c = .established := by
  cases s <;> cases c <;> decide

/-- 主席签署时副署未核实仍待定，其他签署人不能由副署补正本项身份。 -/
theorem countersignature_boundary (s : Signer) :
    signature .ratification s .undetermined =
      if s = .president then .undetermined else .negated := by
  cases s <;> decide

/-- 核准书两类签署人均可，无须把第二人作为共同签署条件。 -/
theorem approval_signature_iff (s : Signer) (c : FactStatus) :
    signature .approval s c = .established ↔ s = .premier ∨ s = .foreignMinister := by
  cases s <;> cases c <;> decide

/-- 第七条第四款的双边互换和多边交存均以批准完成、外交部办理为条件。 -/
theorem ratification_handling_iff (b : Parties) (a : Action) (d m : FactStatus) :
    handling .ratification b a d m = .established ↔
      d = .established ∧ m = .established ∧
      ((b = .bilateral ∧ a = .exchange) ∨
       (b = .multilateral ∧ (a = .depositState ∨ a = .depositOrganization))) := by
  simp only [handling, FactStatus.all, FactStatus.and_eq_established_iff]
  cases b <;> cases a <;> simp [listed, FactStatus.ofBool]

/-- 第八条第二款中的照会只在双边分支与互换并列。 -/
theorem approval_handling_iff (b : Parties) (a : Action) (d m : FactStatus) :
    handling .approval b a d m = .established ↔
      d = .established ∧ m = .established ∧
      ((b = .bilateral ∧ (a = .exchange ∨ a = .mutualApprovalNotes)) ∨
       (b = .multilateral ∧ (a = .depositState ∨ a = .depositOrganization))) := by
  simp only [handling, FactStatus.all, FactStatus.and_eq_established_iff]
  cases b <;> cases a <;> simp [listed, FactStatus.ofBool]

/-- 事实不足保留待定，但有一项明确不符即可排除。 -/
theorem pending_iff (p : Procedure) (b : Parties) (a : Action) (d m : FactStatus) :
    handling p b a d m = .undetermined ↔
      listed p b a = true ∧ d ≠ .negated ∧ m ≠ .negated ∧
      (d = .undetermined ∨ m = .undetermined) := by
  unfold handling
  cases listed p b a <;> cases d <;> cases m <;> decide

-- 同一双边核准场景中，单方发出与相互通知的核对结果不同。
example :
    handling .approval .bilateral .mutualApprovalNotes .established .established = .established ∧
    handling .approval .bilateral .unilateralNote .established .established = .negated ∧
    handling .approval .multilateral .mutualApprovalNotes .established .established = .negated ∧
    handling .ratification .bilateral .mutualApprovalNotes .established .established = .negated := by
  decide

-- 外交部长签署核准书与副署批准书的身份不能对调。
example :
    signature .approval .foreignMinister .negated = .established ∧
    signature .ratification .foreignMinister .established = .negated ∧
    signature .ratification .president .negated = .negated ∧
    signature .ratification .president .established = .established := by
  decide

/-! ## 逐条机器核验投影（第7条第4款、第8条第2款） -/

/-- 第7条第4款与第8条第2款规范条款项标记。 -/
@[legal_model, legal_non_action] inductive InstrumentsNormClause where
  | art7p4RatificationExchangeDepositAndSignature
  | art8p2ApprovalExchangeNotesDepositAndSignature
  deriving DecidableEq, Repr

@[legal_model] def art7p4ClauseModel : LegalModel (List InstrumentsNormClause) :=
  art7.literalModel
    "双边条约和重要协定经批准后由外交部办理互换批准书，多边向保存国或国际组织交存批准书；批准书由主席签署、外交部长副署。"
    "仅核对第7条第4款原文与结构化规范记录，具体手续与签署判定见 ratificationRules。"
    [.art7p4RatificationExchangeDepositAndSignature]

@[legal_model] def art7p4ClauseMapping : LegalModel.EnumerationMapping art7p4ClauseModel :=
  art7p4ClauseModel.mapSingleExplicit
    "双边条约和重要协定经批准后，由外交部办理与缔约另一方互换批准书的手续；多边条约和重要协定经批准后，由外交部办理向条约、协定的保存国或者国际组织交存批准书的手续。批准书由中华人民共和国主席签署，外交部长副署"
    [.art7p4RatificationExchangeDepositAndSignature]

@[norm_projection] def art7p4ClauseProjection :
    LegalModel.EnumerationProjection art7p4ClauseModel :=
  art7p4ClauseMapping.statement .procedure "外交部、中华人民共和国主席、外交部长"
    (decode := art7p4ClauseMapping.decodeExact
      "双边条约和重要协定经批准后互换批准书；多边条约和重要协定经批准后交存批准书；批准书由主席签署，外交部长副署"
      "双边条约和重要协定经批准后，由外交部办理与缔约另一方互换批准书的手续；多边条约和重要协定经批准后，由外交部办理向条约、协定的保存国或者国际组织交存批准书的手续。批准书由中华人民共和国主席签署，外交部长副署")
    (prerequisites := ["双边条约和重要协定经批准后", "多边条约和重要协定经批准后"])
    (wrongActors := ["国务院"])

@[legal_model] def art8p2ClauseModel : LegalModel (List InstrumentsNormClause) :=
  art8.literalModel
    "协定和其他具有条约性质的文件经核准后，双边由外交部互换核准书或以外交照会相互通知，多边向保存国或国际组织交存核准书；核准书由国务院总理或外交部长签署。"
    "仅核对第8条第2款原文与结构化规范记录，具体手续与签署判定见 approvalRules。"
    [.art8p2ApprovalExchangeNotesDepositAndSignature]

@[legal_model] def art8p2ClauseMapping : LegalModel.EnumerationMapping art8p2ClauseModel :=
  art8p2ClauseModel.mapSingleExplicit
    "协定和其他具有条约性质的文件经核准后，属于双边的，由外交部办理与缔约另一方互换核准书或者以外交照会方式相互通知业已核准的手续；属于多边的，由外交部办理向有关保存国或者国际组织交存核准书的手续。核准书由国务院总理签署，也可以由外交部长签署"
    [.art8p2ApprovalExchangeNotesDepositAndSignature]

@[norm_projection] def art8p2ClauseProjection :
    LegalModel.EnumerationProjection art8p2ClauseModel :=
  art8p2ClauseMapping.statement .procedure "外交部、国务院总理、外交部长"
    (decode := art8p2ClauseMapping.decodeExact
      "协定和其他具有条约性质的文件经核准后，双边互换核准书或以外交照会相互通知；多边交存核准书；核准书由国务院总理签署，也可以由外交部长签署"
      "协定和其他具有条约性质的文件经核准后，属于双边的，由外交部办理与缔约另一方互换核准书或者以外交照会方式相互通知业已核准的手续；属于多边的，由外交部办理向有关保存国或者国际组织交存核准书的手续。核准书由国务院总理签署，也可以由外交部长签署")
    (prerequisites := ["协定和其他具有条约性质的文件经核准后"])
    (wrongActors := ["中华人民共和国主席"])

end CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments
