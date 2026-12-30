import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零九条：扰乱法庭秩序罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：
（一）聚众哄闹、冲击法庭的；
（二）殴打司法工作人员或者诉讼参与人的；
（三）侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序的；
（四）有毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重的。

本模块按「第（一）项 → 第（二）项 → 第（三）项 → 第（四）项 → 第309条整体构成要件 →
第309条有期徒刑幅度」核验第309条：
第（一）项为“聚众哄闹法庭 ∨ 冲击法庭”；
第（二）项为“殴打司法工作人员 ∨ 殴打诉讼参与人”；
第（三）项为“（侮辱 ∨ 诽谤 ∨ 威胁）∧ 不听法庭制止 ∧ 严重扰乱法庭秩序”；
第（四）项为“（毁坏法庭设施 ∨ 抢夺诉讼文书、证据 ∨ 损毁诉讼文书、证据 ∨ 其他扰乱法庭秩序行为）
∧ 情节严重”，其中“等扰乱法庭秩序行为”保留为兜底；
第309条整体为四项情形之选择关系；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）。

本模块不认定立法缺陷。“聚众哄闹”“冲击法庭”“殴打”“司法工作人员”“诉讼参与人”“侮辱”“诽谤”
“威胁”“不听法庭制止”“严重扰乱法庭秩序”“毁坏法庭设施”“抢夺、损毁诉讼文书、证据”
“其他扰乱法庭秩序行为”“情节严重”的认定，拘役、管制与罚金，自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCourtOrderDisruption

open CnLaw CnLaw.Organization

/-! ## 共用事实结构：第309条四项情形的事实输入 -/

@[legal_model] structure CourtOrderDisruptionFacts where
  /-- 第（一）项：聚众哄闹法庭。 -/
  gathersCrowdToMakeNoiseAtCourt : FactStatus
  /-- 第（一）项：冲击法庭。 -/
  stormsCourtroom : FactStatus
  /-- 第（二）项：殴打司法工作人员。 -/
  beatsJudicialStaff : FactStatus
  /-- 第（二）项：殴打诉讼参与人。 -/
  beatsLitigationParticipant : FactStatus
  /-- 第（三）项：侮辱司法工作人员或者诉讼参与人。 -/
  insultsJudicialStaffOrParticipant : FactStatus
  /-- 第（三）项：诽谤司法工作人员或者诉讼参与人。 -/
  defamesJudicialStaffOrParticipant : FactStatus
  /-- 第（三）项：威胁司法工作人员或者诉讼参与人。 -/
  threatensJudicialStaffOrParticipant : FactStatus
  /-- 第（三）项：不听法庭制止。 -/
  ignoresCourtIntervention : FactStatus
  /-- 第（三）项：严重扰乱法庭秩序。 -/
  seriouslyDisruptsCourtOrder : FactStatus
  /-- 第（四）项：毁坏法庭设施。 -/
  damagesCourtFacilities : FactStatus
  /-- 第（四）项：抢夺诉讼文书、证据。 -/
  seizesLitigationDocumentsOrEvidence : FactStatus
  /-- 第（四）项：损毁诉讼文书、证据。 -/
  destroysLitigationDocumentsOrEvidence : FactStatus
  /-- 第（四）项：其他扰乱法庭秩序行为（“等”的兜底部分）。 -/
  otherCourtOrderDisruptiveActs : FactStatus
  /-- 第（四）项：情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-! ## 一、第309条第（一）项：聚众哄闹、冲击法庭 -/

@[legal_model] def art309Item1Elements :
    LegalModel (CourtOrderDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：（一）聚众哄闹、冲击法庭的；"
     methods := [.literal]
     conclusion := "具有第309条第（一）项“聚众哄闹、冲击法庭”情形之一的，该项扰乱法庭秩序情形成立；聚众哄闹与冲击法庭均不成立的不成立。"
     scopeNote := "只核第309条第（一）项所列情形：“聚众哄闹法庭 ∨ 冲击法庭”；“聚众哄闹”“冲击法庭”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否聚众哄闹法庭，是否冲击法庭。"] },
   fun f => f.gathersCrowdToMakeNoiseAtCourt.or f.stormsCourtroom⟩

theorem art309_item1_elements_iff (f : CourtOrderDisruptionFacts) :
    art309Item1Elements.expected f = .established ↔
      f.gathersCrowdToMakeNoiseAtCourt = .established ∨
        f.stormsCourtroom = .established := by
  unfold art309Item1Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art309_item1_elements_negated_iff (f : CourtOrderDisruptionFacts) :
    art309Item1Elements.expected f = .negated ↔
      f.gathersCrowdToMakeNoiseAtCourt = .negated ∧
        f.stormsCourtroom = .negated := by
  unfold art309Item1Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art309_item1_elements_edges :
    art309Item1Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item1Elements.expected ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item1Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item1Elements.expected ⟨.undetermined, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art309Item1Elements.expected ⟨.undetermined, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established := by
  decide

/-! ## 二、第309条第（二）项：殴打司法工作人员或者诉讼参与人 -/

@[legal_model] def art309Item2Elements :
    LegalModel (CourtOrderDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：…（二）殴打司法工作人员或者诉讼参与人的；"
     methods := [.literal]
     conclusion := "具有第309条第（二）项“殴打司法工作人员或者诉讼参与人”情形之一的，该项扰乱法庭秩序情形成立；殴打司法工作人员与殴打诉讼参与人均不成立的不成立。"
     scopeNote := "只核第309条第（二）项所列情形：“殴打司法工作人员 ∨ 殴打诉讼参与人”；“司法工作人员”“诉讼参与人”“殴打”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否殴打司法工作人员，是否殴打诉讼参与人。"] },
   fun f => f.beatsJudicialStaff.or f.beatsLitigationParticipant⟩

theorem art309_item2_elements_iff (f : CourtOrderDisruptionFacts) :
    art309Item2Elements.expected f = .established ↔
      f.beatsJudicialStaff = .established ∨
        f.beatsLitigationParticipant = .established := by
  unfold art309Item2Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art309_item2_elements_negated_iff (f : CourtOrderDisruptionFacts) :
    art309Item2Elements.expected f = .negated ↔
      f.beatsJudicialStaff = .negated ∧
        f.beatsLitigationParticipant = .negated := by
  unfold art309Item2Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art309_item2_elements_edges :
    art309Item2Elements.expected ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item2Elements.expected ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item2Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item2Elements.expected ⟨.negated, .negated, .undetermined, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art309Item2Elements.expected ⟨.negated, .negated, .undetermined, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established := by
  decide

/-! ## 三、第309条第（三）项：侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序 -/

@[legal_model] def art309Item3Elements :
    LegalModel (CourtOrderDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：…（三）侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序的；"
     methods := [.literal]
     conclusion := "实施第309条第（三）项所列“侮辱、诽谤、威胁司法工作人员或者诉讼参与人”行为之一，且不听法庭制止、严重扰乱法庭秩序的，该项扰乱法庭秩序情形成立；任一要件不成立的不成立。"
     scopeNote := "只核第309条第（三）项所列情形：“（侮辱 ∨ 诽谤 ∨ 威胁司法工作人员或者诉讼参与人）∧ 不听法庭制止 ∧ 严重扰乱法庭秩序”；三项具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否侮辱司法工作人员或者诉讼参与人，是否诽谤司法工作人员或者诉讼参与人，是否威胁司法工作人员或者诉讼参与人，是否不听法庭制止，是否严重扰乱法庭秩序。"] },
   fun f =>
     ((f.insultsJudicialStaffOrParticipant.or
        (f.defamesJudicialStaffOrParticipant.or
          f.threatensJudicialStaffOrParticipant)).and
       f.ignoresCourtIntervention).and
       f.seriouslyDisruptsCourtOrder⟩

theorem art309_item3_elements_iff (f : CourtOrderDisruptionFacts) :
    art309Item3Elements.expected f = .established ↔
      (f.insultsJudicialStaffOrParticipant = .established ∨
        f.defamesJudicialStaffOrParticipant = .established ∨
        f.threatensJudicialStaffOrParticipant = .established) ∧
        f.ignoresCourtIntervention = .established ∧
        f.seriouslyDisruptsCourtOrder = .established := by
  unfold art309Item3Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art309_item3_elements_negated_iff (f : CourtOrderDisruptionFacts) :
    art309Item3Elements.expected f = .negated ↔
      (f.insultsJudicialStaffOrParticipant = .negated ∧
        f.defamesJudicialStaffOrParticipant = .negated ∧
        f.threatensJudicialStaffOrParticipant = .negated) ∨
        f.ignoresCourtIntervention = .negated ∨
        f.seriouslyDisruptsCourtOrder = .negated := by
  unfold art309Item3Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art309_item3_elements_edges :
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .negated, .negated, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art309Item3Elements.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated := by
  decide

/-! ## 四、第309条第（四）项：毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重 -/

@[legal_model] def art309Item4Elements :
    LegalModel (CourtOrderDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：…（四）有毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重的。"
     methods := [.literal]
     conclusion := "具有第309条第（四）项所列“毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为”之一且情节严重的，该项扰乱法庭秩序情形成立；行为或情节要件不成立的不成立。"
     scopeNote := "只核第309条第（四）项所列情形：“（毁坏法庭设施 ∨ 抢夺诉讼文书、证据 ∨ 损毁诉讼文书、证据 ∨ 其他扰乱法庭秩序行为）∧ 情节严重”；“等扰乱法庭秩序行为”保留为兜底，“情节严重”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否毁坏法庭设施，是否抢夺诉讼文书、证据，是否损毁诉讼文书、证据，是否实施其他扰乱法庭秩序行为，是否情节严重。"] },
   fun f =>
     (((f.damagesCourtFacilities.or
         (f.seizesLitigationDocumentsOrEvidence.or
           f.destroysLitigationDocumentsOrEvidence)).or
        f.otherCourtOrderDisruptiveActs).and
       f.seriousCircumstances)⟩

theorem art309_item4_elements_iff (f : CourtOrderDisruptionFacts) :
    art309Item4Elements.expected f = .established ↔
      (f.damagesCourtFacilities = .established ∨
        f.seizesLitigationDocumentsOrEvidence = .established ∨
        f.destroysLitigationDocumentsOrEvidence = .established ∨
        f.otherCourtOrderDisruptiveActs = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art309Item4Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art309_item4_elements_negated_iff (f : CourtOrderDisruptionFacts) :
    art309Item4Elements.expected f = .negated ↔
      (f.damagesCourtFacilities = .negated ∧
        f.seizesLitigationDocumentsOrEvidence = .negated ∧
        f.destroysLitigationDocumentsOrEvidence = .negated ∧
        f.otherCourtOrderDisruptiveActs = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art309Item4Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art309_item4_elements_edges :
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .negated, .negated, .negated, .established⟩ = .established ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .negated, .negated, .established⟩ = .established ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .negated, .established⟩ = .established ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art309Item4Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined, .negated, .negated, .negated, .negated⟩ = .negated := by
  decide

/-! ## 五、第309条整体：四项扰乱法庭秩序情形之一 -/

@[legal_model] def art309Elements :
    LegalModel (CourtOrderDisruptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：（一）聚众哄闹、冲击法庭的；（二）殴打司法工作人员或者诉讼参与人的；（三）侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序的；（四）有毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重的。"
     methods := [.literal]
     conclusion := "具有第309条所列四项扰乱法庭秩序情形之一的，扰乱法庭秩序罪的构成要件成立；四项情形均不成立的不成立。"
     scopeNote := "只核第309条的构成要件：第（一）项 ∨ 第（二）项 ∨ 第（三）项 ∨ 第（四）项；各项内部条件分别见本模块第（一）至（四）项模型；具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有第309条所列第（一）项至第（四）项扰乱法庭秩序情形之一。"] },
   fun f =>
     (((f.gathersCrowdToMakeNoiseAtCourt.or f.stormsCourtroom).or
        (f.beatsJudicialStaff.or f.beatsLitigationParticipant)).or
       (((f.insultsJudicialStaffOrParticipant.or
            (f.defamesJudicialStaffOrParticipant.or
              f.threatensJudicialStaffOrParticipant)).and
           f.ignoresCourtIntervention).and
          f.seriouslyDisruptsCourtOrder)).or
      (((f.damagesCourtFacilities.or
            (f.seizesLitigationDocumentsOrEvidence.or
              f.destroysLitigationDocumentsOrEvidence)).or
           f.otherCourtOrderDisruptiveActs).and
         f.seriousCircumstances)⟩

theorem art309_elements_iff (f : CourtOrderDisruptionFacts) :
    art309Elements.expected f = .established ↔
      (f.gathersCrowdToMakeNoiseAtCourt = .established ∨
        f.stormsCourtroom = .established) ∨
        (f.beatsJudicialStaff = .established ∨
          f.beatsLitigationParticipant = .established) ∨
        ((f.insultsJudicialStaffOrParticipant = .established ∨
            f.defamesJudicialStaffOrParticipant = .established ∨
            f.threatensJudicialStaffOrParticipant = .established) ∧
          f.ignoresCourtIntervention = .established ∧
          f.seriouslyDisruptsCourtOrder = .established) ∨
        ((f.damagesCourtFacilities = .established ∨
            f.seizesLitigationDocumentsOrEvidence = .established ∨
            f.destroysLitigationDocumentsOrEvidence = .established ∨
            f.otherCourtOrderDisruptiveActs = .established) ∧
          f.seriousCircumstances = .established) := by
  unfold art309Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art309_elements_negated_iff (f : CourtOrderDisruptionFacts) :
    art309Elements.expected f = .negated ↔
      (f.gathersCrowdToMakeNoiseAtCourt = .negated ∧
        f.stormsCourtroom = .negated) ∧
        (f.beatsJudicialStaff = .negated ∧
          f.beatsLitigationParticipant = .negated) ∧
        ((f.insultsJudicialStaffOrParticipant = .negated ∧
            f.defamesJudicialStaffOrParticipant = .negated ∧
            f.threatensJudicialStaffOrParticipant = .negated) ∨
          f.ignoresCourtIntervention = .negated ∨
          f.seriouslyDisruptsCourtOrder = .negated) ∧
        ((f.damagesCourtFacilities = .negated ∧
            f.seizesLitigationDocumentsOrEvidence = .negated ∧
            f.destroysLitigationDocumentsOrEvidence = .negated ∧
            f.otherCourtOrderDisruptiveActs = .negated) ∨
          f.seriousCircumstances = .negated) := by
  unfold art309Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art309_elements_edges :
    art309Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Elements.expected ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .established, .established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .undetermined⟩ = .negated ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .established, .established, .negated, .negated, .negated, .negated, .undetermined⟩ = .established ∧
    art309Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .undetermined, .established, .negated, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 六、第309条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure CourtOrderDisruptionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art309FixedTermBounds :
    LegalModel (CourtOrderDisruptionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 309 "1"
       "处三年以下有期徒刑、拘役、管制或者罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第309条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第309条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第309条有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art309_fixed_term_bounds_iff (f : CourtOrderDisruptionFixedTermFacts) :
    art309FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art309FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art309_fixed_term_bounds_negated_iff (f : CourtOrderDisruptionFixedTermFacts) :
    art309FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art309FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art309_fixed_term_bounds_edges :
    art309FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art309FixedTermBounds.expected ⟨6⟩ = .established ∧
    art309FixedTermBounds.expected ⟨36⟩ = .established ∧
    art309FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art309Item1Elements.reading.source.provision.article.base,
        art309Item1Elements.reading.source.provision.paragraph),
      (art309Item2Elements.reading.source.provision.article.base,
        art309Item2Elements.reading.source.provision.paragraph),
      (art309Item3Elements.reading.source.provision.article.base,
        art309Item3Elements.reading.source.provision.paragraph),
      (art309Item4Elements.reading.source.provision.article.base,
        art309Item4Elements.reading.source.provision.paragraph),
      (art309Elements.reading.source.provision.article.base,
        art309Elements.reading.source.provision.paragraph),
      (art309FixedTermBounds.reading.source.provision.article.base,
        art309FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(309, "1"), (309, "1"), (309, "1"), (309, "1"), (309, "1"), (309, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art309FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalCourtOrderDisruption
