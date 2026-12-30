import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 刑法第333条第2款 × 第234条：强迫卖血致轻伤字面法定刑倒挂

法源（《中华人民共和国刑法》2023 修正，`cn_08_001`）：
第333条第一款全款用于核对两项罚则。刑期比较只取后段强迫卖血的有期徒刑下限。
-/

namespace CnLaw.Semantics.Criminal.ForcedBloodInjury
open CnLaw CnLaw.Organization

@[legal_source] def art333p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", ArticleId.ordinary 333, "1"⟩
  quotation := "非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。"

@[legal_source] def art333p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", ArticleId.ordinary 333, "2"⟩
  quotation := "有前款行为，对他人造成伤害的，依照本法第二百三十四条的规定定罪处罚。"

@[legal_source] def art234p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_08_001", "2023-12-29", ArticleId.ordinary 234, "1"⟩
  quotation := "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。"

/-- 未致伤时只取强迫卖血的有期徒刑下限。第一款前段非法组织卖血另有规定。 -/
@[legal_model] def forcedSaleFloorMonths : LegalModel Nat :=
  ⟨{ source := art333p1Source
     methods := [.literal]
     conclusion := "以暴力、威胁方法强迫卖血的基本刑为五年以上十年以下有期徒刑，并处罚金。"
     scopeNote := "仅取后段有期徒刑下限，按年折月，不计罚金。"
     externalFacts := ["符合强迫卖血构成要件，未造成伤害。"] },
   5 * 12⟩

/-- 假设致轻伤按第二款转致第234条第一款，只取有期徒刑上限。 -/
@[legal_model] def minorInjuryCeilingMonths : LegalModel Nat :=
  ⟨{ source := art234p1Source
     methods := [.literal, .systematic]
     supporting :=
       [⟨art333p2Source, .relatedProvision, "第333条第二款将前款行为造成伤害的情形转致第234条。"⟩,
        ⟨art333p1Source, .relatedProvision, "取第一款后段以暴力、威胁方法强迫卖血的行为。"⟩]
     conclusion := "按此转致假设，故意伤害基本档的有期徒刑上限为三年，另有拘役或者管制可选。"
     scopeNote := "只比较有期徒刑。不折算其他刑种，不处理重伤、死亡或限制转致等解释。"
     externalFacts := ["强迫卖血造成轻伤，假设适用第234条第一款。"] },
   3 * 12⟩

theorem art333_exact :
    forcedSaleFloorMonths.expected = 60 ∧ minorInjuryCeilingMonths.expected = 36 := by
  decide

theorem art333_minor_injury_ceiling_below_no_injury_floor :
    minorInjuryCeilingMonths.expected < forcedSaleFloorMonths.expected ∧
    forcedSaleFloorMonths.expected - minorInjuryCeilingMonths.expected = 24 := by
  decide

@[legal_model, legal_non_action] inductive ForcedBloodNormClause where
  | illegalOrganization
  | forcedSale
  | basicInjuryPenalty
  deriving DecidableEq, Repr

@[legal_model] def art333p1Clause : LegalModel (List ForcedBloodNormClause) :=
  forcedSaleFloorMonths.withExpected [.illegalOrganization, .forcedSale]
    "非法组织卖血与强迫卖血分别适用第一款前段、后段，均并处罚金。"
    "完整核对第一款两项罚则。刑期下限比较只取后段。"

@[legal_model] def art333p1ClauseMapping : LegalModel.EnumerationMapping art333p1Clause :=
  art333p1Clause.mapAtoms
    [("非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；", .illegalOrganization),
     ("以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。", .forcedSale)]

@[norm_projection] def art333p1Projection : LegalModel.EnumerationProjection art333p1Clause :=
  { relation := .penalty
    actor := "非法组织他人出卖血液或以暴力、威胁方法强迫他人出卖血液的行为人"
    prerequisites := ["非法组织他人出卖血液", "或者以暴力、威胁方法强迫他人出卖血液"]
    quantityConstraint := some "五年以下有期徒刑，并处罚金；强迫的，五年以上十年以下有期徒刑，并处罚金"
    decode := fun text =>
      let first := "非法组织他人出卖血液，处有期徒刑并处罚金"
      let second := "以暴力、威胁方法强迫他人出卖血液，处有期徒刑并处罚金"
      if text == "非法组织他人出卖血液，处有期徒刑并处罚金；以暴力、威胁方法强迫他人出卖血液，处有期徒刑并处罚金" then
        some [.illegalOrganization, .forcedSale]
      else if text == first then some [.illegalOrganization]
      else if text == second then some [.forcedSale]
      else none
    auditModelOmissions := true }

@[legal_model] def art234p1Clause : LegalModel (List ForcedBloodNormClause) :=
  minorInjuryCeilingMonths.withExpected [.basicInjuryPenalty]
    "故意伤害基本档列明三年以下有期徒刑、拘役或者管制。"
    "核对第234条第一款完整刑罚选项，仅从中取有期徒刑上限。"

@[legal_model] def art234p1ClauseMapping : LegalModel.EnumerationMapping art234p1Clause :=
  art234p1Clause.mapSingleExplicit "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。"
    [.basicInjuryPenalty]

@[norm_projection] def art234p1Projection : LegalModel.EnumerationProjection art234p1Clause :=
  { relation := .penalty
    actor := "故意伤害他人身体的行为人"
    prerequisites := ["故意伤害他人身体"]
    quantityConstraint := some "三年以下有期徒刑、拘役或者管制"
    decode := fun text =>
      if text == "处三年以下有期徒刑、拘役或者管制" then some [.basicInjuryPenalty] else none
    auditModelOmissions := true }

/-- 两端点的主法源与中间转致款逐一定位。 -/
theorem forcedSale_referral_positions :
    forcedSaleFloorMonths.provision = ⟨.registered "cn_08_001", "2023-12-29", 333, "1"⟩ ∧
    art333p2Source.provision = ⟨.registered "cn_08_001", "2023-12-29", 333, "2"⟩ ∧
    minorInjuryCeilingMonths.provision = ⟨.registered "cn_08_001", "2023-12-29", 234, "1"⟩ := by
  decide

/-- 分开核对两项罚则的解码，防止整款集合相同时把两种行为对调。 -/
theorem forcedSale_decoding :
    art333p1Projection.decode "非法组织他人出卖血液，处有期徒刑并处罚金；以暴力、威胁方法强迫他人出卖血液，处有期徒刑并处罚金" =
      some [.illegalOrganization, .forcedSale] ∧
    art333p1Projection.decode "非法组织他人出卖血液，处有期徒刑并处罚金" =
      some [.illegalOrganization] ∧
    art333p1Projection.decode "以暴力、威胁方法强迫他人出卖血液，处有期徒刑并处罚金" =
      some [.forcedSale] ∧
    art234p1Projection.decode "处三年以下有期徒刑、拘役或者管制" =
      some [.basicInjuryPenalty] ∧
    art234p1Projection.decode "处三年以下有期徒刑" = none := by
  decide +kernel

end CnLaw.Semantics.Criminal.ForcedBloodInjury
