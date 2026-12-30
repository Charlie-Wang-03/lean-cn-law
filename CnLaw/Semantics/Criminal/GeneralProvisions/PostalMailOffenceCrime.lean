import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十三条：私自开拆、隐匿、毁弃邮件、电报罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
邮政工作人员私自开拆或者隐匿、毁弃邮件、电报的，处二年以下有期徒刑或者拘役。
犯前款罪而窃取财物的，依照本法第二百六十四条的规定定罪从重处罚。

本模块按「构成要件 → 有期徒刑幅度」核验第253条：
构成要件为“邮政工作人员 ∧ 私自开拆或者隐匿、毁弃邮件、电报”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月，第45条六个月下限、第99条“以下”包括本数）；
第二款“犯前款罪而窃取财物的，依照第264条的规定定罪从重处罚”的转化条款不在本模型。

本模块不认定立法缺陷。“邮政工作人员”“私自开拆”“隐匿、毁弃”“邮件、电报”的认定、
转化条款的适用、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPostalMailOffence

open CnLaw CnLaw.Organization

/-! ## 一、第253条第1款：私自开拆、隐匿、毁弃邮件、电报罪的构成要件 -/

@[legal_model] structure PostalMailOffenceFacts where
  /-- 邮政工作人员。 -/
  isPostalWorker : FactStatus
  /-- 私自开拆或者隐匿、毁弃邮件、电报。 -/
  opensConcealsOrDestroysMail : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art253PostalMailOffenceElements :
    LegalModel (PostalMailOffenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 253 "1"
       "邮政工作人员私自开拆或者隐匿、毁弃邮件、电报的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "邮政工作人员私自开拆或者隐匿、毁弃邮件、电报的，第253条私自开拆、隐匿、毁弃邮件、电报罪的构成要件成立；主体或行为之一不成立的不成立。"
     scopeNote := "只核第253条第1款的构成要件：邮政工作人员 ∧ 私自开拆或者隐匿、毁弃邮件、电报；“邮政工作人员”的范围、“私自开拆”“隐匿、毁弃”“邮件、电报”的认定由外部事实或有权解释核定；第二款转化条款（窃取财物依第264条定罪从重）不在本模型。"
     externalFacts := ["是否为邮政工作人员，是否私自开拆或者隐匿、毁弃邮件、电报。"] },
   fun f => f.isPostalWorker.and f.opensConcealsOrDestroysMail⟩

theorem art253_postal_mail_offence_elements_iff (f : PostalMailOffenceFacts) :
    art253PostalMailOffenceElements.expected f = .established ↔
      f.isPostalWorker = .established ∧ f.opensConcealsOrDestroysMail = .established := by
  unfold art253PostalMailOffenceElements
  simp only [FactStatus.and_eq_established_iff]

theorem art253_postal_mail_offence_elements_negated_iff (f : PostalMailOffenceFacts) :
    art253PostalMailOffenceElements.expected f = .negated ↔
      f.isPostalWorker = .negated ∨ f.opensConcealsOrDestroysMail = .negated := by
  unfold art253PostalMailOffenceElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art253_postal_mail_offence_elements_edges :
    art253PostalMailOffenceElements.expected ⟨.established, .established⟩ = .established ∧
    art253PostalMailOffenceElements.expected ⟨.established, .negated⟩ = .negated ∧
    art253PostalMailOffenceElements.expected ⟨.negated, .established⟩ = .negated ∧
    art253PostalMailOffenceElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第253条第1款有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure PostalMailOffenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art253FixedTermBounds :
    LegalModel (PostalMailOffenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 253 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第253条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第253条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art253_fixed_term_bounds_iff (f : PostalMailOffenceFixedTermFacts) :
    art253FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art253FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art253_fixed_term_bounds_negated_iff (f : PostalMailOffenceFixedTermFacts) :
    art253FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art253FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art253_fixed_term_bounds_edges :
    art253FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art253FixedTermBounds.expected ⟨6⟩ = .established ∧
    art253FixedTermBounds.expected ⟨24⟩ = .established ∧
    art253FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art253PostalMailOffenceElements.reading.source.provision.article.base,
        art253PostalMailOffenceElements.reading.source.provision.paragraph),
      (art253FixedTermBounds.reading.source.provision.article.base,
        art253FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(253, "1"), (253, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art253FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPostalMailOffence
