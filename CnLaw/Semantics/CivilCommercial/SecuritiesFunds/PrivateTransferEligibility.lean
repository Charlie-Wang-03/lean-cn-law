import CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising
import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.ContractChangeAndPrivateFunds

/-!
# 非公开募集基金的份额转让

《中华人民共和国证券投资基金法》（2015 年 4 月 24 日修正）第 87 条第 1 款、
第 91 条、第 92 条第 2 款。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

第 92 条第 2 款转引第 87、91 条。复用《私募投资基金监督管理条例》
（2023 年 7 月 3 日公布，2023 年 9 月 1 日施行）第 18 条第 1 款首句的对象和人数检查。
https://www.ncsti.gov.cn/zcfg/flfg/202307/t20230710_127413.html

只核验适用基金法二百人上限的非公开募集基金。受让资格、转让后的累计人数和
第 91 条所列事实由外部核定。资格认定适用第 87 条第 2 款等规定，模型不代为认定。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesFunds.PrivateTransferEligibility

open CnLaw CnLaw.Organization
open CnLaw.Semantics.CivilCommercial.PrivateFunds.Fundraising
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.ContractChangeAndPrivateFunds

/-- 适用基金法第 87 条第 1 款的非公开募集基金。合格投资者累计人数由外部核定，
仅在已排除不合格者参与时要求它与全部累计人数相同。 -/
theorem statutory_cap_applied (o : Offering) (qualified : Nat)
    (count : o.nonQualified = .negated → o.investors = qualified) :
    art18Binding.expected.2 statutoryCapBinding.expected o = .established ↔
      o.nonQualified = .negated ∧ qualified ≤ 200 := by
  change art18Compliant statutoryCapBinding.expected o = .established ↔ _
  rw [art18_iff, show statutoryCapBinding.expected = 200 from rfl]
  apply and_congr_right
  intro h
  rw [count h]

/-- 将对象、人数和第 91 条的核查结果交给既有第 92 条模型。
覆盖原输入中的两项转让判断。合同及转让是否发生仍取原输入。 -/
@[legal_model] def transferReview :
    LegalModel (Offering → Art91Facts → Art92Facts → Art92Outcome) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 92) "2"
       "基金份额持有人转让基金份额的，应当符合本法第八十七条、第九十一条的规定。"
     methods := [.literal, .systematic]
     supporting := [⟨statutoryCapBinding.reading.source, .relatedProvision, "募集对象与法定累计人数上限。"⟩,
       ⟨art91PrivateOfferingRestrictions.reading.source, .relatedProvision, "核对第 91 条所列禁止情形。"⟩,
       ⟨art92PrivateContractAndTransfer.reading.source, .relatedProvision, "另行保留合同条款判断。"⟩,
       ⟨art18Binding.reading.source, .relatedProvision, "复用受让资格与人数的合并检查。"⟩]
     conclusion := "实际转让基金份额时，须同时满足第 87 条和第 91 条的要求。"
     assumptions := ["适用基金法二百人上限，按转让后的同一范围累计。两组输入涉及同一事实时须一致。"]
     externalFacts := ["受让人资格、累计人数、第 91 条各项事实、是否发生转让及基金合同情况。"]
     scopeNote := "未转让时条件未触发。转让一项仅核对两条转引条件，不涵盖条例第 20 条全部禁止行为。" },
   fun o p f => art92PrivateContractAndTransfer.expected
     { f with
       transferCompliesWithArt87 := art18Binding.expected.2 statutoryCapBinding.expected o
       transferCompliesWithArt91 := (art91PrivateOfferingRestrictions.expected p).not }⟩

/-- 合同判断只取决于合同本身的四组事实，与转让条件的核验结果无关。 -/
theorem contract_result (o : Offering) (p : Art91Facts) (f : Art92Facts) :
    (transferReview.expected o p f).contractCompliant =
      FactStatus.all [f.contractSigned, f.hasRightsModeAndCapitalTerms,
        f.hasInvestmentIncomeFeesAndInfoTerms, f.hasTransferTerminationLiquidationAndOther] := by
  rfl

private theorem actual_transfer (o : Offering) (p : Art91Facts) (f : Art92Facts)
    (occurs : f.unitTransferOccurs = .established) :
    (transferReview.expected o p f).transferCompliant =
      (art18Binding.expected.2 statutoryCapBinding.expected o).and
        (art91PrivateOfferingRestrictions.expected p).not := by
  change fsImplies f.unitTransferOccurs _ = _
  rw [occurs]
  have h (s : FactStatus) : fsImplies .established s = s := by cases s <;> rfl
  exact h _

/-- 实际转让时，受让人均合格、合格投资者累计未超限，并且第 91 条的
各项禁止情形都已排除，才可肯定转让条件。 -/
theorem transfer_established_iff (o : Offering) (p : Art91Facts) (f : Art92Facts)
    (occurs : f.unitTransferOccurs = .established) (qualified : Nat)
    (count : o.nonQualified = .negated → o.investors = qualified) :
    (transferReview.expected o p f).transferCompliant = .established ↔
      o.nonQualified = .negated ∧ qualified ≤ 200 ∧
      p.raisedFromNonQualifiedInvestor = .negated ∧
      p.promotedViaPublicMediaToUnspecified = .negated ∧
      p.promotedViaLecturesOrSeminarsToUnspecified = .negated := by
  rw [actual_transfer o p f occurs, FactStatus.and_eq_established_iff,
    statutory_cap_applied o qualified count, FactStatus.not_eq_established_iff,
    (art91_private_restrictions_iff p).2, and_assoc]

/-- 实际转让时，累计人数超限、存在不合格者参与或查实第 91 条任一项
禁止行为，均可否定合并条件。这里不单独推断有多少人合格。 -/
theorem transfer_negated_iff (o : Offering) (p : Art91Facts) (f : Art92Facts)
    (occurs : f.unitTransferOccurs = .established) :
    (transferReview.expected o p f).transferCompliant = .negated ↔
      o.nonQualified = .established ∨ 200 < o.investors ∨
      p.raisedFromNonQualifiedInvestor = .established ∨
      p.promotedViaPublicMediaToUnspecified = .established ∨
      p.promotedViaLecturesOrSeminarsToUnspecified = .established := by
  have h : art18Binding.expected.2 statutoryCapBinding.expected o = .negated ↔
      o.nonQualified = .established ∨ 200 < o.investors := by
    change art18Compliant 200 o = .negated ↔ _
    simp [art18Compliant, withinCap, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_negated_iff, FactStatus.ofBool_eq_negated_iff]
  rw [actual_transfer o p f occurs, FactStatus.and_eq_negated_iff, h,
    FactStatus.not_eq_negated_iff, (art91_private_restrictions_iff p).1, or_assoc]

/-- 全部输入下的转让判断。未发生转让时，条件式为真仅表示未触发本款。
是否转让尚待查明时，不能直接按已转让处理。 -/
theorem transfer_result (o : Offering) (p : Art91Facts) (f : Art92Facts) :
    (transferReview.expected o p f).transferCompliant =
      f.unitTransferOccurs.not.or
        (if o.investors ≤ 200 then
          (FactStatus.any [o.nonQualified, p.raisedFromNonQualifiedInvestor,
            p.promotedViaPublicMediaToUnspecified, p.promotedViaLecturesOrSeminarsToUnspecified]).not
         else .negated) := by
  let actual := { f with unitTransferOccurs := FactStatus.established }
  have h : (art18Binding.expected.2 statutoryCapBinding.expected o).and
      (art91PrivateOfferingRestrictions.expected p).not =
      if o.investors ≤ 200 then
        (FactStatus.any [o.nonQualified, p.raisedFromNonQualifiedInvestor,
          p.promotedViaPublicMediaToUnspecified, p.promotedViaLecturesOrSeminarsToUnspecified]).not
      else .negated := by
    rw [← actual_transfer o p actual rfl, FactStatus.eq_iff_established_and_negated,
      transfer_established_iff o p actual rfl o.investors (fun _ => rfl), transfer_negated_iff o p actual rfl]
    by_cases hn : o.investors ≤ 200
    · have he : ¬ 200 < o.investors := Nat.not_lt.mpr hn
      simp [hn, he, FactStatus.any, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
        FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]
    · simp [hn, Nat.lt_of_not_ge hn]
  rw [← h]
  rfl

/-- 实际转让且人数未超限时，若没有查实任何阻却条件，但至少一项仍待核，
转让条件也待核。 -/
theorem transfer_undetermined_iff (o : Offering) (p : Art91Facts) (f : Art92Facts)
    (occurs : f.unitTransferOccurs = .established) :
    let checks := [o.nonQualified, p.raisedFromNonQualifiedInvestor,
      p.promotedViaPublicMediaToUnspecified, p.promotedViaLecturesOrSeminarsToUnspecified]
    (transferReview.expected o p f).transferCompliant = .undetermined ↔
      o.investors ≤ 200 ∧ (∀ x ∈ checks, x ≠ .established) ∧
        ∃ x ∈ checks, x = .undetermined := by
  dsimp only
  have active (s : FactStatus) : FactStatus.established.not.or s = s := by cases s <;> rfl
  rw [transfer_result, occurs, active]
  by_cases hn : o.investors ≤ 200 <;>
    simp only [hn, ite_true, ite_false, FactStatus.not_eq_undetermined_iff,
      FactStatus.any_eq_undetermined_iff, true_and, false_and, reduceCtorEq]

-- 条例第 20 条还禁止承诺保本或最低收益。该项不能直接替代基金法第 91 条的事实。
-- 两项原有占位判断即使填为否，转让结果仍按本次核定的条件计算。
example :
    let o : Offering := ⟨200, .negated, .negated, .negated, .negated, .negated, .established⟩
    let p : Art91Facts := ⟨.negated, .negated, .negated⟩
    let f : Art92Facts := ⟨.undetermined, .established, .established, .established,
      .established, .negated, .negated⟩
    art20Binding.expected o = .established ∧
      (transferReview.expected o p f).transferCompliant = .established ∧
      (transferReview.expected o p f).contractCompliant = .undetermined := by decide

-- 合同条件已满足，仍不能补正向不特定对象公开推介的事实。
example :
    let o : Offering := ⟨200, .negated, .negated, .established, .negated, .negated, .negated⟩
    let p : Art91Facts := ⟨.negated, .established, .negated⟩
    let f : Art92Facts := ⟨.established, .established, .established, .established,
      .established, .established, .established⟩
    (transferReview.expected o p f).contractCompliant = .established ∧
      (transferReview.expected o p f).transferCompliant = .negated := by decide

example :
    art92PrivateContractAndTransfer.supporting = [transferReview.reading.source] ∧
    transferReview.provision = ⟨.registered "cn_03_018", "2015-04-24", 92, "2"⟩ ∧
    transferReview.supporting.map (·.provision) =
      [⟨.registered "cn_03_018", "2015-04-24", 87, "1"⟩,
       ⟨.registered "cn_03_018", "2015-04-24", 91, "1"⟩,
       ⟨.registered "cn_03_018", "2015-04-24", 92, "1"⟩,
       ⟨.registered "private_fund_regulation", "2023-07-03", 18, "1"⟩] := by decide

end CnLaw.Semantics.CivilCommercial.SecuritiesFunds.PrivateTransferEligibility
