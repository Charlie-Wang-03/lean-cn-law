import CnLaw.Semantics.Social.LaborContract.TerminationConditions

/-!
# 《中华人民共和国劳动合同法》履行、解除与终止后的救济
2012 年修正，2013-07-01 起施行。第32、33条查拒绝指令与履行，第36、44条与
第46条联查解除、终止及经济补偿，第48条另查违法解除或终止的救济。
每次核对同一劳动关系和同一事件。否定只针对所问要件，不裁判整体合法性。
-/

namespace CnLaw.Semantics.Social.LaborContract.PerformanceAndRemedies
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.LaborContract.Editions
open CnLaw.Semantics.Social.LaborContract.TerminationConditions

/-- 两类危险指令分别核定。仅评价对该指令的拒绝。 -/
@[legal_model] def refusal : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 32 "1"
        "劳动者拒绝用人单位管理人员违章指挥、强令冒险作业的，不视为违反劳动合同。"
     methods := [.literal]
     conclusion := "管理人员发出的指令有任一所列危险情形，劳动者拒绝即受保护。"
     scopeNote := "双方身份不符或未核时待核。未触发本款不证明违约。"
     externalFacts := ["拒绝者为劳动者且指令来自其用人单位管理人员、实际拒绝、违章指挥、强令冒险作业。"] },
   fun parties refused improper forced =>
     if parties = .established then refused.and (improper.or forced) else .undetermined⟩

theorem exit_refusal_test (p r i f : FactStatus) :
    (refusal.expected p r i f = .established ↔
      p = .established ∧ r = .established ∧ (i = .established ∨ f = .established)) ∧
    (refusal.expected p r i f = .negated ↔
      p = .established ∧ (r = .negated ∨ (i = .negated ∧ f = .negated))) := by
  cases p <;> simp [refusal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 用人单位变更的事项，限明文举例。 -/
@[legal_model, legal_non_action] inductive Detail where
  | name | legalRepresentative | principal | investor
  deriving DecidableEq, Repr

@[legal_model] def details : LegalModel (List Detail) :=
  ⟨{ source := laborContractFamily.source .amended2012 33 "1"
        "名称、法定代表人、主要负责人或者投资人"
     methods := [.literal]
     conclusion := "四项各自可单独发生变更。"
     scopeNote := "等字所涉其他事项不从明列词项自动推出。" },
   [.name, .legalRepresentative, .principal, .investor]⟩

@[legal_model] def detailWords : LegalModel.EnumerationMapping details :=
  { entries := [("名称", [.name]), ("法定代表人", [.legalRepresentative]),
      ("主要负责人", [.principal]), ("投资人", [.investor])] }

@[legal_model] def unaffected : LegalModel (FactStatus → Option Detail → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 33 "1"
        "用人单位变更名称、法定代表人、主要负责人或者投资人等事项，不影响劳动合同的履行。"
     methods := [.literal]
     conclusion := "变更发生在原用人单位，任一明列事项的变更本身不影响履行。"
     scopeNote := "不判断其他原因能否阻却履行。未分类与未列明的事项均待核。"
     supporting := [⟨details.reading.source, .relatedProvision, "原文明列的事项。"⟩]
     externalFacts := ["确系本合同用人单位发生变更、变更事项类别。"] },
   fun employer item =>
     if employer = .established ∧ item.any (fun d => decide (d ∈ details.expected)) then
       .established
     else .undetermined⟩

theorem exit_detail_effect (e : FactStatus) (d : Option Detail) :
    unaffected.expected e d =
      if e = .established ∧ d.isSome then .established else .undetermined := by
  cases e <;> cases d <;> first | rfl | (rename_i k; cases k <;> rfl)

/-! ## 许可解除与补偿事由 -/

@[legal_model] def consent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 36 "1"
        "用人单位与劳动者协商一致，可以解除劳动合同。"
     methods := [.literal]
     conclusion := "在同一解除方案上经协商形成双方合意即取得解除许可。"
     scopeNote := "仅查合同双方。许可不证明实际解除，也不限定谁先提出。"
     externalFacts := ["用人单位和劳动者在协商中分别同意同一方案。"] },
   FactStatus.and⟩

theorem exit_mutual_permission (e w : FactStatus) :
    (consent.expected e w = .established ↔ e = .established ∧ w = .established) ∧
    (consent.expected e w = .negated ↔ e = .negated ∨ w = .negated) := by
  cases e <;> cases w <;> decide

/-- 约定期限届满且无阻却事由，供第44条和第46条共同使用。 -/
@[legal_model] def effectiveExpiry (due blocked : FactStatus) : FactStatus :=
  due.and blocked.not

/-- 约定期限到达和有无阻止本次期满终止的障碍分别核定。破产宣告独立。 -/
@[legal_model] def ending : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 44 "1"
        "有下列情形之一的，劳动合同终止："
     methods := [.literal, .systematic]
     conclusion := "期满与依法宣告破产各成一条终止路径。期满须按实际适用的期限判断。"
     scopeNote := "只返回第一项和第四项，不由约定日期推断已无续延。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 44 "1.1" "劳动合同期满的；",
        .relatedProvision, "第一项查期满。"⟩,
       ⟨laborContractFamily.source .amended2012 44 "1.4" "用人单位被依法宣告破产的；",
        .relatedProvision, "第四项须已依法宣告。"⟩]
     externalFacts := ["约定期限已到、仍有阻却本次期满终止的事由、用人单位被依法宣告破产。"] },
   fun due blocked bankrupt => (effectiveExpiry due blocked, bankrupt)⟩

theorem exit_expiry_ground (d b k : FactStatus) :
    ((ending.expected d b k).1 = .established ↔ d = .established ∧ b = .negated) ∧
    ((ending.expected d b k).1 = .negated ↔ d = .negated ∨ b = .established) ∧
    (ending.expected d b k).2 = k := by
  cases d <;> cases b <;> simp [ending, effectiveExpiry] <;> decide

theorem exit_bankruptcy_independent (d : FactStatus) :
    ending.expected d .established .established = (.negated, .established) := by
  cases d <;> rfl

/-- 第46条第1项只接第38条第1款第4项。事由成立和据此实际解除分别查明。 -/
@[legal_model] def workerExitPay : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 46 "1.1"
        "（一）劳动者依照本法第三十八条规定解除劳动合同的；"
     methods := [.systematic]
     conclusion := "违法制度造成损害，劳动者据此实际解除并符合其余适用要求时，单位应付经济补偿。"
     scopeNote := "只查规章制度路径，不从事由成立推定已行使解除权。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 46 "1"
         "有下列情形之一的，用人单位应当向劳动者支付经济补偿：", .relatedProvision, "给付义务。"⟩,
       ⟨harmfulRules.reading.source, .relatedProvision, "违法制度损害权益。"⟩]
     externalFacts := ["制度违法、由此受损、劳动者据此实际解除、其余适用要求均满足（无其他要求时成立）。"] },
   fun illegal harm ended rest => (harmfulRules.expected illegal harm).and (ended.and rest)⟩

theorem exit_worker_pay_test (i h a r : FactStatus) :
    workerExitPay.expected i h a r = (i.and h).and (a.and r) := rfl

@[legal_model] def negotiatedPay : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 46 "1.2"
        "用人单位依照本法第三十六条规定向劳动者提出解除劳动合同并与劳动者协商一致解除劳动合同的；"
     methods := [.systematic]
     conclusion := "协商许可之外还要由单位提出并实际解除，才触发本项经济补偿。"
     scopeNote := "实际解除指结束劳动关系的事实，不能反推有合意。本项未成立仍可另查其他依据。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 46 "1"
         "有下列情形之一的，用人单位应当向劳动者支付经济补偿：", .relatedProvision, "给付义务。"⟩,
       ⟨consent.reading.source, .relatedProvision, "双方协商一致。"⟩]
     externalFacts := ["对同一解除方案的双方意思、提出方是否单位、是否实际解除。"] },
   fun e w proposed ended => (consent.expected e w).and (proposed.and ended)⟩

theorem exit_negotiated_pay_test (e w p a : FactStatus) :
    (negotiatedPay.expected e w p a = .established ↔
      (e = .established ∧ w = .established) ∧ p = .established ∧ a = .established) ∧
    (negotiatedPay.expected e w p a = .negated ↔
      (e = .negated ∨ w = .negated) ∨ p = .negated ∨ a = .negated) := by
  simp only [negotiatedPay, consent, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_self]

theorem exit_initiator_difference (a : FactStatus) :
    negotiatedPay.expected .established .established .established a = a ∧
    negotiatedPay.expected .established .established .negated a = .negated ∧
    negotiatedPay.expected .established .established .undetermined .established =
      .undetermined := by
  cases a <;> decide

/-- 第46条第3项只接第40条第2项。第39条的判断不参与该项补偿。 -/
@[legal_model] def capabilityPay : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Option Nat →
     FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 46 "1.3"
        "（三）用人单位依照本法第四十条规定解除劳动合同的；"
     methods := [.systematic]
     conclusion := "不能胜任事由及替代手续符合要求，未受保护禁令阻却，单位据此实际解除且其余适用要求满足，才触发本路径补偿。"
     scopeNote := "仅核第40条第2项路径。工会程序等其余要求及其法律效果另核。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 46 "1"
         "有下列情形之一的，用人单位应当向劳动者支付经济补偿：", .relatedProvision, "给付义务。"⟩,
       ⟨capability.reading.source, .relatedProvision, "不能胜任事由。"⟩,
       ⟨employerNotice.reading.source, .relatedProvision, "预告或额外支付。"⟩,
       ⟨protectedExit.reading.source, .relatedProvision, "解除限制。"⟩]
     externalFacts := ["初评、培训、调岗、复评、书面通知本人、提前日数、额外支付、医疗期保护、其他保护情形、单位据此实际解除、其余适用要求均满足。"] },
   fun initial trained moved still written days paid medical other ended rest =>
     let ground := capability.expected initial trained moved still
     let notice := employerNotice.expected written days paid
     (capabilityAfterProtection ground notice medical other).and (ended.and rest)⟩

theorem exit_capability_pay_test (i t m s w : FactStatus) (days : Option Nat)
    (p b o a r : FactStatus) :
    capabilityPay.expected i t m s w days p b o a r =
      ((((i.and (t.or m)).and s).and (employerNotice.expected w days p)).and (b.or o).not).and
        (a.and r) := rfl

/-- 只核对固定期限合同的期满补偿。续订条件须与合同约定比较。 -/
@[legal_model] def expiryPay : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 46 "1.5"
        "除用人单位维持或者提高劳动合同约定条件续订劳动合同，劳动者不同意续订的情形外，依照本法第四十四条第一项规定终止固定期限劳动合同的；"
     methods := [.systematic]
     conclusion := "固定期限合同因期满终止，单位按不低于约定条件提出续订且劳动者不同意时排除本项。"
     scopeNote := "只查期满路径。无此续订提议时无需从沉默推断拒绝。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 46 "1"
         "有下列情形之一的，用人单位应当向劳动者支付经济补偿：", .relatedProvision, "给付义务。"⟩,
       ⟨laborContractFamily.source .amended2012 44 "1.1" "劳动合同期满的；",
         .relatedProvision, "适用期满终止路径。"⟩]
     externalFacts := ["固定期限、期限已到、期满终止障碍、单位提出维持或提高条件的续订、劳动者不同意续订。"] },
   fun fixed due blocked offer declines =>
     (fixed.and (effectiveExpiry due blocked)).and (offer.and declines).not⟩

theorem exit_expiry_pay_test (f d b o r : FactStatus) :
    (expiryPay.expected f d b o r = .established ↔
      (f = .established ∧ d = .established ∧ b = .negated) ∧
        (o = .negated ∨ r = .negated)) ∧
    (expiryPay.expected f d b o r = .negated ↔
      (f = .negated ∨ d = .negated ∨ b = .established) ∨
        (o = .established ∧ r = .established)) := by
  simp only [expiryPay, effectiveExpiry, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self,
    and_self]

theorem exit_renewal_exception (r : FactStatus) :
    expiryPay.expected .established .established .negated .negated r = .established ∧
    expiryPay.expected .established .established .negated .established r = r.not ∧
    expiryPay.expected .established .established .negated .undetermined .established =
      .undetermined := by
  cases r <;> decide

/-! ## 违法解除或者终止后的两段条件和实际救济 -/

@[legal_model] def remedies : LegalModel
    (FactStatus → FactStatus → FactStatus →
      (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := laborContractFamily.source .amended2012 48 "1"
        "用人单位违反本法规定解除或者终止劳动合同，劳动者要求继续履行劳动合同的，用人单位应当继续履行；劳动者不要求继续履行劳动合同或者劳动合同已经不能继续履行的，用人单位应当依照本法第八十七条规定支付赔偿金。"
     methods := [.literal, .systematic]
     conclusion := "两段共用违法前提。前段查请求，后段查不请求或已经不能履行。不能履行独立触发赔偿，排除继续履行。"
     scopeNote := "首对保留两段条件，次对为继续履行和赔偿金义务。不能履行须另核，不计金额。"
     externalFacts := ["用人单位违法解除或终止、劳动者要求继续履行、已经不能继续履行。"] },
   fun unlawful request impossible =>
     let requested := unlawful.and request
     let damages := unlawful.and (request.not.or impossible)
     ((requested, damages), (requested.and impossible.not, damages))⟩

/-- 两段同时命中恰在已请求却不能履行时。 -/
theorem exit_clause_overlap (u r i : FactStatus) :
    (remedies.expected u r i).1 = (.established, .established) ↔
      u = .established ∧ r = .established ∧ i = .established := by
  cases u <;> cases r <;> cases i <;> decide

theorem exit_remedy_split (u r i : FactStatus) :
    ((remedies.expected u r i).2.1 = .established ↔
      u = .established ∧ r = .established ∧ i = .negated) ∧
    ((remedies.expected u r i).2.1 = .negated ↔
      u = .negated ∨ r = .negated ∨ i = .established) ∧
    ((remedies.expected u r i).2.2 = .established ↔
      u = .established ∧ (r = .negated ∨ i = .established)) ∧
    ((remedies.expected u r i).2.2 = .negated ↔
      u = .negated ∨ (r = .established ∧ i = .negated)) := by
  cases u <;> cases r <;> cases i <;> decide

theorem exit_impossible_damages (r : FactStatus) :
    (remedies.expected .established r .established).2 = (.negated, .established) ∧
    (remedies.expected .established .negated r).2 = (.negated, .established) ∧
    (remedies.expected .established .established .undetermined).2 =
      (.undetermined, .undetermined) := by
  cases r <;> decide

/-- 第48条两段均以违法为前提。前段只另查请求，后段另查不请求或已不能履行。 -/
theorem exit_clause_conditions (u r i : FactStatus) :
    (remedies.expected u r i).1 = (u.and r, u.and (r.not.or i)) := rfl

-- 已请求且能履行。交换两段会把首对误报为（否，是），次对不变。
example : remedies.expected .established .established .negated =
    ((.established, .negated), (.established, .negated)) := rfl

-- 已请求，能否履行待核。前段成立，后段和两项救济待核。
example : remedies.expected .established .established .undetermined =
    ((.established, .undetermined), (.undetermined, .undetermined)) := rfl

-- 已请求但已不能履行。两段均命中，最终只付赔偿金。
example : remedies.expected .established .established .established =
    ((.established, .established), (.negated, .established)) := rfl

-- 同一医疗期事实。仅在已核实该保护是唯一期满障碍时将其传给 ending。
-- 单位已依第40条实际解除，第48条的违法性仍由外部独立认定。
example :
    let bar := medicalBar.expected .established .negated .established
    capabilityPay.expected .established .established .negated .established .negated none
      .established bar .negated .established .established = .negated ∧
    ending.expected .established bar .negated = (.negated, .negated) ∧
    (remedies.expected .established .established .negated).2 = (.established, .negated) := by
  decide

example : capabilityPay.expected .established .established .negated .established .negated none
    .established .negated .negated .established .established = .established := rfl

example : workerExitPay.expected .established .established .negated .established = .negated := rfl

example : expiryPay.expected .established .established .negated .established .established =
    .negated := rfl

example : expiryPay.expected .established .established .negated .negated .established =
    .established := rfl

-- 逐模型锁定主引及其辅引的位置。
example :
    let readings := [refusal.reading, details.reading, unaffected.reading, consent.reading,
      ending.reading, workerExitPay.reading, negotiatedPay.reading, capabilityPay.reading, expiryPay.reading,
      remedies.reading]
    readings.map (fun r => (r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph))) =
      [[(32, "1")], [(33, "1")], [(33, "1"), (33, "1")], [(36, "1")],
       [(44, "1"), (44, "1.1"), (44, "1.4")],
       [(46, "1.1"), (46, "1"), (38, "1.4")], [(46, "1.2"), (46, "1"), (36, "1")],
       [(46, "1.3"), (46, "1"), (40, "1.2"), (40, "1"), (42, "1")],
       [(46, "1.5"), (46, "1"), (44, "1.1")], [(48, "1")]] := rfl

end CnLaw.Semantics.Social.LaborContract.PerformanceAndRemedies
