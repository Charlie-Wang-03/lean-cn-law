import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 私募基金投资管理职责委托、关联交易和分主体罚款

《私募投资基金监督管理条例》第27、28、53、54条，国务院令第762号，
2023年7月3日公布，2023年9月1日起施行。见 corpus/private_fund_regulation.md。
同一管理人的一次委托或一笔交易。仅给出法定罚款区间，金额单位为分。
不决定具体裁量、竞合、没收额或警告与通报批评的选择。
-/

namespace CnLaw.Semantics.PrivateFunds.DelegationAndConflicts

open CnLaw CnLaw.Organization

/-- 委托行使管理职责和委托提供证券投资建议分别认定。 -/
@[legal_model] def improperDelegation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 27, "1"⟩
                 quotation := "私募基金管理人不得将投资管理职责委托他人行使。" }
     methods := [.literal]
     conclusion := "投资管理职责不得委托他人行使。委托其他机构提供证券投资建议时，该机构须具备法定资格。"
     scopeNote := "受托机构符合资格不解除管理职责委托禁令。"
     supporting := [
       { source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 27, "2"⟩
                     quotation := "私募基金管理人委托其他机构为私募基金提供证券投资建议服务的，接受委托的机构应当为《证券投资基金法》规定的基金投资顾问机构。" }
         role := .relatedProvision
         scopeNote := "受托提供证券投资建议的机构须符合证券投资基金法的要求。" }]
     externalFacts := ["委托他人行使管理职责、委托其他机构提供证券投资建议、该机构的法定顾问资格。"] },
   fun manage advice qualified => manage.or (advice.and qualified.not)⟩

theorem delegation_iff (m a q : FactStatus) :
    (improperDelegation.expected m a q = .established ↔ m = .established ∨
      (a = .established ∧ q = .negated)) ∧
    (improperDelegation.expected m a q = .negated ↔ m = .negated ∧
      (a = .negated ∨ q = .established)) := by
  cases m <;> cases a <;> cases q <;> decide

/-- 只输入已按该款核定的交易对象和应履行的义务。不存在托管人等特殊情形另核。 -/
@[legal_model] structure Transaction where
  coveredByParagraphTwo : FactStatus
  decisionProcedureFollowed : FactStatus
  informedInvestorsOnTime : FactStatus
  informedCustodianOnTime : FactStatus

@[legal_model] def proceduralBreach : LegalModel (Transaction → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 28, "2"⟩
                 quotation := "私募基金管理人运用私募基金财产与自己、投资者、所管理的其他私募基金、其实际控制人控制的其他私募基金管理人管理的私募基金，或者与其有重大利害关系的其他主体进行交易的，应当履行基金合同约定的决策程序，并及时向投资者和私募基金托管人提供相关信息。" }
     methods := [.literal]
     conclusion := "使用基金财产与本款主体交易，应依约履行决策程序并及时向投资者和托管人提供相关信息，缺任一项即有本款违反。"
     scopeNote := "仅核对第二款。履行程序不排除第一款不正当交易、利益输送或隐瞒。"
     externalFacts := ["同一笔交易的主体和资金归属、合同程序、向两类接收者及时提供相关信息的事实。"] },
   fun t => t.coveredByParagraphTwo.and (t.decisionProcedureFollowed.not.or
     (t.informedInvestorsOnTime.not.or t.informedCustodianOnTime.not))⟩

theorem procedure_iff (t : Transaction) :
    (proceduralBreach.expected t = .established ↔ t.coveredByParagraphTwo = .established ∧
      (t.decisionProcedureFollowed = .negated ∨ t.informedInvestorsOnTime = .negated ∨
       t.informedCustodianOnTime = .negated)) ∧
    (proceduralBreach.expected t = .negated ↔ t.coveredByParagraphTwo = .negated ∨
      (t.decisionProcedureFollowed = .established ∧ t.informedInvestorsOnTime = .established ∧
       t.informedCustodianOnTime = .established)) := by
  simp only [proceduralBreach, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 两个区间对应管理人和一名已认定的直接责任人员。缺区间不代表罚款为零。 -/
@[legal_model] structure Fines where
  manager : Option (Nat × Nat)
  person : Option (Nat × Nat)
  deriving DecidableEq

@[legal_model] def ranges (basis direct : FactStatus) : Fines :=
  ⟨if basis = .established then some (10000000, 100000000) else none,
   if basis.and direct = .established then some (3000000, 30000000) else none⟩

@[legal_model] def delegationFines : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Fines) :=
  ⟨{ source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 53, "1"⟩
                 quotation := "违反本条例第二十七条规定，私募基金管理人委托他人行使投资管理职责，或者委托不符合《证券投资基金法》规定的机构提供证券投资建议服务的，责令改正，给予警告或者通报批评，没收违法所得，并处10万元以上100万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告或者通报批评，并处3万元以上30万元以下的罚款。" }
     methods := [.literal]
     conclusion := "违反第27条，管理人罚款十万至一百万元，直接负责的主管人员和其他直接责任人员罚款三万至三十万元。"
     scopeNote := "只列罚款。责令改正、警告或者通报批评、没收违法所得的适用另核。"
     externalFacts := ["第27条所涉委托、顾问资格、拟处罚自然人是否属于直接责任人员范围。"] },
   fun m a q d => ranges (improperDelegation.expected m a q) d⟩

/-- 第一款违反必须与本笔关联交易相关。单有制度缺失不推定已经交易。 -/
@[legal_model] def conflictFines : LegalModel
    (FactStatus → FactStatus → Transaction → FactStatus → Fines) :=
  ⟨{ source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 54, "1"⟩
                 quotation := "违反本条例第二十八条规定，私募基金管理人从事关联交易的，责令改正，给予警告或者通报批评，没收违法所得，并处10万元以上100万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告或者通报批评，并处3万元以上30万元以下的罚款。" }
     methods := [.literal]
     conclusion := "违反第28条从事关联交易，管理人罚款十万至一百万元，直接负责的主管人员和其他直接责任人员罚款三万至三十万元。"
     scopeNote := "须另核从事关联交易的事实。仅提供罚款区间，不确定其他处理。"
     supporting := [
       { source := { provision := ⟨.registered "private_fund_regulation", "2023-07-03", .ordinary 28, "1"⟩
                     quotation := "私募基金管理人应当建立健全关联交易管理制度，不得以私募基金财产与关联方进行不正当交易或者利益输送，不得通过多层嵌套或者其他方式进行隐瞒。" }
         role := .relatedProvision
         scopeNote := "第一款违反与本笔交易的关联须外部查明。" }]
     externalFacts := ["从事关联交易、与之相关的第一款违反、第二款交易事实、直接责任人员身份。"] },
   fun traded first t d => ranges (traded.and (first.or (proceduralBreach.expected t))) d⟩

theorem fine_ranges (b d : FactStatus) :
    ((ranges b d).manager = some (10000000, 100000000) ↔ b = .established) ∧
    ((ranges b d).person = some (3000000, 30000000) ↔ b = .established ∧ d = .established) ∧
    ((ranges b d).manager = none ↔ b ≠ .established) ∧
    ((ranges b d).person = none ↔ b ≠ .established ∨ d ≠ .established) := by
  cases b <;> cases d <;> decide

theorem delegated_iff (m a q d : FactStatus) :
    delegationFines.expected m a q d = ranges (improperDelegation.expected m a q) d := rfl

theorem conflict_fines_eq (traded first : FactStatus) (t : Transaction) (d : FactStatus) :
    conflictFines.expected traded first t d =
      ranges (traded.and (first.or (proceduralBreach.expected t))) d := rfl

theorem conflict_iff (traded first : FactStatus) (t : Transaction) (d : FactStatus) :
    (conflictFines.expected traded first t d).manager = some (10000000, 100000000) ↔
      traded = .established ∧ (first = .established ∨ proceduralBreach.expected t = .established) := by
  exact (fine_ranges _ d).1.trans (by
    simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff])

theorem conflict_fines_iff (traded first : FactStatus) (t : Transaction) (d : FactStatus) :
    ((conflictFines.expected traded first t d).manager = some (10000000, 100000000) ↔
      traded = .established ∧ (first = .established ∨ proceduralBreach.expected t = .established)) ∧
    ((conflictFines.expected traded first t d).person = some (3000000, 30000000) ↔
      traded = .established ∧
        (first = .established ∨ proceduralBreach.expected t = .established) ∧
        d = .established) ∧
    ((conflictFines.expected traded first t d).manager = none ↔
      ¬ (traded = .established ∧
        (first = .established ∨ proceduralBreach.expected t = .established))) ∧
    ((conflictFines.expected traded first t d).person = none ↔
      ¬ (traded = .established ∧
        (first = .established ∨ proceduralBreach.expected t = .established)) ∨
      d ≠ .established) := by
  have h := fine_ranges (traded.and (first.or (proceduralBreach.expected t))) d
  simp only [conflict_fines_eq, ne_eq, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff] at h ⊢
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  constructor
  · intro hp
    rcases h.2.1.mp hp with ⟨⟨ht, hb⟩, hd⟩
    exact ⟨ht, hb, hd⟩
  · rintro ⟨ht, hb, hd⟩
    exact h.2.1.mpr ⟨⟨ht, hb⟩, hd⟩

theorem conflict_fines_person_edges :
    conflictFines.expected .established .established
      ⟨.established, .established, .established, .established⟩ .established =
        ⟨some (10000000, 100000000), some (3000000, 30000000)⟩ ∧
    conflictFines.expected .established .negated
      ⟨.established, .negated, .established, .established⟩ .established =
        ⟨some (10000000, 100000000), some (3000000, 30000000)⟩ ∧
    conflictFines.expected .established .negated
      ⟨.established, .negated, .established, .established⟩ .undetermined =
        ⟨some (10000000, 100000000), none⟩ ∧
    conflictFines.expected .undetermined .established
      ⟨.established, .established, .established, .established⟩ .established =
        ⟨none, none⟩ := by
  decide

theorem no_transaction (first d : FactStatus) (t : Transaction) :
    conflictFines.expected .negated first t d = ⟨none, none⟩ := by rfl

theorem recipients_separate (d : FactStatus) :
    conflictFines.expected .established .negated
      ⟨.established, .established, .established, .negated⟩ d = ranges .established d ∧
    conflictFines.expected .established .negated
      ⟨.established, .established, .negated, .established⟩ d = ranges .established d := by
  exact ⟨rfl, rfl⟩

theorem provision_locations :
    ((improperDelegation.reading.source :: improperDelegation.supporting) ++
     [proceduralBreach.reading.source, delegationFines.reading.source, conflictFines.reading.source] ++
     conflictFines.supporting).map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(.ordinary 27, "1"), (.ordinary 27, "2"), (.ordinary 28, "2"),
       (.ordinary 53, "1"), (.ordinary 54, "1"), (.ordinary 28, "1")] := by decide

end CnLaw.Semantics.PrivateFunds.DelegationAndConflicts

