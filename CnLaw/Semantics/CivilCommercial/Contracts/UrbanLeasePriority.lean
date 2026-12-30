import CnLaw.Kernel.LegalModel.Attributes
namespace CnLaw.Semantics.CivilCommercial.UrbanLeasePriority
open CnLaw Organization FactStatus

@[legal_model] structure Facts where
  applicable : FactStatus
  sameLandlord : FactStatus
  sameHouse : FactStatus
  competing : FactStatus
  allValid : FactStatus
  allClaim : FactStatus
  aPossesses : FactStatus
  bPossesses : FactStatus
  aRegistered : FactStatus
  bRegistered : FactStatus
  aEarlier : FactStatus
  bEarlier : FactStatus
  cannotObtain : FactStatus
  terminationClaim : FactStatus
  damagesClaim : FactStatus

@[legal_model] def rule : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1"⟩, quotation := "出租人就同一房屋订立数份租赁合同，在合同均有效的情况下，承租人均主张履行合同的，人民法院按照下列顺序确定履行合同的承租人：" }
     methods := [.literal]
     conclusion := "比较两个承租人的严格优先依据，分别识别解除和赔偿请求的转致。"
     scopeNote := "同级不补充裁判；否定仅表示模型未确认严格优先。救济仅刻画本条前款场景下的转致，不判断其他场景；不能取得不从落选推定。"
     supporting := [
       ⟨{ provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.1"⟩, quotation := "（一）已经合法占有租赁房屋的；" }, .relatedProvision, "第一项。"⟩,
       ⟨{ provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.2"⟩, quotation := "（二）已经办理登记备案手续的；" }, .relatedProvision, "第二项。"⟩,
       ⟨{ provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.3"⟩, quotation := "（三）合同成立在先的。" }, .relatedProvision, "第三项。"⟩,
       ⟨{ provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "2"⟩, quotation := "不能取得租赁房屋的承租人请求解除合同、赔偿损失的，依照民法典的有关规定处理。" }, .relatedProvision, "第二款转致。"⟩]
     externalFacts := ["适用范围、竞争关系、效力和请求、合法占有、登记、成立先后、实际不能取得及各项请求。"] },
   fun f =>
     let base := f.applicable.and (f.sameLandlord.and (f.sameHouse.and (f.competing.and (f.allValid.and f.allClaim))))
     let a := (f.aPossesses.and f.bPossesses.not).or ((f.aPossesses.not.and f.bPossesses.not).and ((f.aRegistered.and f.bRegistered.not).or ((f.aRegistered.not.and f.bRegistered.not).and f.aEarlier)))
     let b := (f.bPossesses.and f.aPossesses.not).or ((f.bPossesses.not.and f.aPossesses.not).and ((f.bRegistered.and f.aRegistered.not).or ((f.bRegistered.not.and f.aRegistered.not).and f.bEarlier)))
     (base.and a, base.and b, base.and (f.cannotObtain.and f.terminationClaim), base.and (f.cannotObtain.and f.damagesClaim))⟩

@[legal_auxiliary "三态结果成立和排除的规格"]
def exactStatus (v : FactStatus) (yes no : Prop) : Prop := (v = .established ↔ yes) ∧ (v = .negated ↔ no)

theorem relief_exact (f : Facts) :
    let scope := f.applicable = .established ∧ f.sameLandlord = .established ∧ f.sameHouse = .established ∧ f.competing = .established ∧ f.allValid = .established ∧ f.allClaim = .established
    let excluded := f.applicable = .negated ∨ f.sameLandlord = .negated ∨ f.sameHouse = .negated ∨ f.competing = .negated ∨ f.allValid = .negated ∨ f.allClaim = .negated
    exactStatus (rule.expected f).2.2.1
      (scope ∧ f.cannotObtain = .established ∧ f.terminationClaim = .established)
      (excluded ∨ f.cannotObtain = .negated ∨ f.terminationClaim = .negated) ∧
    exactStatus (rule.expected f).2.2.2
      (scope ∧ f.cannotObtain = .established ∧ f.damagesClaim = .established)
      (excluded ∨ f.cannotObtain = .negated ∨ f.damagesClaim = .negated) := by
  simp only [exactStatus, rule, and_eq_established_iff, and_eq_negated_iff]
  grind

/-- 仅排除本模型的第五条场景转致，不排除其他法源下的救济。 -/
theorem relief_no_competition (f : Facts) (h : f.competing = .negated) :
    (rule.expected f).2.2.1 = .negated ∧ (rule.expected f).2.2.2 = .negated := by
  have excluded : f.applicable = .negated ∨ f.sameLandlord = .negated ∨ f.sameHouse = .negated ∨ f.competing = .negated ∨ f.allValid = .negated ∨ f.allClaim = .negated := by simp [h]
  exact ⟨(relief_exact f).1.2.mpr (Or.inl excluded), (relief_exact f).2.2.mpr (Or.inl excluded)⟩

theorem priority_exact (f : Facts) :
    let scope := f.applicable = .established ∧ f.sameLandlord = .established ∧ f.sameHouse = .established ∧ f.competing = .established ∧ f.allValid = .established ∧ f.allClaim = .established
    let excluded := f.applicable = .negated ∨ f.sameLandlord = .negated ∨ f.sameHouse = .negated ∨ f.competing = .negated ∨ f.allValid = .negated ∨ f.allClaim = .negated
    let win := fun ap bp ar br early =>
      (ap = .established ∧ bp = .negated) ∨ (ap = .negated ∧ bp = .negated ∧ ((ar = .established ∧ br = .negated) ∨ (ar = .negated ∧ br = .negated ∧ early = .established)))
    let lose := fun ap bp ar br early =>
      (ap = .negated ∨ bp = .established) ∧ (ap = .established ∨ bp = .established ∨ ((ar = .negated ∨ br = .established) ∧ (ar = .established ∨ br = .established ∨ early = .negated)))
    exactStatus (rule.expected f).1 (scope ∧ win f.aPossesses f.bPossesses f.aRegistered f.bRegistered f.aEarlier) (excluded ∨ lose f.aPossesses f.bPossesses f.aRegistered f.bRegistered f.aEarlier) ∧
    exactStatus (rule.expected f).2.1 (scope ∧ win f.bPossesses f.aPossesses f.bRegistered f.aRegistered f.bEarlier) (excluded ∨ lose f.bPossesses f.aPossesses f.bRegistered f.aRegistered f.bEarlier) := by
  simp only [exactStatus, rule, and_eq_established_iff, and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff, not_eq_established_iff, not_eq_negated_iff]
  grind

@[legal_auxiliary "任意三态值的成立、否定与待核关系"]
theorem pending_spec (v : FactStatus) (p n : Prop) (h : exactStatus v p n) :
    v = .undetermined ↔ ¬ p ∧ ¬ n := by
  rw [← h.1, ← h.2]
  cases v <;> decide

example : rule.expected ⟨.established,.established,.established,.established,.established,.established,
  .established,.negated,.negated,.established,.negated,.established,.established,.negated,.established⟩ =
  (.established,.negated,.negated,.established) := by decide
example : rule.expected ⟨.established,.established,.established,.established,.established,.established,
  .undetermined,.negated,.negated,.established,.established,.negated,.undetermined,.established,.negated⟩ =
  (.undetermined,.undetermined,.undetermined,.negated) := by decide
example : rule.expected ⟨.established,.established,.established,.established,.established,.established,
  .negated,.negated,.established,.negated,.negated,.established,.negated,.established,.established⟩ =
  (.established,.negated,.negated,.negated) := by decide
example : rule.expected ⟨.established,.established,.established,.established,.established,.established,
  .negated,.negated,.negated,.negated,.established,.negated,.negated,.negated,.negated⟩ =
  (.established,.negated,.negated,.negated) := by decide
example : rule.expected ⟨.established,.established,.established,.established,.established,.established,
  .negated,.negated,.established,.established,.undetermined,.undetermined,.negated,.negated,.negated⟩ =
  (.negated,.negated,.negated,.negated) := by decide
example : rule.expected ⟨.established,.established,.established,.established,.undetermined,.established,
  .established,.negated,.negated,.established,.negated,.established,.negated,.negated,.negated⟩ =
  (.undetermined,.negated,.negated,.negated) := by decide

theorem source_binding : rule.reading.source.provision.law = .pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释" ∧
  rule.reading.source.provision.article = .ordinary 5 ∧ rule.reading.source.provision.paragraph = "1" ∧
  rule.reading.source.provision.edition = "2021-01-01" := by decide

/-- 主条文与各项、第二款的身份、版次、位置和原文分别固定。 -/
theorem source_texts_exact :
    rule.reading.source = { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1"⟩, quotation := "出租人就同一房屋订立数份租赁合同，在合同均有效的情况下，承租人均主张履行合同的，人民法院按照下列顺序确定履行合同的承租人：" } ∧
    rule.reading.supporting.map (fun x => x.source) = [
      { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.1"⟩, quotation := "（一）已经合法占有租赁房屋的；" },
      { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.2"⟩, quotation := "（二）已经办理登记备案手续的；" },
      { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "1.3"⟩, quotation := "（三）合同成立在先的。" },
      { provision := ⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 5, "2"⟩, quotation := "不能取得租赁房屋的承租人请求解除合同、赔偿损失的，依照民法典的有关规定处理。" }] := ⟨rfl, rfl⟩
end CnLaw.Semantics.CivilCommercial.UrbanLeasePriority
