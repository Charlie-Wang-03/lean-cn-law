import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 22 至 24 条：授权条件与新颖性宽限期

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验发明、实用新型三性、外观设计授权条件与申请日前六个月宽限期的条件组合；
现有技术、抵触申请、明显区别、在先合法权利冲突等均为外部核定的事实。

-/

namespace CnLaw.Semantics.PatentEligibility

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 22, "1"⟩
  quotation := "授予专利权的发明和实用新型，应当具备新颖性、创造性和实用性。"

/-- 第 22 条第 2 款、第 5 款：不属于现有技术且不存在抵触申请。 -/
@[legal_model] structure NoveltyFacts where
  priorArt : FactStatus
  conflictingApplication : FactStatus

@[legal_model] def novelty (f : NoveltyFacts) : FactStatus :=
  (f.priorArt.or f.conflictingApplication).not

theorem novelty_iff (f : NoveltyFacts) :
    novelty f = .established ↔ f.priorArt = .negated ∧ f.conflictingApplication = .negated := by
  unfold novelty
  cases f.priorArt <;> cases f.conflictingApplication <;> decide

theorem novelty_of_prior_art (f : NoveltyFacts) (h : f.priorArt = .established) :
    novelty f = .negated := by
  unfold novelty
  rw [h]
  rfl

theorem novelty_of_conflicting (f : NoveltyFacts) (h : f.conflictingApplication = .established) :
    novelty f = .negated := by
  unfold novelty
  rw [h]
  cases f.priorArt <;> rfl

/-- 第 22 条第 3 款：发明与实用新型的创造性条件分别核定。 -/
@[legal_model] structure InventivenessFacts where
  inventionFeatures : FactStatus
  inventionProgress : FactStatus
  utilityFeatures : FactStatus
  utilityProgress : FactStatus

@[legal_model] def inventionInventiveness (f : InventivenessFacts) : FactStatus :=
  f.inventionFeatures.and f.inventionProgress

@[legal_model] def utilityModelInventiveness (f : InventivenessFacts) : FactStatus :=
  f.utilityFeatures.and f.utilityProgress

theorem invention_inventiveness_iff (f : InventivenessFacts) :
    inventionInventiveness f = .established ↔
      f.inventionFeatures = .established ∧ f.inventionProgress = .established := by
  unfold inventionInventiveness
  cases f.inventionFeatures <;> cases f.inventionProgress <;> decide

theorem utility_inventiveness_iff (f : InventivenessFacts) :
    utilityModelInventiveness f = .established ↔
      f.utilityFeatures = .established ∧ f.utilityProgress = .established := by
  unfold utilityModelInventiveness
  cases f.utilityFeatures <;> cases f.utilityProgress <;> decide

/-- 第 22 条第 4 款：能够制造或者使用并产生积极效果。 -/
@[legal_model] structure PracticalityFacts where
  canMakeOrUse : FactStatus
  positiveEffect : FactStatus

@[legal_model] def practicality (f : PracticalityFacts) : FactStatus :=
  f.canMakeOrUse.and f.positiveEffect

theorem practicality_iff (f : PracticalityFacts) :
    practicality f = .established ↔
      f.canMakeOrUse = .established ∧ f.positiveEffect = .established := by
  unfold practicality
  cases f.canMakeOrUse <;> cases f.positiveEffect <;> decide

/-- 第 22 条第 1 款：新颖性、创造性与实用性三者并存。 -/
@[legal_model] structure PatentabilityFacts where
  novelty : FactStatus
  inventiveness : FactStatus
  utility : FactStatus

@[legal_model] def patentable (f : PatentabilityFacts) : FactStatus :=
  f.novelty.and (f.inventiveness.and f.utility)

theorem patentable_iff (f : PatentabilityFacts) :
    patentable f = .established ↔
      f.novelty = .established ∧ f.inventiveness = .established ∧ f.utility = .established := by
  unfold patentable
  cases f.novelty <;> cases f.inventiveness <;> cases f.utility <;> decide

theorem patentable_of_novelty_failure (f : PatentabilityFacts) (h : f.novelty = .negated) :
    patentable f = .negated := by
  unfold patentable
  rw [h]
  rfl

/-- 第 23 条：外观设计的新颖性、明显区别与在先权利冲突。 -/
@[legal_model] structure DesignFacts where
  priorDesign : FactStatus
  conflictingApplication : FactStatus
  distinctive : FactStatus
  priorRightConflict : FactStatus

@[legal_model] def designNovelty (f : DesignFacts) : FactStatus :=
  (f.priorDesign.or f.conflictingApplication).not

@[legal_model] def designGrantable (f : DesignFacts) : FactStatus :=
  ((designNovelty f).and f.distinctive).and f.priorRightConflict.not

theorem design_novelty_iff (f : DesignFacts) :
    designNovelty f = .established ↔
      f.priorDesign = .negated ∧ f.conflictingApplication = .negated := by
  unfold designNovelty
  cases f.priorDesign <;> cases f.conflictingApplication <;> decide

theorem design_grantable_iff (f : DesignFacts) :
    designGrantable f = .established ↔
      designNovelty f = .established ∧ f.distinctive = .established ∧
        f.priorRightConflict = .negated := by
  unfold designGrantable
  cases designNovelty f <;> cases f.distinctive <;> cases f.priorRightConflict <;> decide

/-- 第 24 条：申请日前六个月内且属于四项法定情形之一的，不丧失新颖性。 -/
@[legal_model] structure GraceFacts where
  withinSixMonths : FactStatus
  enumeratedGround : FactStatus

@[legal_model] def doesNotLoseNovelty (f : GraceFacts) : FactStatus :=
  f.withinSixMonths.and f.enumeratedGround

theorem grace_iff (f : GraceFacts) :
    doesNotLoseNovelty f = .established ↔
      f.withinSixMonths = .established ∧ f.enumeratedGround = .established := by
  unfold doesNotLoseNovelty
  cases f.withinSixMonths <;> cases f.enumeratedGround <;> decide

theorem grace_of_outside_six_months (f : GraceFacts) (h : f.withinSixMonths = .negated) :
    doesNotLoseNovelty f = .negated := by
  unfold doesNotLoseNovelty
  rw [h]
  rfl

@[legal_model] structure ModuleJudgments where
  novelty : NoveltyFacts → FactStatus
  inventionInventiveness : InventivenessFacts → FactStatus
  utilityModelInventiveness : InventivenessFacts → FactStatus
  practicality : PracticalityFacts → FactStatus
  patentable : PatentabilityFacts → FactStatus
  designNovelty : DesignFacts → FactStatus
  designGrantable : DesignFacts → FactStatus
  doesNotLoseNovelty : GraceFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨novelty, inventionInventiveness, utilityModelInventiveness, practicality, patentable,
    designNovelty, designGrantable, doesNotLoseNovelty⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 22, "2"⟩,
        "新颖性，是指该发明或者实用新型不属于现有技术；也没有任何单位或者个人就同样的发明或者实用新型在申请日以前向国务院专利行政部门提出过申请，并记载在申请日以后公布的专利申请文件或者公告的专利文件中。"⟩,
        .relatedProvision,
        "同条第 2 款界定新颖性：不属于现有技术，也无抵触申请。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 22, "3"⟩,
        "创造性，是指与现有技术相比，该发明具有突出的实质性特点和显著的进步，该实用新型具有实质性特点和进步。"⟩,
        .relatedProvision,
        "同条第 3 款分别界定发明与实用新型的创造性。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 22, "4"⟩,
        "实用性，是指该发明或者实用新型能够制造或者使用，并且能够产生积极效果。"⟩,
        .relatedProvision,
        "同条第 4 款界定实用性。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 22, "5"⟩,
        "本法所称现有技术，是指申请日以前在国内外为公众所知的技术。"⟩,
        .relatedProvision,
        "同条第 5 款界定现有技术的时间与地域范围。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 23, "1"⟩,
        "授予专利权的外观设计，应当不属于现有设计；也没有任何单位或者个人就同样的外观设计在申请日以前向国务院专利行政部门提出过申请，并记载在申请日以后公告的专利文件中。"⟩,
        .relatedProvision,
        "第 23 条第 1 款规定外观设计的新颖性。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 23, "2"⟩,
        "授予专利权的外观设计与现有设计或者现有设计特征的组合相比，应当具有明显区别。"⟩,
        .relatedProvision,
        "第 23 条第 2 款规定外观设计的明显区别。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 23, "3"⟩,
        "授予专利权的外观设计不得与他人在申请日以前已经取得的合法权利相冲突。"⟩,
        .relatedProvision,
        "第 23 条第 3 款规定外观设计的在先权利冲突禁止。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 24, "1"⟩,
        "申请专利的发明创造在申请日以前六个月内，有下列情形之一的，不丧失新颖性：\n（一）在国家出现紧急状态或者非常情况时，为公共利益目的首次公开的；\n（二）在中国政府主办或者承认的国际展览会上首次展出的；\n（三）在规定的学术会议或者技术会议上首次发表的；\n（四）他人未经申请人同意而泄露其内容的。"⟩,
        .relatedProvision,
        "第 24 条规定申请日前六个月内的四项不丧失新颖性情形。"⟩
    ]
    conclusion :=
      "第 22 条第 1 款要求发明和实用新型同时具备新颖性、创造性和实用性；" ++
      "第 2 至 5 款分别界定三性。第 23 条对外观设计另行要求不属于现有设计、明显区别且不与他人在先合法权利冲突。" ++
      "第 24 条在申请日前六个月内且属于四项法定情形之一时保留新颖性。"
    scopeNote :=
      "仅核验法定条件的逻辑组合；不判断现有技术、抵触申请、明显区别、在先权利冲突或六个月期间的具体事实，也不处理第 25 条排除客体与第 22 条之外的授权条件。"
    assumptions :=
      ["各项事实均针对同一发明创造、同一申请日核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定。"]
    externalFacts :=
      ["现有技术、抵触申请、发明的实质性特点和进步、实用新型的实质性特点和进步、制造或使用及积极效果、现有设计、明显区别、在先合法权利、公开是否发生在申请日前六个月及是否属于四项情形，均由外部核定。"]
  } moduleJudgments

end CnLaw.Semantics.PatentEligibility
