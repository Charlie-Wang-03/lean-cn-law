import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2015〕5号，2022年第二次修正，自2022-04-10施行，第73、74条。 -/
namespace CnLaw.Semantics.CivilProcedure.JointPartyJoinder
open CnLaw CnLaw.Organization

@[legal_source] def article73 : LawSource.SourceText where
  provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 73, "1"⟩
  quotation := "必须共同进行诉讼的当事人没有参加诉讼的，人民法院应当依照民事诉讼法第一百三十五条的规定，通知其参加；当事人也可以向人民法院申请追加。人民法院对当事人提出的申请，应当进行审查，申请理由不成立的，裁定驳回；申请理由成立的，书面通知被追加的当事人参加诉讼。"

@[legal_source] def article74 : LawSource.SourceText where
  provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 74, "1"⟩
  quotation := "人民法院追加共同诉讼的当事人时，应当通知其他当事人。应当追加的原告，已明确表示放弃实体权利的，可不予追加；既不愿意参加诉讼，又不放弃实体权利的，仍应追加为共同原告，其不参加诉讼，不影响人民法院对案件的审理和依法作出判决。"

@[legal_model] structure Facts where
  necessary : FactStatus
  absent : FactStatus
  application : FactStatus
  grounds : FactStatus
  joinder : FactStatus
  shouldJoinPlaintiff : FactStatus
  expressWaiver : FactStatus
  unwilling : FactStatus
  noWaiver : FactStatus

/-- 顺序：依职权通知、申请许可、审查、驳回、书面通知；通知其他人、不追加许可、仍追加、不参加不影响审判。 -/
@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := article73
     methods := [.literal, .systematic]
     supporting := [⟨article74, .relatedProvision, "追加时通知其他人及应追加原告的特殊分支。"⟩]
     conclusion := "分别核对通知、申请、审查、驳回与书面通知，以及追加时通知、放弃的裁量许可和拒参加不放弃的继续追加与审判。"
     scopeNote := "各输出仅对应本条路径，否定不代表排除其他法定途径。放弃与否、申请理由及应追加身份由外部核定。"
     externalFacts := ["必要共同诉讼、未参加、申请及理由、追加、应追加原告、明确放弃、拒绝参加和不放弃。"] },
   fun f =>
     let missing := f.necessary.and f.absent
     let refusal := f.shouldJoinPlaintiff.and (f.unwilling.and f.noWaiver)
     ((missing, missing, f.application, f.application.and f.grounds.not, f.application.and f.grounds),
      (f.joinder, f.shouldJoinPlaintiff.and f.expressWaiver, refusal, refusal))⟩

 theorem components (f : Facts) :
    (combined.expected f).1.1 = f.necessary.and f.absent ∧
    (combined.expected f).1.2.1 = f.necessary.and f.absent ∧
    (combined.expected f).1.2.2.1 = f.application ∧
    (combined.expected f).1.2.2.2.1 = f.application.and f.grounds.not ∧
    (combined.expected f).1.2.2.2.2 = f.application.and f.grounds ∧
    (combined.expected f).2.1 = f.joinder ∧
    (combined.expected f).2.2.1 = f.shouldJoinPlaintiff.and f.expressWaiver ∧
    (combined.expected f).2.2.2.1 = f.shouldJoinPlaintiff.and (f.unwilling.and f.noWaiver) ∧
    (combined.expected f).2.2.2.2 = f.shouldJoinPlaintiff.and (f.unwilling.and f.noWaiver) := by simp [combined]

theorem established_components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.necessary = .established ∧ f.absent = .established) ∧
    ((combined.expected f).1.2.1 = .established ↔ f.necessary = .established ∧ f.absent = .established) ∧
    ((combined.expected f).1.2.2.1 = .established ↔ f.application = .established) ∧
    ((combined.expected f).1.2.2.2.1 = .established ↔ f.application = .established ∧ f.grounds = .negated) ∧
    ((combined.expected f).1.2.2.2.2 = .established ↔ f.application = .established ∧ f.grounds = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.joinder = .established) ∧
    ((combined.expected f).2.2.1 = .established ↔ f.shouldJoinPlaintiff = .established ∧ f.expressWaiver = .established) ∧
    ((combined.expected f).2.2.2.1 = .established ↔ f.shouldJoinPlaintiff = .established ∧ f.unwilling = .established ∧ f.noWaiver = .established) ∧
    ((combined.expected f).2.2.2.2 = .established ↔ f.shouldJoinPlaintiff = .established ∧ f.unwilling = .established ∧ f.noWaiver = .established) := by
  simp only [combined, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

theorem negated_components (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.necessary = .negated ∨ f.absent = .negated) ∧
    ((combined.expected f).1.2.1 = .negated ↔ f.necessary = .negated ∨ f.absent = .negated) ∧
    ((combined.expected f).1.2.2.1 = .negated ↔ f.application = .negated) ∧
    ((combined.expected f).1.2.2.2.1 = .negated ↔ f.application = .negated ∨ f.grounds = .established) ∧
    ((combined.expected f).1.2.2.2.2 = .negated ↔ f.application = .negated ∨ f.grounds = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.joinder = .negated) ∧
    ((combined.expected f).2.2.1 = .negated ↔ f.shouldJoinPlaintiff = .negated ∨ f.expressWaiver = .negated) ∧
    ((combined.expected f).2.2.2.1 = .negated ↔ f.shouldJoinPlaintiff = .negated ∨ f.unwilling = .negated ∨ f.noWaiver = .negated) ∧
    ((combined.expected f).2.2.2.2 = .negated ↔ f.shouldJoinPlaintiff = .negated ∨ f.unwilling = .negated ∨ f.noWaiver = .negated) := by
  simp only [combined, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

 theorem boundaries :
    (combined.expected ⟨.established,.established,.negated,.undetermined,.negated,.established,.undetermined,.established,.undetermined⟩).1.1 = .established ∧
    (combined.expected ⟨.established,.established,.established,.undetermined,.negated,.established,.undetermined,.established,.undetermined⟩).1.2.2.2.1 = .undetermined ∧
    (combined.expected ⟨.established,.established,.established,.undetermined,.negated,.established,.undetermined,.established,.undetermined⟩).2.2.2.1 = .undetermined ∧
    (combined.expected ⟨.established,.established,.established,.established,.established,.established,.established,.negated,.negated⟩).2.2.1 = .established ∧
    (combined.expected ⟨.established,.established,.established,.negated,.established,.established,.negated,.established,.established⟩).2.2.2.1 = .established := by decide

theorem source_identity :
    combined.reading.source = article73 ∧ combined.supporting = [article74] ∧
    article73.provision = ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 73, "1"⟩ ∧
    article74.provision = ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 74, "1"⟩ ∧
    article73.provision ≠ article74.provision ∧
    article73.provision ≠ ⟨.registered "cn_09_003", "2022-04-10", 73, "1"⟩ ∧
    article74.provision ≠ ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2015-02-04", 74, "1"⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  decide
theorem source_boundaries :
    combined.reading.source = article73 ∧
    article73.quotation = "必须共同进行诉讼的当事人没有参加诉讼的，人民法院应当依照民事诉讼法第一百三十五条的规定，通知其参加；当事人也可以向人民法院申请追加。人民法院对当事人提出的申请，应当进行审查，申请理由不成立的，裁定驳回；申请理由成立的，书面通知被追加的当事人参加诉讼。" := by exact ⟨rfl, rfl⟩

theorem quotation74 :
    combined.supporting = [article74] ∧
    article74.quotation = "人民法院追加共同诉讼的当事人时，应当通知其他当事人。应当追加的原告，已明确表示放弃实体权利的，可不予追加；既不愿意参加诉讼，又不放弃实体权利的，仍应追加为共同原告，其不参加诉讼，不影响人民法院对案件的审理和依法作出判决。" := by exact ⟨rfl, rfl⟩

theorem adjacent_sources :
    combined.reading.source = article73 ∧ combined.supporting = [article74] ∧
    article73.provision ≠ ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 72, "1"⟩ ∧
    article74.provision ≠ ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 75, "1"⟩ ∧
    article73.provision ≠ ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2015-02-04", 73, "1"⟩ ∧
    article74.provision ≠ ⟨.registered "cn_09_003", "2022-04-10", 74, "1"⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  decide

end CnLaw.Semantics.CivilProcedure.JointPartyJoinder
