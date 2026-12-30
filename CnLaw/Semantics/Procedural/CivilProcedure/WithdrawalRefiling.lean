import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-! 民诉法解释（2022年第二次修正，法释〔2022〕11号，2022-04-10施行）。
https://www.court.gov.cn/fabu/xiangqing/353651.html -/
namespace CnLaw.Semantics.WithdrawalRefiling
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  withdrawn : FactStatus
  treatedWithdrawn : FactStatus
  refilingByPlaintiff : FactStatus
  sameRequest : FactStatus
  divorce : FactStatus
  withinSixMonths : FactStatus
  newCircumstances : FactStatus
  newReasons : FactStatus
  sameMatter : FactStatus
  priorPending : FactStatus
  priorJudgmentEffective : FactStatus
  sameParties : FactStatus
  sameSubject : FactStatus
  substantiallyNegates : FactStatus
  accepted : FactStatus
  otherProvision : FactStatus
  newFactAfterJudgment : FactStatus
  refiling : FactStatus

@[legal_model] def withdrawal : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 214, "1"⟩,
       "原告撤诉或者人民法院按撤诉处理后，原告以同一诉讼请求再次起诉的，人民法院应予受理。"⟩
     methods := [.literal]
     conclusion := "撤诉后同请求再诉的受理规则。"
     scopeNote := "只输出第一款规则的适用；第二款及其他规则独立核查，不代表最终受理。"
     externalFacts := ["已完成撤诉处理、同一原告和同一请求。"] },
   fun f => (f.withdrawn.or f.treatedWithdrawn).and (f.refilingByPlaintiff.and f.sameRequest)⟩

@[legal_model] def divorceLimit : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 214, "2"⟩,
       "原告撤诉或者按撤诉处理的离婚案件，没有新情况、新理由，六个月内又起诉的，比照民事诉讼法第一百二十七条第七项的规定不予受理。"⟩
     methods := [.literal]
     conclusion := "符合各条件时比照不予受理。"
     scopeNote := "新情况或新理由、期外仅排除本限制；六个月的起算及计算外部核定。"
     externalFacts := ["撤诉结果、离婚案件、六个月内、再诉、新情况和新理由。"] },
   fun f => (f.withdrawn.or f.treatedWithdrawn).and (f.refilingByPlaintiff.and
     (f.divorce.and (f.withinSixMonths.and (f.newCircumstances.not.and f.newReasons.not))))⟩

/-- 日期、起算方式、节假日处理及末日是否计入均须经外部核定；无效日期或缺日历数据保持待核。 -/
@[legal_model] def divorceLimitByDate : LegalModel
    (Facts → TimePeriod.Ymd → TimePeriod.Ymd → TimePeriod.StartRule →
      TimePeriod.HolidayPolicy → TimePeriod.DaySchedule → Bool → FactStatus) :=
  ⟨{ source := divorceLimit.reading.source
     methods := [.literal, .systematic]
     conclusion := "按外部核定的期间算法计算六个月并应用离婚限制。"
     scopeNote := "起算日期、起算规则、节假日顺延及末日是否计入由外部核定；计算不确定时待核。"
     externalFacts := ["起算日、再诉日、计期规则和节假日日历。"] },
   fun f start filing rule holiday schedule includeEnd =>
     let within := if !start.valid || !filing.valid || !start.le filing then .undetermined
       else match TimePeriod.computePeriodEnd start (.months 6) rule holiday schedule with
         | .unknown _ => .undetermined
         | .determined deadline =>
           if filing.lt deadline || (includeEnd && filing == deadline) then .established else .negated
     divorceLimit.expected { f with withinSixMonths := within }⟩

@[legal_model] def duplicate : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 247, "1"⟩,
       "当事人就已经提起诉讼的事项在诉讼过程中或者裁判生效后再次起诉，同时符合下列条件的，构成重复起诉：\n(一)后诉与前诉的当事人相同；\n(二)后诉与前诉的诉讼标的相同；\n(三)后诉与前诉的诉讼请求相同，或者后诉的诉讼请求实质上否定前诉裁判结果。"⟩
     methods := [.literal]
     conclusion := "诉讼过程或裁判生效后，同事项再次起诉并同时符合三条件构成重复起诉。"
     scopeNote := "不预设撤诉裁定是否属于本条裁判；同一及实质否定须独立认定。"
     externalFacts := ["同事项、前诉状态、当事人、标的、请求和实质否定。"] },
   fun f => f.refiling.and (f.sameMatter.and ((f.priorPending.or f.priorJudgmentEffective).and
     (f.sameParties.and (f.sameSubject.and (f.sameRequest.or f.substantiallyNegates)))))⟩

@[legal_model] def duplicateDisposition : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 247, "2"⟩,
       "当事人重复起诉的，裁定不予受理；已经受理的，裁定驳回起诉，但法律、司法解释另有规定的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨duplicate.reading.source, .relatedProvision, "第一款构成要件。"⟩]
     conclusion := "重复起诉在受理前裁定不予受理，受理后裁定驳回起诉；另有规定除外。"
     scopeNote := "另有规定是否适用须外部核定，待核不作不存在。"
     externalFacts := ["第一款要件、受理阶段和其他规定。"] },
   fun f => let trigger := (duplicate.expected f).and f.otherProvision.not
     (trigger.and f.accepted.not, trigger.and f.accepted)⟩

@[legal_model] def newFact : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 248, "1"⟩,
       "裁判发生法律效力后，发生新的事实，当事人再次提起诉讼的，人民法院应当依法受理。"⟩
     methods := [.literal]
     conclusion := "生效裁判后发生新事实再次起诉应依法受理。"
     scopeNote := "本条新事实与第214条新情况、新理由独立核定；依法受理并非免除其他规定。"
     externalFacts := ["裁判生效、其后新事实及再次起诉。"] },
   fun f => f.priorJudgmentEffective.and (f.newFactAfterJudgment.and f.refiling)⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × (FactStatus × FactStatus)) × FactStatus) :=
  ⟨{ source := withdrawal.reading.source
     supporting := [⟨divorceLimit.reading.source, .relatedProvision, "离婚限制。"⟩,
       ⟨duplicate.reading.source, .relatedProvision, "重复起诉构成。"⟩,
       ⟨duplicateDisposition.reading.source, .relatedProvision, "程序效果与但书。"⟩,
       ⟨newFact.reading.source, .relatedProvision, "裁判后新事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "并列输出各规则，保留冲突与事实待核，不预断最终处理。"
     scopeNote := "不以撤诉推断第247条前诉状态；各条竞合由外部依法核对。"
     externalFacts := ["各条事实分别核定，另有规定和跨时适用须核查。"] },
   fun f => ((withdrawal.expected f, divorceLimit.expected f),
     (duplicate.expected f, duplicateDisposition.expected f), newFact.expected f)⟩

theorem combined_components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔
      (f.withdrawn = .established ∨ f.treatedWithdrawn = .established) ∧ f.refilingByPlaintiff = .established ∧ f.sameRequest = .established) ∧
    ((combined.expected f).1.2 = .established ↔
      (f.withdrawn = .established ∨ f.treatedWithdrawn = .established) ∧ f.refilingByPlaintiff = .established ∧ f.divorce = .established ∧
      f.withinSixMonths = .established ∧ f.newCircumstances = .negated ∧ f.newReasons = .negated) ∧
    ((combined.expected f).2.1.1 = .established ↔
      f.refiling = .established ∧ f.sameMatter = .established ∧ (f.priorPending = .established ∨ f.priorJudgmentEffective = .established) ∧
      f.sameParties = .established ∧ f.sameSubject = .established ∧ (f.sameRequest = .established ∨ f.substantiallyNegates = .established)) ∧
    ((combined.expected f).2.1.2.1 = .established ↔
      f.refiling = .established ∧ f.sameMatter = .established ∧ (f.priorPending = .established ∨ f.priorJudgmentEffective = .established) ∧
      f.sameParties = .established ∧ f.sameSubject = .established ∧ (f.sameRequest = .established ∨ f.substantiallyNegates = .established) ∧
      f.otherProvision = .negated ∧ f.accepted = .negated) ∧
    ((combined.expected f).2.1.2.2 = .established ↔
      f.refiling = .established ∧ f.sameMatter = .established ∧ (f.priorPending = .established ∨ f.priorJudgmentEffective = .established) ∧
      f.sameParties = .established ∧ f.sameSubject = .established ∧ (f.sameRequest = .established ∨ f.substantiallyNegates = .established) ∧
      f.otherProvision = .negated ∧ f.accepted = .established) ∧
    ((combined.expected f).2.2 = .established ↔
      f.priorJudgmentEffective = .established ∧ f.newFactAfterJudgment = .established ∧ f.refiling = .established) := by
  simp only [combined, withdrawal, divorceLimit, duplicate, duplicateDisposition, newFact,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_pending (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1.1 = .undetermined ↔ (combined.expected f).2.1.1 ≠ .established ∧ (combined.expected f).2.1.1 ≠ .negated) ∧
    ((combined.expected f).2.1.2.1 = .undetermined ↔ (combined.expected f).2.1.2.1 ≠ .established ∧ (combined.expected f).2.1.2.1 ≠ .negated) ∧
    ((combined.expected f).2.1.2.2 = .undetermined ↔ (combined.expected f).2.1.2.2 ≠ .established ∧ (combined.expected f).2.1.2.2 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _, status _⟩

theorem negated_components (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔
      (f.withdrawn = .negated ∧ f.treatedWithdrawn = .negated) ∨ f.refilingByPlaintiff = .negated ∨ f.sameRequest = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔
      (f.withdrawn = .negated ∧ f.treatedWithdrawn = .negated) ∨ f.refilingByPlaintiff = .negated ∨ f.divorce = .negated ∨
      f.withinSixMonths = .negated ∨ f.newCircumstances = .established ∨ f.newReasons = .established) ∧
    ((combined.expected f).2.1.1 = .negated ↔
      f.refiling = .negated ∨ f.sameMatter = .negated ∨ (f.priorPending = .negated ∧ f.priorJudgmentEffective = .negated) ∨
      f.sameParties = .negated ∨ f.sameSubject = .negated ∨ (f.sameRequest = .negated ∧ f.substantiallyNegates = .negated)) ∧
    ((combined.expected f).2.1.2.1 = .negated ↔
      f.refiling = .negated ∨ f.sameMatter = .negated ∨ (f.priorPending = .negated ∧ f.priorJudgmentEffective = .negated) ∨
      f.sameParties = .negated ∨ f.sameSubject = .negated ∨ (f.sameRequest = .negated ∧ f.substantiallyNegates = .negated) ∨
      f.otherProvision = .established ∨ f.accepted = .established) ∧
    ((combined.expected f).2.1.2.2 = .negated ↔
      f.refiling = .negated ∨ f.sameMatter = .negated ∨ (f.priorPending = .negated ∧ f.priorJudgmentEffective = .negated) ∨
      f.sameParties = .negated ∨ f.sameSubject = .negated ∨ (f.sameRequest = .negated ∧ f.substantiallyNegates = .negated) ∨
      f.otherProvision = .established ∨ f.accepted = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔
      f.priorJudgmentEffective = .negated ∨ f.newFactAfterJudgment = .negated ∨ f.refiling = .negated) := by
  simp only [combined, withdrawal, divorceLimit, duplicate, duplicateDisposition, newFact,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

theorem withdrawal_source_exact :
    withdrawal.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    withdrawal.reading.source.provision.edition = "2022-04-10" ∧
    withdrawal.reading.source.provision.article = .ordinary 214 ∧
    withdrawal.reading.source.provision.paragraph = "1" ∧
    withdrawal.reading.source.quotation = "原告撤诉或者人民法院按撤诉处理后，原告以同一诉讼请求再次起诉的，人民法院应予受理。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem divorceLimit_source_exact :
    divorceLimit.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    divorceLimit.reading.source.provision.edition = "2022-04-10" ∧
    divorceLimit.reading.source.provision.article = .ordinary 214 ∧
    divorceLimit.reading.source.provision.paragraph = "2" ∧
    divorceLimit.reading.source.quotation = "原告撤诉或者按撤诉处理的离婚案件，没有新情况、新理由，六个月内又起诉的，比照民事诉讼法第一百二十七条第七项的规定不予受理。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem duplicate_source_exact :
    duplicate.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    duplicate.reading.source.provision.edition = "2022-04-10" ∧
    duplicate.reading.source.provision.article = .ordinary 247 ∧
    duplicate.reading.source.provision.paragraph = "1" ∧
    duplicate.reading.source.quotation = "当事人就已经提起诉讼的事项在诉讼过程中或者裁判生效后再次起诉，同时符合下列条件的，构成重复起诉：\n(一)后诉与前诉的当事人相同；\n(二)后诉与前诉的诉讼标的相同；\n(三)后诉与前诉的诉讼请求相同，或者后诉的诉讼请求实质上否定前诉裁判结果。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem duplicateDisposition_source_exact :
    duplicateDisposition.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    duplicateDisposition.reading.source.provision.edition = "2022-04-10" ∧
    duplicateDisposition.reading.source.provision.article = .ordinary 247 ∧
    duplicateDisposition.reading.source.provision.paragraph = "2" ∧
    duplicateDisposition.reading.source.quotation = "当事人重复起诉的，裁定不予受理；已经受理的，裁定驳回起诉，但法律、司法解释另有规定的除外。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem newFact_source_exact :
    newFact.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    newFact.reading.source.provision.edition = "2022-04-10" ∧
    newFact.reading.source.provision.article = .ordinary 248 ∧
    newFact.reading.source.provision.paragraph = "1" ∧
    newFact.reading.source.quotation = "裁判发生法律效力后，发生新的事实，当事人再次提起诉讼的，人民法院应当依法受理。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem supporting_order :
    combined.reading.source = withdrawal.reading.source ∧
    combined.reading.supporting.map (·.source) =
      [divorceLimit.reading.source, duplicate.reading.source,
       duplicateDisposition.reading.source, newFact.reading.source] := by
  exact ⟨rfl, rfl⟩

theorem new_reason_excludes_limit (f : Facts) (h : f.newReasons = .established) :
    divorceLimit.expected f = .negated := by
  simp [divorceLimit, h, FactStatus.not, FactStatus.and_negated]

theorem different_parties_exclude_duplicate (f : Facts) (h : f.sameParties = .negated) :
    duplicate.expected f = .negated := by
  simp [duplicate, h, FactStatus.negated_and, FactStatus.and_negated]

theorem pending_other_rule (f : Facts) (h : duplicate.expected f = .established)
    (u : f.otherProvision = .undetermined) :
    (duplicateDisposition.expected f).1 ≠ .established ∧
    (duplicateDisposition.expected f).2 ≠ .established := by
  simp only [duplicateDisposition, h, u, FactStatus.not, FactStatus.established_and]
  exact ⟨(FactStatus.and_undetermined_not_established _).2,
    (FactStatus.and_undetermined_not_established _).2⟩

theorem withdrawal_mismatch :
    withdrawal.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    withdrawal.reading.source.provision.article ≠ .ordinary 213 ∧
    withdrawal.reading.source.provision.article ≠ .ordinary 215 ∧
    withdrawal.reading.source.provision.paragraph ≠ "2" ∧
    withdrawal.reading.source.provision.edition ≠ "2015-02-04" := by decide

theorem divorceLimit_mismatch :
    divorceLimit.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    divorceLimit.reading.source.provision.article ≠ .ordinary 213 ∧
    divorceLimit.reading.source.provision.article ≠ .ordinary 215 ∧
    divorceLimit.reading.source.provision.paragraph ≠ "1" ∧
    divorceLimit.reading.source.provision.edition ≠ "2015-02-04" := by decide

theorem duplicate_mismatch :
    duplicate.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    duplicate.reading.source.provision.article ≠ .ordinary 246 ∧
    duplicate.reading.source.provision.article ≠ .ordinary 248 ∧
    duplicate.reading.source.provision.paragraph ≠ "2" ∧
    duplicate.reading.source.provision.edition ≠ "2015-02-04" := by decide

theorem duplicateDisposition_mismatch :
    duplicateDisposition.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    duplicateDisposition.reading.source.provision.article ≠ .ordinary 246 ∧
    duplicateDisposition.reading.source.provision.article ≠ .ordinary 248 ∧
    duplicateDisposition.reading.source.provision.paragraph ≠ "1" ∧
    duplicateDisposition.reading.source.provision.edition ≠ "2015-02-04" := by decide

theorem newFact_mismatch :
    newFact.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    newFact.reading.source.provision.article ≠ .ordinary 247 ∧
    newFact.reading.source.provision.article ≠ .ordinary 249 ∧
    newFact.reading.source.provision.paragraph ≠ "2" ∧
    newFact.reading.source.provision.edition ≠ "2015-02-04" := by decide

example : withdrawal.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .established := by decide

example : withdrawal.expected ({ withdrawn := .negated, treatedWithdrawn := .established, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .established := by decide

example : divorceLimit.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .established := by decide

example : divorceLimit.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .established, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .negated := by decide

example : divorceLimit.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .undetermined, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .undetermined := by decide

example : duplicate.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .negated, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .negated := by decide

example : duplicate.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .negated, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .established, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = .established := by decide

example : newFact.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .established, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .established, refiling := .established } : Facts) = .established := by decide

example : newFact.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .established, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .undetermined, refiling := .established } : Facts) = .undetermined := by decide

example : duplicateDisposition.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = (.established, .negated) := by decide

example : duplicateDisposition.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .established, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = (.negated, .established) := by decide

example : duplicateDisposition.expected ({ withdrawn := .established, treatedWithdrawn := .negated, refilingByPlaintiff := .established, sameRequest := .established, divorce := .established, withinSixMonths := .established, newCircumstances := .negated, newReasons := .negated, sameMatter := .established, priorPending := .established, priorJudgmentEffective := .negated, sameParties := .established, sameSubject := .established, substantiallyNegates := .negated, accepted := .undetermined, otherProvision := .negated, newFactAfterJudgment := .negated, refiling := .established } : Facts) = (.undetermined, .undetermined) := by decide

/-- 第214条内部的优先关系，只排除第二款限制，不代替其他法源审查。 -/
@[legal_model] def withdrawalAfterDivorceLimit : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 214, "0"⟩,
       "原告撤诉或者人民法院按撤诉处理后，原告以同一诉讼请求再次起诉的，人民法院应予受理。\n原告撤诉或者按撤诉处理的离婚案件，没有新情况、新理由，六个月内又起诉的，比照民事诉讼法第一百二十七条第七项的规定不予受理。"⟩
     supporting := [⟨withdrawal.reading.source, .relatedProvision, "第一款受理规则。"⟩, ⟨divorceLimit.reading.source, .relatedProvision, "第二款离婚限制优先。"⟩]
     methods := [.systematic]
     conclusion := "第一款要件成立且第二款限制不成立时，第一款规则不受该限制阻却。"
     scopeNote := "这项演绎不判断其他受理条件，也不将第247条但书及新事实自动等同于第二款限制。"
     externalFacts := ["第一款和第二款各项事实及版本适用。"] },
   fun f => (withdrawal.expected f).and (divorceLimit.expected f).not⟩

theorem withdrawalAfterDivorceLimit_source_exact :
    withdrawalAfterDivorceLimit.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    withdrawalAfterDivorceLimit.reading.source.provision.edition = "2022-04-10" ∧
    withdrawalAfterDivorceLimit.reading.source.provision.article = .ordinary 214 ∧
    withdrawalAfterDivorceLimit.reading.source.provision.paragraph = "0" ∧
    withdrawalAfterDivorceLimit.reading.source.quotation =
      "原告撤诉或者人民法院按撤诉处理后，原告以同一诉讼请求再次起诉的，人民法院应予受理。\n原告撤诉或者按撤诉处理的离婚案件，没有新情况、新理由，六个月内又起诉的，比照民事诉讼法第一百二十七条第七项的规定不予受理。" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 将日历计算结果用于两款衔接；日期规则仍须外部确定。 -/
@[legal_model] def withdrawalAfterDivorceLimitByDate : LegalModel
    (Facts → TimePeriod.Ymd → TimePeriod.Ymd → TimePeriod.StartRule →
      TimePeriod.HolidayPolicy → TimePeriod.DaySchedule → Bool → FactStatus) :=
  ⟨{ source := withdrawalAfterDivorceLimit.reading.source
     supporting := [⟨withdrawal.reading.source, .relatedProvision, "第一款受理规则。"⟩,
       ⟨divorceLimit.reading.source, .relatedProvision, "第二款离婚限制。"⟩]
     methods := [.systematic]
     conclusion := "按核定的日期规则计算六个月后，判断第一款是否被第二款限制阻却。"
     scopeNote := "其他受理条件与期间规则均须外部核查。"
     externalFacts := ["日期、计期规则、节假日日历及各款事实。"] },
   fun f start filing rule holiday schedule includeEnd =>
     (withdrawal.expected f).and
       (divorceLimitByDate.expected f start filing rule holiday schedule includeEnd).not⟩

@[legal_model] def joined : LegalModel (Facts → ((FactStatus × FactStatus) × (FactStatus × (FactStatus × FactStatus)) × FactStatus) × FactStatus) :=
  ⟨{ source := withdrawal.reading.source
     supporting := [⟨divorceLimit.reading.source, .relatedProvision, "离婚限制及其优先关系。"⟩,
       ⟨duplicate.reading.source, .relatedProvision, "重复起诉构成。"⟩,
       ⟨duplicateDisposition.reading.source, .relatedProvision, "受理阶段和但书。"⟩,
       ⟨newFact.reading.source, .relatedProvision, "生效裁判后的新事实。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依次输出第一款、离婚限制、重复构成、受理前后处理、新事实及排除离婚限制后的第一款。"
     scopeNote := "排除离婚限制不意味着排除其他规定；本组合不自行裁决各条冲突。"
     externalFacts := ["各输入独立核定；同一事件各输入之间的一致性由外部审核。"] },
   fun f => (combined.expected f, withdrawalAfterDivorceLimit.expected f)⟩

theorem joined_components (f : Facts) :
    (joined.expected f).1 = combined.expected f ∧
    ((joined.expected f).2 = .established ↔
      (withdrawal.expected f = .established ∧ divorceLimit.expected f = .negated)) ∧
    ((joined.expected f).2 = .negated ↔
      (withdrawal.expected f = .negated ∨ divorceLimit.expected f = .established)) ∧
    ((joined.expected f).2 = .undetermined ↔
      (joined.expected f).2 ≠ .established ∧ (joined.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  refine ⟨rfl, ?_, ?_, status _⟩
  · simp [joined, withdrawalAfterDivorceLimit, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  · simp [joined, withdrawalAfterDivorceLimit, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem joined_sources :
    joined.reading.source = withdrawal.reading.source ∧
    joined.reading.supporting.map (·.source) =
      [divorceLimit.reading.source, duplicate.reading.source,
       duplicateDisposition.reading.source, newFact.reading.source] := by exact ⟨rfl, rfl⟩

/-- 日历入口在有效日期上将计算所得状态送入既有规则，末日口径由调用者确定。 -/
example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 7, 30⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .established } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 7, 31⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .established } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 7, 31⟩
      .excludeStartDay .noRollover (fun _ => .unknown) false =
    divorceLimit.expected { f with withinSixMonths := .negated } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 8, 1⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .negated } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 13, 1⟩ ⟨2024, 8, 1⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .undetermined } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 7, 31⟩
      .excludeStartDay .rolloverToNextWorkday (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .undetermined } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2024, 1, 31⟩ ⟨2024, 1, 30⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .undetermined } := by rfl

example (f : Facts) :
    divorceLimitByDate.expected f ⟨2023, 8, 31⟩ ⟨2024, 2, 29⟩
      .excludeStartDay .noRollover (fun _ => .unknown) true =
    divorceLimit.expected { f with withinSixMonths := .established } := by rfl

/-- 对全部事实和日历输入刻画日期入口。 -/
theorem divorceLimitByDate_full (f : Facts) (start filing : TimePeriod.Ymd)
    (rule : TimePeriod.StartRule) (holiday : TimePeriod.HolidayPolicy)
    (schedule : TimePeriod.DaySchedule) (includeEnd : Bool) :
    divorceLimitByDate.expected f start filing rule holiday schedule includeEnd =
      (f.withdrawn.or f.treatedWithdrawn).and (f.refilingByPlaintiff.and
        (f.divorce.and ((if start.valid then if filing.valid then if start.le filing then
          match TimePeriod.computePeriodEnd start (.months 6) rule holiday schedule with
          | .unknown _ => FactStatus.undetermined
          | .determined deadline =>
            if filing.lt deadline || (includeEnd && filing == deadline) then FactStatus.established else FactStatus.negated
          else FactStatus.undetermined else FactStatus.undetermined else FactStatus.undetermined).and
          (f.newCircumstances.not.and f.newReasons.not)))) := by
  cases hs : start.valid <;> cases hf : filing.valid <;> cases hl : start.le filing <;>
    simp [divorceLimitByDate, divorceLimit, hs, hf, hl]

theorem date_sources_exact :
    divorceLimitByDate.reading.source = divorceLimit.reading.source ∧
    withdrawalAfterDivorceLimitByDate.reading.source = withdrawalAfterDivorceLimit.reading.source ∧
    withdrawalAfterDivorceLimitByDate.reading.supporting.map (·.source) =
      [withdrawal.reading.source, divorceLimit.reading.source] := by
  exact ⟨rfl, rfl, rfl⟩

theorem date_joined_full (f : Facts) (start filing : TimePeriod.Ymd)
    (rule : TimePeriod.StartRule) (holiday : TimePeriod.HolidayPolicy)
    (schedule : TimePeriod.DaySchedule) (includeEnd : Bool) :
    withdrawalAfterDivorceLimitByDate.expected f start filing rule holiday schedule includeEnd =
      ((f.withdrawn.or f.treatedWithdrawn).and (f.refilingByPlaintiff.and f.sameRequest)).and
        (divorceLimitByDate.expected f start filing rule holiday schedule includeEnd).not := by
  rfl

/-- 非法再诉日不能被当作期外；其他限制事实充分时结果确为待核。 -/
theorem invalid_filing_reachable :
    divorceLimitByDate.expected
      ({ withdrawn := .established, treatedWithdrawn := .negated,
         refilingByPlaintiff := .established, sameRequest := .established,
         divorce := .established, withinSixMonths := .established,
         newCircumstances := .negated, newReasons := .negated,
         sameMatter := .negated, priorPending := .negated, priorJudgmentEffective := .negated,
         sameParties := .negated, sameSubject := .negated, substantiallyNegates := .negated,
         accepted := .negated, otherProvision := .negated, newFactAfterJudgment := .negated,
         refiling := .established } : Facts)
      ⟨2024, 1, 1⟩ ⟨2024, 13, 1⟩ .excludeStartDay .noRollover
      (fun _ => .unknown) true = .undetermined := by rfl

end CnLaw.Semantics.WithdrawalRefiling
