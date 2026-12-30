import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2021〕1号：刑事证人出庭与证言。非定量专题。 -/
namespace CnLaw.Semantics.CriminalProcedure.WitnessAppearance
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  /-- 公诉人、当事人或者辩护人、诉讼代理人对该证人证言有异议。 -/
  objection : FactStatus
  significant : FactStatus
  necessary : FactStatus
  officialPurpose : FactStatus
  /-- 庭审期间身患严重疾病；既往疾病不单独构成本事实。 -/
  seriousIllness : FactStatus
  /-- 庭审期间行动极为不便。 -/
  extremeMobilityDifficulty : FactStatus
  remoteResidence : FactStatus
  extremeTransportDifficulty : FactStatus
  abroad : FactStatus
  cannotReturnSoon : FactStatus
  otherObjectiveCause : FactStatus
  cannotAttend : FactStatus
  inCourtStatement : FactStatus
  crossExamined : FactStatus
  verifiedTrue : FactStatus
  contradiction : FactStatus
  reasonableExplanation : FactStatus
  otherCorroboration : FactStatus
  priorCorroboration : FactStatus
  notified : FactStatus
  noJustification : FactStatus
  refusedAttendance : FactStatus
  refusedTestimonyAfterAttendance : FactStatus
  truthCannotBeConfirmed : FactStatus

@[legal_model] def notice : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 249, "1"⟩
                 quotation := "公诉人、当事人或者辩护人、诉讼代理人对证人证言有异议，且该证人证言对定罪量刑有重大影响，或者对鉴定意见有异议，人民法院认为证人、鉴定人有必要出庭作证的，应当通知证人、鉴定人出庭。" }
     methods := [.literal]
     conclusion := "仅证人分支；否定仅表示此通知路径未触发。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["objection 指公诉人、当事人或者辩护人、诉讼代理人对该证人证言有异议；其他人异议不能单独使其成立。各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => f.objection.and (f.significant.and f.necessary)⟩

@[legal_model] def official : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 251, "1"⟩
                 quotation := "为查明案件事实、调查核实证据，人民法院可以依职权通知证人、鉴定人、有专门知识的人、调查人员、侦查人员或者其他人员出庭。" }
     methods := [.literal]
     conclusion := "法定目的由外部认定；可以依职权通知，不代表已通知。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => f.officialPurpose⟩

@[legal_model] def absence : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 253, "1"⟩
                 quotation := "证人具有下列情形之一，无法出庭作证的，人民法院可以准许其不出庭：\n（一）庭审期间身患严重疾病或者行动极为不便的；\n（二）居所远离开庭地点且交通极为不便的；\n（三）身处国外短期无法回国的；\n（四）有其他客观原因，确实无法出庭的。" }
     methods := [.literal]
     conclusion := "其他原因须为确实无法出庭的客观原因；只是法院可准许的路径。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["seriousIllness 和 extremeMobilityDifficulty 分别指庭审期间身患严重疾病和庭审期间行动极为不便；既往状态不能单独使其成立。各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => f.cannotAttend.and ((f.seriousIllness.or f.extremeMobilityDifficulty).or ((f.remoteResidence.and f.extremeTransportDifficulty).or ((f.abroad.and f.cannotReturnSoon).or f.otherObjectiveCause)))⟩

@[legal_model] def video : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 253, "2"⟩
                 quotation := "具有前款规定情形的，可以通过视频等方式作证。" }
     methods := [.literal]
     supporting := [{ source := absence.reading.source, role := .relatedProvision, scopeNote := "前款规定的情形。" }]
     conclusion := "承接第253条第一款的情形，不推定已经采用视频等方式或法院许可决定。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => absence.expected f⟩

@[legal_model] def verified : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 91, "1"⟩
                 quotation := "证人当庭作出的证言，经控辩双方质证、法庭查证属实的，应当作为定案的根据。" }
     methods := [.literal]
     conclusion := "仅表示本款肯定路径，不排除其他规则。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => f.inCourtStatement.and (f.crossExamined.and f.verifiedTrue)⟩

@[legal_model] def conflict : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 91, "2"⟩
                 quotation := "证人当庭作出的证言与其庭前证言矛盾，证人能够作出合理解释，并有其他证据印证的，应当采信其庭审证言；不能作出合理解释，而其庭前证言有其他证据印证的，可以采信其庭前证言。" }
     methods := [.literal]
     conclusion := "第一分句印证对象不作额外指定；第二分句须为庭前证言印证。可以不等于实际采纳。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => (f.contradiction.and (f.reasonableExplanation.and f.otherCorroboration), f.contradiction.and (f.reasonableExplanation.not.and f.priorCorroboration))⟩

@[legal_model] def exclude : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 91, "3"⟩
                 quotation := "经人民法院通知，证人没有正当理由拒绝出庭或者出庭后拒绝作证，法庭对其证言的真实性无法确认的，该证人证言不得作为定案的根据。" }
     methods := [.literal]
     conclusion := "无法确认是已审查的判断，尚未调查应输入未定；不触发不意味着必然可用。"
     scopeNote := "法释〔2021〕1号，2021-03-01施行；不代替事实认定和其他规则。"
     externalFacts := ["各输入由案件事实及法院判断独立认定；未知保留未定。"] },
   fun f => f.notified.and (f.noJustification.and ((f.refusedAttendance.or f.refusedTestimonyAfterAttendance).and f.truthCannotBeConfirmed))⟩

/-- 各项并列；不预设同一证言的不同法条结论之间存在先后。 -/
@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := notice.reading.source
     methods := [.literal]
     conclusion := "分别给出通知、依职权通知、准许不出庭、视频、当庭证言、矛盾两路及排除路径。"
     scopeNote := "各结果只说明本条路径，裁量、事实认定和规则冲突须另行处理。"
     supporting := [
       { source := official.reading.source, role := .relatedProvision, scopeNote := "依职权通知。" },
       { source := absence.reading.source, role := .relatedProvision, scopeNote := "不出庭。" },
       { source := video.reading.source, role := .relatedProvision, scopeNote := "视频等方式。" },
       { source := verified.reading.source, role := .relatedProvision, scopeNote := "查实。" },
       { source := conflict.reading.source, role := .relatedProvision, scopeNote := "证言矛盾。" },
       { source := exclude.reading.source, role := .relatedProvision, scopeNote := "不得作为定案根据。" }]
     externalFacts := ["事实、法庭判断与法院裁量均由外部认定。"] },
   fun f => (notice.expected f, official.expected f, absence.expected f, video.expected f,
     verified.expected f, (conflict.expected f).1, (conflict.expected f).2, exclude.expected f)⟩

/-- 各种状态的完整分类；否定只针对所建路径，不是否定一切法律可能性。 -/
@[legal_auxiliary "FactStatus 的通用三态分类，与具体法律判断无关"]
theorem status_complete (x : FactStatus) :
    (x = .established ∨ x = .negated ∨ x = .undetermined) ∧
    (x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated) := by
  cases x <;> decide

theorem combined_notice_spec (f : Facts) :
    (combined.expected f).1 = f.objection.and (f.significant.and f.necessary) := by rfl

theorem combined_official_spec (f : Facts) :
    (combined.expected f).2.1 = f.officialPurpose := by rfl

theorem combined_absence_spec (f : Facts) :
    (combined.expected f).2.2.1 = f.cannotAttend.and ((f.seriousIllness.or f.extremeMobilityDifficulty).or ((f.remoteResidence.and f.extremeTransportDifficulty).or ((f.abroad.and f.cannotReturnSoon).or f.otherObjectiveCause))) := by rfl

theorem combined_video_spec (f : Facts) :
    (combined.expected f).2.2.2.1 = f.cannotAttend.and ((f.seriousIllness.or f.extremeMobilityDifficulty).or ((f.remoteResidence.and f.extremeTransportDifficulty).or ((f.abroad.and f.cannotReturnSoon).or f.otherObjectiveCause))) := by rfl

theorem combined_verified_spec (f : Facts) :
    (combined.expected f).2.2.2.2.1 = f.inCourtStatement.and (f.crossExamined.and f.verifiedTrue) := by rfl

theorem combined_trial_spec (f : Facts) :
    (combined.expected f).2.2.2.2.2.1 = f.contradiction.and (f.reasonableExplanation.and f.otherCorroboration) := by rfl

theorem combined_prior_spec (f : Facts) :
    (combined.expected f).2.2.2.2.2.2.1 = f.contradiction.and (f.reasonableExplanation.not.and f.priorCorroboration) := by rfl

theorem combined_exclude_spec (f : Facts) :
    (combined.expected f).2.2.2.2.2.2.2 = f.notified.and (f.noJustification.and ((f.refusedAttendance.or f.refusedTestimonyAfterAttendance).and f.truthCannotBeConfirmed)) := by rfl

theorem notice_established (f : Facts) :
    notice.expected f = .established ↔ f.objection = .established ∧
      f.significant = .established ∧ f.necessary = .established := by
  simp [notice, FactStatus.and_eq_established_iff]

theorem notice_negated (f : Facts) :
    notice.expected f = .negated ↔ f.objection = .negated ∨
      f.significant = .negated ∨ f.necessary = .negated := by
  simp [notice, FactStatus.and_eq_negated_iff]

theorem verified_established (f : Facts) :
    verified.expected f = .established ↔ f.inCourtStatement = .established ∧
      f.crossExamined = .established ∧ f.verifiedTrue = .established := by
  simp [verified, FactStatus.and_eq_established_iff]

theorem trial_established (f : Facts) :
    (conflict.expected f).1 = .established ↔ f.contradiction = .established ∧
      f.reasonableExplanation = .established ∧ f.otherCorroboration = .established := by
  simp [conflict, FactStatus.and_eq_established_iff]

theorem prior_established (f : Facts) :
    (conflict.expected f).2 = .established ↔ f.contradiction = .established ∧
      f.reasonableExplanation = .negated ∧ f.priorCorroboration = .established := by
  simp [conflict, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

example (f : Facts) (h : f.notified = .established) (j : f.noJustification = .established)
    (r : f.refusedAttendance = .established) (t : f.truthCannotBeConfirmed = .undetermined) :
    exclude.expected f = .undetermined := by
  simp [exclude, h, j, r, t, FactStatus.or, FactStatus.and]

example (f : Facts) (h : f.objection = .established) (i : f.significant = .established)
    (n : f.necessary = .undetermined) : notice.expected f = .undetermined := by
  simp [notice, h, i, n, FactStatus.and]

theorem notice_source_exact :
    notice.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    notice.reading.source.provision.edition = "2020-12-07" ∧
    notice.reading.source.provision.article = .ordinary 249 ∧
    notice.reading.source.provision.paragraph = "1" ∧
    notice.reading.source.quotation = "公诉人、当事人或者辩护人、诉讼代理人对证人证言有异议，且该证人证言对定罪量刑有重大影响，或者对鉴定意见有异议，人民法院认为证人、鉴定人有必要出庭作证的，应当通知证人、鉴定人出庭。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem official_source_exact :
    official.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    official.reading.source.provision.edition = "2020-12-07" ∧
    official.reading.source.provision.article = .ordinary 251 ∧
    official.reading.source.provision.paragraph = "1" ∧
    official.reading.source.quotation = "为查明案件事实、调查核实证据，人民法院可以依职权通知证人、鉴定人、有专门知识的人、调查人员、侦查人员或者其他人员出庭。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem absence_source_exact :
    absence.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    absence.reading.source.provision.edition = "2020-12-07" ∧
    absence.reading.source.provision.article = .ordinary 253 ∧
    absence.reading.source.provision.paragraph = "1" ∧
    absence.reading.source.quotation = "证人具有下列情形之一，无法出庭作证的，人民法院可以准许其不出庭：\n（一）庭审期间身患严重疾病或者行动极为不便的；\n（二）居所远离开庭地点且交通极为不便的；\n（三）身处国外短期无法回国的；\n（四）有其他客观原因，确实无法出庭的。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem video_source_exact :
    video.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    video.reading.source.provision.edition = "2020-12-07" ∧
    video.reading.source.provision.article = .ordinary 253 ∧
    video.reading.source.provision.paragraph = "2" ∧
    video.reading.source.quotation = "具有前款规定情形的，可以通过视频等方式作证。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem verified_source_exact :
    verified.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    verified.reading.source.provision.edition = "2020-12-07" ∧
    verified.reading.source.provision.article = .ordinary 91 ∧
    verified.reading.source.provision.paragraph = "1" ∧
    verified.reading.source.quotation = "证人当庭作出的证言，经控辩双方质证、法庭查证属实的，应当作为定案的根据。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem conflict_source_exact :
    conflict.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    conflict.reading.source.provision.edition = "2020-12-07" ∧
    conflict.reading.source.provision.article = .ordinary 91 ∧
    conflict.reading.source.provision.paragraph = "2" ∧
    conflict.reading.source.quotation = "证人当庭作出的证言与其庭前证言矛盾，证人能够作出合理解释，并有其他证据印证的，应当采信其庭审证言；不能作出合理解释，而其庭前证言有其他证据印证的，可以采信其庭前证言。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exclude_source_exact :
    exclude.reading.source.provision.law = .pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释" ∧
    exclude.reading.source.provision.edition = "2020-12-07" ∧
    exclude.reading.source.provision.article = .ordinary 91 ∧
    exclude.reading.source.provision.paragraph = "3" ∧
    exclude.reading.source.quotation = "经人民法院通知，证人没有正当理由拒绝出庭或者出庭后拒绝作证，法庭对其证言的真实性无法确认的，该证人证言不得作为定案的根据。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.CriminalProcedure.WitnessAppearance
