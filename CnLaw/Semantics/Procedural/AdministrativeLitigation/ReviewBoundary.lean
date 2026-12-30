import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.AdministrativeLitigation.ReviewBoundary
open CnLaw CnLaw.Organization
@[legal_model] structure Facts where
  guidance : FactStatus
  petitionRepeat : FactStatus
  externalEffect : FactStatus
  preparation : FactStatus
  supervision : FactStatus
  impact : FactStatus
  repeatTreatment : FactStatus
  notice : FactStatus
  process : FactStatus
  rights : FactStatus
  suit : FactStatus
  hierarchy : FactStatus
  instruction : FactStatus
  ruling : FactStatus
@[legal_model] structure Signals where
  guidance : FactStatus
  petitionRepeat : FactStatus
  external : FactStatus
  preparation : FactStatus
  supervision : FactStatus
  noImpact : FactStatus
  opinion10 : FactStatus
  opinion12 : FactStatus
  advice : FactStatus
@[legal_model] def boundary : LegalModel (Facts → Signals) :=
  ⟨{ source := { provision := ⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2"⟩
                 quotation := "下列行为不属于人民法院行政诉讼的受案范围：" }
     methods := [.literal]
     conclusion := "分别输出解释各项与意见第十、十二条的条件信号。"
     scopeNote := "摘列六项；两文件的衔接与其他立案条件须另行判断。"
     supporting := [
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.3"⟩, "（三）行政指导行为；"⟩, .relatedProvision, "第一条第二款第3项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.4"⟩, "（四）驳回当事人对行政行为提起申诉的重复处理行为；"⟩, .relatedProvision, "第一条第二款第4项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.5"⟩, "（五）行政机关作出的不产生外部法律效力的行为；"⟩, .relatedProvision, "第一条第二款第5项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.6"⟩, "(六)行政机关为作出行政行为而实施的准备、论证、研究、层报、咨询等过程性行为；"⟩, .relatedProvision, "第一条第二款第6项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.8"⟩, "（八）上级行政机关基于内部层级监督关系对下级行政机关作出的听取报告、执法检查、督促履责等行为；"⟩, .relatedProvision, "第一条第二款第8项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.10"⟩, "（十）对公民、法人或者其他组织权利义务不产生实际影响的行为。"⟩, .relatedProvision, "第一条第二款第10项。"⟩,
       ⟨⟨⟨.pending "admin-litigation-rights-opinion-2017" "最高人民法院关于进一步保护和规范当事人依法行使行政诉权的若干意见", "2017-08-31", .ordinary 10, "1"⟩,
       "当事人针对行政机关未设定其权利义务的重复处理行为、说明性告知行为及过程性行为提起诉讼的，人民法院依法不予立案，并向当事人做好释明工作，避免给当事人造成不必要的诉累。"⟩, .relatedProvision, "第十条第二句。"⟩,
       ⟨⟨⟨.pending "admin-litigation-rights-opinion-2017" "最高人民法院关于进一步保护和规范当事人依法行使行政诉权的若干意见", "2017-08-31", .ordinary 12, "1"⟩,
       "当事人因请求上级行政机关监督和纠正下级行政机关的行政行为，不服上级行政机关作出的处理、答复或者未作处理等层级监督行为提起诉讼，或者不服上级行政机关对下级行政机关作出的通知、命令、答复、回函等内部指示行为提起诉讼的，人民法院在裁定不予立案的同时，可以告知当事人可以依法直接对下级行政机关的行政行为提起诉讼。上述行为如果设定了当事人的权利义务或者对当事人权利义务产生了实际影响，人民法院应当予以立案。"⟩, .relatedProvision, "不予立案裁定另行认定。"⟩]
     externalFacts := ["行为实质、主体、权利义务、实际影响、起诉和不予立案裁定。"] },
   fun f => ⟨f.guidance, f.petitionRepeat, f.externalEffect.not, f.preparation, f.supervision, f.impact.not,
     f.suit.and ((f.repeatTreatment.or (f.notice.or f.process)).and f.rights.not),
     f.suit.and ((f.hierarchy.or f.instruction).and (f.rights.or f.impact)),
     f.suit.and ((f.hierarchy.or f.instruction).and f.ruling)⟩⟩
theorem boundary_spec (f : Facts) :
    (boundary.expected f).guidance = f.guidance ∧
    (boundary.expected f).petitionRepeat = f.petitionRepeat ∧
    (boundary.expected f).external = f.externalEffect.not ∧
    (boundary.expected f).preparation = f.preparation ∧
    (boundary.expected f).supervision = f.supervision ∧
    (boundary.expected f).noImpact = f.impact.not ∧
    (boundary.expected f).opinion10 = f.suit.and ((f.repeatTreatment.or (f.notice.or f.process)).and f.rights.not) ∧
    (boundary.expected f).opinion12 = f.suit.and ((f.hierarchy.or f.instruction).and (f.rights.or f.impact)) ∧
    (boundary.expected f).advice = f.suit.and ((f.hierarchy.or f.instruction).and f.ruling) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
example (f : Facts) : (boundary.expected {f with suit := .established, hierarchy := .established, impact := .established}).opinion12 = .established := by
  cases f.instruction <;> cases f.rights <;> rfl
example (f : Facts) : (boundary.expected {f with impact := .undetermined}).noImpact = .undetermined := by rfl
example (f : Facts) : (boundary.expected {f with suit := .established, repeatTreatment := .established, rights := .negated}).opinion10 = .established := by
  cases f.notice <;> cases f.process <;> rfl
example (f : Facts) : (boundary.expected {f with suit := .established, instruction := .established, ruling := .established}).advice = .established := by
  cases f.hierarchy <;> rfl
/-- 实际影响成立足以触发该局部立案条件，未设定权利义务不消除该信号。 -/
theorem impact_independent_of_rights (f : Facts) :
    (boundary.expected {f with suit := .established, hierarchy := .established, impact := .established, rights := .negated}).opinion12 = .established := by
  cases f.instruction <;> rfl

/-- 尚未提起诉讼时，意见第十二条的立案条件信号不成立。 -/
theorem no_suit_no_opinion12 (f : Facts) :
    (boundary.expected {f with suit := .negated}).opinion12 = .negated := by
  cases f.hierarchy <;> cases f.instruction <;> cases f.rights <;> cases f.impact <;> rfl

theorem source_identity :
    boundary.reading.source.provision.law = .pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释" ∧
    boundary.reading.source.provision.edition = "2018-02-08" ∧
    boundary.reading.source.provision.article = .ordinary 1 ∧
    boundary.reading.source.provision.paragraph = "2" ∧
    boundary.reading.source.quotation = "下列行为不属于人民法院行政诉讼的受案范围：" := by decide

/-- 六项的路径和文本须按官方原文一一对应；仅证明绑定，法源真实性仍须外部核对。 -/
theorem interpretation_item_bindings :
    ((boundary.reading.supporting.take 6).map (fun x =>
      (x.source.provision.paragraph, x.source.quotation))) =
    [("2.3", "（三）行政指导行为；"),
     ("2.4", "（四）驳回当事人对行政行为提起申诉的重复处理行为；"),
     ("2.5", "（五）行政机关作出的不产生外部法律效力的行为；"),
     ("2.6", "(六)行政机关为作出行政行为而实施的准备、论证、研究、层报、咨询等过程性行为；"),
     ("2.8", "（八）上级行政机关基于内部层级监督关系对下级行政机关作出的听取报告、执法检查、督促履责等行为；"),
     ("2.10", "（十）对公民、法人或者其他组织权利义务不产生实际影响的行为。")] := by rfl

/-- 各关联引文的法律、版本、条款路径和原文逐项绑定；真实性须另据官方文本核验。 -/
theorem supporting_source_bindings :
    (boundary.reading.supporting.map (fun x =>
      (x.source.provision.law, x.source.provision.edition, x.source.provision.article,
       x.source.provision.paragraph, x.source.quotation))) =
    [(.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.3", "（三）行政指导行为；"),
     (.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.4", "（四）驳回当事人对行政行为提起申诉的重复处理行为；"),
     (.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.5", "（五）行政机关作出的不产生外部法律效力的行为；"),
     (.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.6", "(六)行政机关为作出行政行为而实施的准备、论证、研究、层报、咨询等过程性行为；"),
     (.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.8", "（八）上级行政机关基于内部层级监督关系对下级行政机关作出的听取报告、执法检查、督促履责等行为；"),
     (.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 1, "2.10", "（十）对公民、法人或者其他组织权利义务不产生实际影响的行为。"),
     (.pending "admin-litigation-rights-opinion-2017" "最高人民法院关于进一步保护和规范当事人依法行使行政诉权的若干意见", "2017-08-31", .ordinary 10, "1", "当事人针对行政机关未设定其权利义务的重复处理行为、说明性告知行为及过程性行为提起诉讼的，人民法院依法不予立案，并向当事人做好释明工作，避免给当事人造成不必要的诉累。"),
     (.pending "admin-litigation-rights-opinion-2017" "最高人民法院关于进一步保护和规范当事人依法行使行政诉权的若干意见", "2017-08-31", .ordinary 12, "1", "当事人因请求上级行政机关监督和纠正下级行政机关的行政行为，不服上级行政机关作出的处理、答复或者未作处理等层级监督行为提起诉讼，或者不服上级行政机关对下级行政机关作出的通知、命令、答复、回函等内部指示行为提起诉讼的，人民法院在裁定不予立案的同时，可以告知当事人可以依法直接对下级行政机关的行政行为提起诉讼。上述行为如果设定了当事人的权利义务或者对当事人权利义务产生了实际影响，人民法院应当予以立案。")] := by rfl

end CnLaw.Semantics.AdministrativeLitigation.ReviewBoundary
