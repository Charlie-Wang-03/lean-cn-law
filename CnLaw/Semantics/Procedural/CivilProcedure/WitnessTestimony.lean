import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-! 2019年修正的民事证据规定第68、71、76、77条；2020-05-01施行。
同一证人、同一证言和时点。https://www.court.gov.cn/zixun/xiangqing/212721.html -/
namespace CnLaw.Semantics.CivilProcedure.WitnessTestimony
open CnLaw CnLaw.Organization

@[legal_model] structure AttendanceFacts where
  actual : FactStatus
  statement : FactStatus
  listedStage : FactStatus
  bothPresent : FactStatus
  agreement : FactStatus
  permission : FactStatus
  goodCause : FactStatus
  writtenOrOther : FactStatus

/-- 出庭或视为出庭、双方同意路线、证言禁令。后两项并列，不预设许可与理由的关系。 -/
@[legal_model] def attendance : LegalModel (AttendanceFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "1"⟩,
    "人民法院应当要求证人出庭作证，接受审判人员和当事人的询问。证人在审理前的准备阶段或者人民法院调查、询问等双方当事人在场时陈述证言的，视为出庭作证。"⟩
    "分别判断出庭、同意路径和禁令。" "不推断采信；许可与理由关系保留复核。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "2"⟩, "双方当事人同意证人以其他方式作证并经人民法院准许的，证人可以不出庭作证。"⟩ "同意路线。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "3"⟩, "无正当理由未出庭的证人以书面等方式提供的证言，不得作为认定案件事实的根据。"⟩ "证言禁令。"])
    (externalFacts := ["出庭、陈述、阶段、双方在场、同意、准许、理由、证言方式。"]),
    fun f => let present := f.actual.or (FactStatus.all [f.statement, f.listedStage, f.bothPresent])
      (present, f.agreement.and f.permission, FactStatus.all [present.not, f.goodCause.not, f.writtenOrOther])⟩

theorem attendance_spec (f : AttendanceFacts) :
    ((attendance.expected f).1 = .established ↔ f.actual = .established ∨
      (f.statement = .established ∧ f.listedStage = .established ∧ f.bothPresent = .established)) ∧
    ((attendance.expected f).1 = .negated ↔ f.actual = .negated ∧
      (f.statement = .negated ∨ f.listedStage = .negated ∨ f.bothPresent = .negated)) ∧
    ((attendance.expected f).2.1 = .established ↔ f.agreement = .established ∧ f.permission = .established) ∧
    ((attendance.expected f).2.1 = .negated ↔ f.agreement = .negated ∨ f.permission = .negated) ∧
    ((attendance.expected f).2.2 = .established ↔
      (f.actual = .negated ∧ (f.statement = .negated ∨ f.listedStage = .negated ∨ f.bothPresent = .negated)) ∧
      f.goodCause = .negated ∧ f.writtenOrOther = .established) ∧
    ((attendance.expected f).2.2 = .negated ↔
      (f.actual = .established ∨ (f.statement = .established ∧ f.listedStage = .established ∧ f.bothPresent = .established)) ∨
      f.goodCause = .established ∨ f.writtenOrOther = .negated) := by
  simp [attendance, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_model] structure GuaranteeFacts where
  ordinaryScope : FactStatus
  goodCauseCannotRead : FactStatus
  refusedSign : FactStatus
  refusedRead : FactStatus

/-- 普通范围的一般要求、代读说明与拒绝后果；缺签不等于拒签。 -/
@[legal_model] def guarantee : LegalModel (GuaranteeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "1"⟩,
    "人民法院应当要求证人在作证之前签署保证书，并在法庭上宣读保证书的内容。但无民事行为能力人和限制民事行为能力人作为证人的除外。"⟩
    "分别判断一般要求、代读说明与拒绝后果。" "能力例外与拒绝后果和第77条衔接待复核。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "2"⟩, "证人确有正当理由不能宣读保证书的，由书记员代为宣读并进行说明。"⟩ "代读说明。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "3"⟩, "证人拒绝签署或者宣读保证书的，不得作证，并自行承担相关费用。"⟩ "拒绝后果。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "4"⟩, "证人保证书的内容适用当事人保证书的规定。"⟩ "内容转致。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 65, "2"⟩, "保证书应当载明保证据实陈述，绝无隐瞒、歪曲、增减，如有虚假陈述应当接受处罚等内容。当事人应当在保证书上签名、捺印。"⟩ "内容规定；签名捺印适用另核。"])
    (externalFacts := ["一般适用范围、正当理由不能宣读、明确拒绝签署或宣读。"]),
    fun f => (f.ordinaryScope, f.goodCauseCannotRead,
      match f.ordinaryScope with
      | .negated => .undetermined
      | scope => scope.and (f.refusedSign.or f.refusedRead))⟩

theorem guarantee_spec (f : GuaranteeFacts) :
    (guarantee.expected f).1 = f.ordinaryScope ∧
    (guarantee.expected f).2.1 = f.goodCauseCannotRead ∧
    ((guarantee.expected f).2.2 = .established ↔ f.ordinaryScope = .established ∧
      (f.refusedSign = .established ∨ f.refusedRead = .established)) ∧
    ((guarantee.expected f).2.2 = .negated ↔ f.ordinaryScope ≠ .negated ∧
      (f.refusedSign = .negated ∧ f.refusedRead = .negated)) := by
  cases h : f.ordinaryScope <;> simp [guarantee, h, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def application : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 76, "1"⟩,
    "证人确有困难不能出庭作证，申请以书面证言、视听传输技术或者视听资料等方式作证的，应当向人民法院提交申请书。申请书中应当载明不能出庭的具体原因。"⟩
    "困难且申请替代方式时提交记载具体原因的申请书；法定情形法院应准许。" "不推断履行或许可已经发生。"
    (supporting := [.related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 76, "2"⟩, "符合民事诉讼法第七十三条规定情形的，人民法院应当准许。"⟩ "旧法引文；现行法对应第76条。"])
    (externalFacts := ["确有困难不能出庭、替代方式申请、法定情形。"]),
    fun difficulty applied statutory => (difficulty.and applied, statutory)⟩

theorem application_spec (d a s : FactStatus) :
    ((application.expected d a s).1 = .established ↔ d = .established ∧ a = .established) ∧
    ((application.expected d a s).1 = .negated ↔ d = .negated ∨ a = .negated) ∧
    (application.expected d a s).2 = s := by
  simp [application, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

@[legal_model] def alternative : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 77, "1"⟩,
    "证人经人民法院准许，以书面证言方式作证的，应当签署保证书；以视听传输技术或者视听资料方式作证的，应当签署保证书并宣读保证书的内容。"⟩
    "书面或视听须签署，视听须宣读。" "仅为第77条字面路径，能力例外和代读另行复核。"
    (externalFacts := ["法院准许、书面方式、视听传输技术或视听资料方式。"]),
    fun permission written audiovisual => (permission.and (written.or audiovisual), permission.and audiovisual)⟩

theorem alternative_spec (p w v : FactStatus) :
    ((alternative.expected p w v).1 = .established ↔ p = .established ∧ (w = .established ∨ v = .established)) ∧
    ((alternative.expected p w v).1 = .negated ↔ p = .negated ∨ (w = .negated ∧ v = .negated)) ∧
    ((alternative.expected p w v).2 = .established ↔ p = .established ∧ v = .established) ∧
    ((alternative.expected p w v).2 = .negated ↔ p = .negated ∨ v = .negated) := by
  simp [alternative, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

example : (attendance.expected ⟨.negated, .established, .established, .established,
    .negated, .established, .undetermined, .established⟩).2.2 = .negated := by decide
example : guarantee.expected ⟨.established, .established, .negated, .negated⟩ =
    (.established, .established, .negated) := by decide
example : alternative.expected .established .established .negated = (.established, .negated) := by decide
example : (attendance.expected ⟨.negated, .negated, .negated, .negated,
    .undetermined, .undetermined, .undetermined, .established⟩).2.2 = .undetermined := by decide
/-- 主法源的法律身份、版次键、条款和原文，与实际绑定对象逐字段相等。 -/
theorem attendance_source_exact :
    attendance.reading.source = ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "1"⟩,
    "人民法院应当要求证人出庭作证，接受审判人员和当事人的询问。证人在审理前的准备阶段或者人民法院调查、询问等双方当事人在场时陈述证言的，视为出庭作证。"⟩ := by rfl

/-- 全部关联原文及定位；列表顺序只反映当前证据表示。 -/
theorem attendance_supporting_exact :
    attendance.supporting = [
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "2"⟩,
    "双方当事人同意证人以其他方式作证并经人民法院准许的，证人可以不出庭作证。"⟩,
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 68, "3"⟩,
    "无正当理由未出庭的证人以书面等方式提供的证言，不得作为认定案件事实的根据。"⟩] := by rfl

/-- 主法源的法律身份、版次键、条款和原文，与实际绑定对象逐字段相等。 -/
theorem guarantee_source_exact :
    guarantee.reading.source = ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "1"⟩,
    "人民法院应当要求证人在作证之前签署保证书，并在法庭上宣读保证书的内容。但无民事行为能力人和限制民事行为能力人作为证人的除外。"⟩ := by rfl

/-- 全部关联原文及定位；列表顺序只反映当前证据表示。 -/
theorem guarantee_supporting_exact :
    guarantee.supporting = [
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "2"⟩,
    "证人确有正当理由不能宣读保证书的，由书记员代为宣读并进行说明。"⟩,
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "3"⟩,
    "证人拒绝签署或者宣读保证书的，不得作证，并自行承担相关费用。"⟩,
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 71, "4"⟩,
    "证人保证书的内容适用当事人保证书的规定。"⟩,
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 65, "2"⟩,
    "保证书应当载明保证据实陈述，绝无隐瞒、歪曲、增减，如有虚假陈述应当接受处罚等内容。当事人应当在保证书上签名、捺印。"⟩] := by rfl

/-- 主法源的法律身份、版次键、条款和原文，与实际绑定对象逐字段相等。 -/
theorem application_source_exact :
    application.reading.source = ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 76, "1"⟩,
    "证人确有困难不能出庭作证，申请以书面证言、视听传输技术或者视听资料等方式作证的，应当向人民法院提交申请书。申请书中应当载明不能出庭的具体原因。"⟩ := by rfl

/-- 全部关联原文及定位；列表顺序只反映当前证据表示。 -/
theorem application_supporting_exact :
    application.supporting = [
    ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 76, "2"⟩,
    "符合民事诉讼法第七十三条规定情形的，人民法院应当准许。"⟩] := by rfl

/-- 主法源的法律身份、版次键、条款和原文，与实际绑定对象逐字段相等。 -/
theorem alternative_source_exact :
    alternative.reading.source = ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 77, "1"⟩,
    "证人经人民法院准许，以书面证言方式作证的，应当签署保证书；以视听传输技术或者视听资料方式作证的，应当签署保证书并宣读保证书的内容。"⟩ := by rfl

end CnLaw.Semantics.CivilProcedure.WitnessTestimony
