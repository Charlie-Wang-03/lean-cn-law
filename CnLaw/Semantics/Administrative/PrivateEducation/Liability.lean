import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《民办教育促进法》法律责任章（第 61 至 64 条）

分别核同一事件的学校、主管部门、擅自办学的举办者。主体资格、机关职责、犯罪
构成及严重性均须另核。金额单位为整数分，计算区间与执法结论分开。

中华人民共和国民办教育促进法，版别 2018-12-29，施行日 2018-12-29。
https://www.cnts.gov.cn/jmtssjyj/gkmlpt/content/2/2197/mmpost_2197768.html
-/

namespace CnLaw.Semantics.PrivateEducation.Liability
open CnLaw CnLaw.Organization

/-- 限民办学校。两部法律分别核对，具体外部罚则交各自法律处理。 -/
@[legal_model] def referral : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 61) "1"
         "民办学校在教育活动中违反教育法、教师法规定的，依照教育法、教师法的有关规定给予处罚。"
     methods := [.literal]
     conclusion := "在教育活动中分别核对教育法及教师法的违反事实，触发相应处罚转致。"
     scopeNote := "不计算被转致法律中的罚款或合并后果。"
     externalFacts := ["是否属于教育活动、是否违反各法。"] },
   fun teaching education teachers => (teaching.and education, teaching.and teachers)⟩

@[legal_model] structure School where
  unauthorizedSplitOrMerger : FactStatus
  unauthorizedChange : FactStatus
  falseRecruitment : FactStatus
  obtainedMoneyByFraud : FactStatus
  unlawfulCertificate : FactStatus
  disorder : FactStatus
  teachingSeverelyAffected : FactStatus
  adverseSocialImpact : FactStatus
  defraudedPermit : FactStatus
  unlawfulPermitDealings : FactStatus
  abandonmentOrDiversion : FactStatus

/-- 学校第（三）、（五）项分别保留结果要件，其余按完整法定项取证。 -/
@[legal_model] def schoolGround (s : School) : FactStatus :=
  .any [s.unauthorizedSplitOrMerger, s.unauthorizedChange,
    s.falseRecruitment.and s.obtainedMoneyByFraud, s.unlawfulCertificate,
    s.disorder.and (s.teachingSeverelyAffected.and s.adverseSocialImpact),
    s.defraudedPermit, s.unlawfulPermitDealings, s.abandonmentOrDiversion]

/-- 四列为限期改正并警告、退还所收费用后没收违法所得、停止招生并吊销许可证、刑事责任。 -/
@[legal_model] def school : LegalModel (School → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1"
         "民办学校有下列行为之一的，由县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证；构成犯罪的，依法追究刑事责任：\n（一）擅自分立、合并民办学校的；\n（二）擅自改变民办学校名称、层次、类别和举办者的；\n（三）发布虚假招生简章或者广告，骗取钱财的；\n（四）非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书的；\n（五）管理混乱严重影响教育教学，产生恶劣社会影响的；\n（六）提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证的；\n（七）伪造、变造、买卖、出租、出借办学许可证的；\n（八）恶意终止办学、抽逃资金或者挪用办学经费的。"
     methods := [.literal]
     conclusion := "学校八项任一成立即触发限期改正并警告。没收、停止招生和吊销许可证、刑责分别核实。"
     scopeNote := "以民办学校和有管辖权的县级以上相关部门为场景。第二列描述先退后没的义务，不认定已实际退费。"
     externalFacts := ["八项行为，违法所得是否存在，情节严重性及是否构成犯罪。"] },
   fun s proceeds serious crime =>
     let g := schoolGround s
     (g, g.and proceeds, g.and serious, g.and crime)⟩

@[legal_model] structure Agency where
  accepted : FactStatus
  overdueNoReply : FactStatus
  ineligibleApproval : FactStatus
  negligent : FactStatus
  causedSevereConsequences : FactStatus
  unlawfulCharges : FactStatus
  infringedSchoolRights : FactStatus
  otherAbuseOrFavoritism : FactStatus

/-- 受理后逾期未答复和疏管造成严重后果分别保留前后件。 -/
@[legal_model] def agencyGround (a : Agency) : FactStatus :=
  .any [a.accepted.and a.overdueNoReply, a.ineligibleApproval,
    a.negligent.and a.causedSevereConsequences, a.unlawfulCharges,
    a.infringedSchoolRights, a.otherAbuseOrFavoritism]

/-- 四列为上级责令改正、直接责任人员处分、经济损失赔偿、刑事责任。 -/
@[legal_model] def agency : LegalModel (Agency → FactStatus → FactStatus → FactStatus →
    FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1"
         "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门有下列行为之一的，由上级机关责令其改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；造成经济损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任：\n（一）已受理设立申请，逾期不予答复的；\n（二）批准不符合本法规定条件申请的；\n（三）疏于管理，造成严重后果的；\n（四）违反国家有关规定收取费用的；\n（五）侵犯民办学校合法权益的；\n（六）其他滥用职权、徇私舞弊的。"
     methods := [.literal]
     conclusion := "有关部门六项行为之一成立即由上级责令改正。人员处分、赔偿和刑事责任各自核实。"
     scopeNote := "限本条所列县级以上部门。严重后果与情节严重要分别认定。"
     externalFacts := ["六项行为，情节严重、造成经济损失及犯罪事实。"] },
   fun a serious loss crime =>
     let g := agencyGround a
     (g, g.and serious, g.and loss, g.and crime)⟩

/-- 输入已查明的违法所得，给出字面区间。未查明保留 none。 -/
@[legal_model] def multiplier (proceeds : Option Nat) : Option (Nat × Nat) :=
  proceeds.map fun n => (n, 5 * n)

/-- 四列为停止办学与退费及对举办者处倍数罚、拟罚正金额落在区间、治安责任、刑事责任。 -/
@[legal_model] def organizer : LegalModel
    (FactStatus → FactStatus → Option Nat → Nat → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 64) "1"
         "违反国家有关规定擅自举办民办学校的，由所在地县级以上地方人民政府教育行政部门或者人力资源社会保障行政部门会同同级公安、民政或者市场监督管理等有关部门责令停止办学、退还所收费用，并对举办者处违法所得一倍以上五倍以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反国家有关规定擅自举办时，停止办学、退费并对举办者处违法所得一至五倍罚款。治安和刑事责任独立判断。"
     scopeNote := "限所在地县级以上教育或人社部门会同同级有关部门的法定处理场景。只检验正数拟罚，零基数下不推定免罚或另设下限。"
     externalFacts := ["擅自办学、违反国家有关规定、违法所得、治安违法及犯罪构成。"] },
   fun unauthorized contrary income fen publicOrder crime =>
     let g := unauthorized.and contrary
     let candidate := if fen = 0 then FactStatus.negated else
       match multiplier income with
       | none => .undetermined
       | some (lo, hi) => .ofBool (decide (lo ≤ fen ∧ fen ≤ hi))
     (g, g.and candidate, g.and publicOrder, g.and crime)⟩

theorem separate_referrals (t e s : FactStatus) :
    referral.expected t e s = (t.and e, t.and s) := rfl

theorem school_routes (s : School) (p e c : FactStatus) :
    let g := s.unauthorizedSplitOrMerger.or (s.unauthorizedChange.or
      ((s.falseRecruitment.and s.obtainedMoneyByFraud).or (s.unlawfulCertificate.or
      ((s.disorder.and (s.teachingSeverelyAffected.and s.adverseSocialImpact)).or
      (s.defraudedPermit.or (s.unlawfulPermitDealings.or s.abandonmentOrDiversion))))))
    school.expected s p e c = (g, g.and p, g.and e, g.and c) := by
  simp [school, schoolGround, FactStatus.any, FactStatus.or_negated]

theorem agency_routes (a : Agency) (e l c : FactStatus) :
    let g := (a.accepted.and a.overdueNoReply).or (a.ineligibleApproval.or
      ((a.negligent.and a.causedSevereConsequences).or
        (a.unlawfulCharges.or (a.infringedSchoolRights.or a.otherAbuseOrFavoritism))))
    agency.expected a e l c = (g, g.and e, g.and l, g.and c) := by
  simp [agency, agencyGround, FactStatus.any, FactStatus.or_negated]

theorem organizer_routes (a b p c : FactStatus) (m : Option Nat) (n : Nat) :
    (organizer.expected a b m n p c).1 = a.and b ∧
    (organizer.expected a b m n p c).2.2 = ((a.and b).and p, (a.and b).and c) := ⟨rfl, rfl⟩

/-- 已核基数下，正额候选同时受适用前提和闭区间约束。 -/
theorem positive_fine (a b p c : FactStatus) (m n : Nat) :
    (organizer.expected a b (some m) n p c).2.1 =
      if 0 < n ∧ m ≤ n ∧ n ≤ 5 * m then a.and b else .negated := by
  by_cases z : n = 0
  · simp [organizer, z, FactStatus.and_negated]
  · have hn : 0 < n := by omega
    by_cases h : m ≤ n ∧ n ≤ 5 * m
    · simp [organizer, multiplier, z, hn, h, FactStatus.ofBool, FactStatus.and_established]
    · by_cases lo : m ≤ n
      · have hi : ¬ n ≤ 5 * m := fun hi => h ⟨lo, hi⟩
        simp [organizer, multiplier, z, hi, FactStatus.ofBool, FactStatus.and_negated]
      · simp [organizer, multiplier, z, lo, FactStatus.ofBool, FactStatus.and_negated]

/-- 零基数的字面端点均为零，不存在落入区间的正额候选。
没有基数证据时，同一正额候选必须保留待核。 -/
theorem missing_vs_zero (n : Nat) (hn : 0 < n) (p c : FactStatus) :
    multiplier (some 0) = some (0, 0) ∧
    (organizer.expected .established .established (some 0) n p c).2.1 = .negated ∧
    (organizer.expected .established .established none n p c).2.1 = .undetermined := by
  rw [positive_fine]
  have h : ¬ n ≤ 0 := by omega
  simp [multiplier, h, organizer, Nat.ne_of_gt hn, FactStatus.established_and]

example :
    let s : School := ⟨.negated, .negated, .established, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated⟩
    (school.expected s .established .established .negated).1 = .negated ∧
    school.expected { s with obtainedMoneyByFraud := .established } .undetermined .negated .negated =
      (.established, .undetermined, .negated, .negated) := by decide

example :
    let a : Agency := ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated, .negated⟩
    (agency.expected a .negated .established .negated).1 = .negated ∧
    agency.expected { a with accepted := .established } .negated .established .negated =
      (.established, .negated, .established, .negated) := by decide

example :
    let testAmount := fun n => (organizer.expected .established .established
      (some 101) n .negated .undetermined).2.1
    testAmount 100 = .negated ∧ testAmount 101 = .established ∧
    testAmount 505 = .established ∧ testAmount 506 = .negated := by decide

/-! ## 原文逐项核对

按全国语料中的规范记录分段，枚举只标识本专题的条款位置。
下列文字投影供原文对照，事实条件与后果由上文函数和定理分别核验。
-/

@[legal_model, legal_non_action] inductive Clause where
  | referral
  | sanctions
  | separation
  | identity
  | recruitment
  | documents
  | disorder
  | permitFraud
  | permitMisuse
  | abandonment
  | supervision
  | delay
  | improperApproval
  | neglect
  | fee
  | infringement
  | abuse
  | unlicensed
  deriving DecidableEq, Repr

/-- 完整段落的条件索引。下文逐项投影沿用 1.1 至 1.8 等更细定位，
这里把同一组构造子按原文顺序绑定到适用规则使用的整款。 -/
@[legal_model] def schoolItems : LegalModel (List Clause) :=
  school.reading.source.literalModel "民办学校的八项行为。" "仅定位各列举项，任一项成立即可触发基本处置。"
    [.separation, .identity, .recruitment, .documents, .disorder, .permitFraud, .permitMisuse, .abandonment]

@[legal_model] def schoolItemsMap : LegalModel.EnumerationMapping schoolItems :=
  schoolItems.mapAtoms [
    ("（一）擅自分立、合并民办学校的；", .separation),
    ("（二）擅自改变民办学校名称、层次、类别和举办者的；", .identity),
    ("（三）发布虚假招生简章或者广告，骗取钱财的；", .recruitment),
    ("（四）非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书的；", .documents),
    ("（五）管理混乱严重影响教育教学，产生恶劣社会影响的；", .disorder),
    ("（六）提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证的；", .permitFraud),
    ("（七）伪造、变造、买卖、出租、出借办学许可证的；", .permitMisuse),
    ("（八）恶意终止办学、抽逃资金或者挪用办学经费的。", .abandonment)]

@[legal_model] def agencyItems : LegalModel (List Clause) :=
  agency.reading.source.literalModel "教育等部门的六项行为。" "仅定位各列举项，任一项成立即可触发基本处置。"
    [.delay, .improperApproval, .neglect, .fee, .infringement, .abuse]

@[legal_model] def agencyItemsMap : LegalModel.EnumerationMapping agencyItems :=
  agencyItems.mapAtoms [
    ("（一）已受理设立申请，逾期不予答复的；", .delay),
    ("（二）批准不符合本法规定条件申请的；", .improperApproval),
    ("（三）疏于管理，造成严重后果的；", .neglect),
    ("（四）违反国家有关规定收取费用的；", .fee),
    ("（五）侵犯民办学校合法权益的；", .infringement),
    ("（六）其他滥用职权、徇私舞弊的。", .abuse)]

@[legal_model] def r61p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 61) "1"
    "民办学校在教育活动中违反教育法、教师法规定的，依照教育法、教师法的有关规定给予处罚。").literalModel
    "教育活动中违反教育法、教师法的处罚转致。"
    "仅定位第61条第1款的对应规范，适用条件见本模块的事实判断。" [.referral]

@[legal_model] def r61p1Map : LegalModel.EnumerationMapping r61p1 :=
  r61p1.mapSingle "民办学校在教育活动中违反教育法、教师法规定的，依照教育法、教师法的有关规定给予处罚。"

@[norm_projection] def r61p1Projection : LegalModel.EnumerationProjection r61p1 :=
  r61p1Map.statement .penalty "民办学校"
    (decode := r61p1Map.decodeExact "在教育活动中违反教育法、教师法规定的，依照教育法、教师法的有关规定给予处罚"
      "民办学校在教育活动中违反教育法、教师法规定的，依照教育法、教师法的有关规定给予处罚。")
    (prerequisites := ["民办学校在教育活动中违反教育法、教师法规定"])

@[legal_model] def r62p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1"
    "民办学校有下列行为之一的，由县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证；构成犯罪的，依法追究刑事责任：").literalModel
    "学校八项行为之一触发改正警告，违法所得、严重性及犯罪另核。"
    "仅定位第62条第1款的对应规范，适用条件见本模块的事实判断。" [.sanctions]

@[legal_model] def r62p1Map : LegalModel.EnumerationMapping r62p1 :=
  r62p1.mapSingle "民办学校有下列行为之一的，由县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证；构成犯罪的，依法追究刑事责任："

@[norm_projection] def r62p1Projection : LegalModel.EnumerationProjection r62p1 :=
  r62p1Map.statement .penalty "民办学校"
    (decode := r62p1Map.decodeExact "有法定违法行为之一的，由县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证；构成犯罪的，依法追究刑事责任"
      "民办学校有下列行为之一的，由县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门责令限期改正，并予以警告；有违法所得的，退还所收费用后没收违法所得；情节严重的，责令停止招生、吊销办学许可证；构成犯罪的，依法追究刑事责任：")
    (prerequisites := ["民办学校有本条所列八种行为之一"])

@[legal_model] def r62p1s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.1"
    "（一）擅自分立、合并民办学校的；").literalModel
    "擅自分立或合并。"
    "仅定位第62条第1款第1项，适用条件见本模块的事实判断。" [.separation]

@[legal_model] def r62p1s2Map : LegalModel.EnumerationMapping r62p1s2 :=
  r62p1s2.mapSingle "（一）擅自分立、合并民办学校的；"

@[norm_projection] def r62p1s2Projection : LegalModel.EnumerationProjection r62p1s2 :=
  r62p1s2Map.statement .prohibition "民办学校"
    (decode := r62p1s2Map.decodeExact "不得擅自分立、合并民办学校"
      "（一）擅自分立、合并民办学校的；")

@[legal_model] def r62p1s3 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.2"
    "（二）擅自改变民办学校名称、层次、类别和举办者的；").literalModel
    "擅自变更名称、层次、类别或举办者。"
    "仅定位第62条第1款第2项，适用条件见本模块的事实判断。" [.identity]

@[legal_model] def r62p1s3Map : LegalModel.EnumerationMapping r62p1s3 :=
  r62p1s3.mapSingle "（二）擅自改变民办学校名称、层次、类别和举办者的；"

@[norm_projection] def r62p1s3Projection : LegalModel.EnumerationProjection r62p1s3 :=
  r62p1s3Map.statement .prohibition "民办学校"
    (decode := r62p1s3Map.decodeExact "不得擅自改变民办学校名称、层次、类别和举办者"
      "（二）擅自改变民办学校名称、层次、类别和举办者的；")

@[legal_model] def r62p1s4 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.3"
    "（三）发布虚假招生简章或者广告，骗取钱财的；").literalModel
    "虚假招生材料与骗取钱财须共同核对。"
    "仅定位第62条第1款第3项，适用条件见本模块的事实判断。" [.recruitment]

@[legal_model] def r62p1s4Map : LegalModel.EnumerationMapping r62p1s4 :=
  r62p1s4.mapSingle "（三）发布虚假招生简章或者广告，骗取钱财的；"

@[norm_projection] def r62p1s4Projection : LegalModel.EnumerationProjection r62p1s4 :=
  r62p1s4Map.statement .prohibition "民办学校"
    (decode := r62p1s4Map.decodeExact "不得发布虚假招生简章或者广告，骗取钱财"
      "（三）发布虚假招生简章或者广告，骗取钱财的；")

@[legal_model] def r62p1s5 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.4"
    "（四）非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书的；").literalModel
    "非法颁发或伪造法定证书。"
    "仅定位第62条第1款第4项，适用条件见本模块的事实判断。" [.documents]

@[legal_model] def r62p1s5Map : LegalModel.EnumerationMapping r62p1s5 :=
  r62p1s5.mapSingle "（四）非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书的；"

@[norm_projection] def r62p1s5Projection : LegalModel.EnumerationProjection r62p1s5 :=
  r62p1s5Map.statement .prohibition "民办学校"
    (decode := r62p1s5Map.decodeExact "不得非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书"
      "（四）非法颁发或者伪造学历证书、结业证书、培训证书、职业资格证书的；")

@[legal_model] def r62p1s6 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.5"
    "（五）管理混乱严重影响教育教学，产生恶劣社会影响的；").literalModel
    "管理混乱、严重影响教学和恶劣社会影响均须核实。"
    "仅定位第62条第1款第5项，适用条件见本模块的事实判断。" [.disorder]

@[legal_model] def r62p1s6Map : LegalModel.EnumerationMapping r62p1s6 :=
  r62p1s6.mapSingle "（五）管理混乱严重影响教育教学，产生恶劣社会影响的；"

@[norm_projection] def r62p1s6Projection : LegalModel.EnumerationProjection r62p1s6 :=
  r62p1s6Map.statement .prohibition "民办学校"
    (decode := r62p1s6Map.decodeExact "不得管理混乱严重影响教育教学，产生恶劣社会影响"
      "（五）管理混乱严重影响教育教学，产生恶劣社会影响的；")

@[legal_model] def r62p1s7 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.6"
    "（六）提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证的；").literalModel
    "以虚假证明或其他欺诈手段骗取许可证。"
    "仅定位第62条第1款第6项，适用条件见本模块的事实判断。" [.permitFraud]

@[legal_model] def r62p1s7Map : LegalModel.EnumerationMapping r62p1s7 :=
  r62p1s7.mapSingle "（六）提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证的；"

@[norm_projection] def r62p1s7Projection : LegalModel.EnumerationProjection r62p1s7 :=
  r62p1s7Map.statement .prohibition "民办学校"
    (decode := r62p1s7Map.decodeExact "不得提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证"
      "（六）提交虚假证明文件或者采取其他欺诈手段隐瞒重要事实骗取办学许可证的；")

@[legal_model] def r62p1s8 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.7"
    "（七）伪造、变造、买卖、出租、出借办学许可证的；").literalModel
    "伪造、变造或违规处分办学许可证。"
    "仅定位第62条第1款第7项，适用条件见本模块的事实判断。" [.permitMisuse]

@[legal_model] def r62p1s8Map : LegalModel.EnumerationMapping r62p1s8 :=
  r62p1s8.mapSingle "（七）伪造、变造、买卖、出租、出借办学许可证的；"

@[norm_projection] def r62p1s8Projection : LegalModel.EnumerationProjection r62p1s8 :=
  r62p1s8Map.statement .prohibition "民办学校"
    (decode := r62p1s8Map.decodeExact "不得伪造、变造、买卖、出租、出借办学许可证"
      "（七）伪造、变造、买卖、出租、出借办学许可证的；")

@[legal_model] def r62p1s9 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 62) "1.8"
    "（八）恶意终止办学、抽逃资金或者挪用办学经费的。").literalModel
    "恶意终止、抽逃或挪用办学经费。"
    "仅定位第62条第1款第8项，适用条件见本模块的事实判断。" [.abandonment]

@[legal_model] def r62p1s9Map : LegalModel.EnumerationMapping r62p1s9 :=
  r62p1s9.mapSingle "（八）恶意终止办学、抽逃资金或者挪用办学经费的。"

@[norm_projection] def r62p1s9Projection : LegalModel.EnumerationProjection r62p1s9 :=
  r62p1s9Map.statement .prohibition "民办学校"
    (decode := r62p1s9Map.decodeExact "不得恶意终止办学、抽逃资金或者挪用办学经费"
      "（八）恶意终止办学、抽逃资金或者挪用办学经费的。")

@[legal_model] def r63p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1"
    "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门有下列行为之一的，由上级机关责令其改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；造成经济损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任：").literalModel
    "部门六项行为之一触发上级责令改正，处分、赔偿和刑责各有条件。"
    "仅定位第63条第1款的对应规范，适用条件见本模块的事实判断。" [.supervision]

@[legal_model] def r63p1Map : LegalModel.EnumerationMapping r63p1 :=
  r63p1.mapSingle "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门有下列行为之一的，由上级机关责令其改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；造成经济损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任："

@[norm_projection] def r63p1Projection : LegalModel.EnumerationProjection r63p1 :=
  r63p1Map.statement .penalty "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1Map.decodeExact "有法定违法行为之一的，由上级机关责令其改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；造成经济损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任"
      "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门有下列行为之一的，由上级机关责令其改正；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分；造成经济损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任：")
    (prerequisites := ["有关部门有本条所列六种行为之一"])

@[legal_model] def r63p1s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.1"
    "（一）已受理设立申请，逾期不予答复的；").literalModel
    "受理设立申请后逾期不予答复。"
    "仅定位第63条第1款第1项，适用条件见本模块的事实判断。" [.delay]

@[legal_model] def r63p1s2Map : LegalModel.EnumerationMapping r63p1s2 :=
  r63p1s2.mapSingle "（一）已受理设立申请，逾期不予答复的；"

@[norm_projection] def r63p1s2Projection : LegalModel.EnumerationProjection r63p1s2 :=
  r63p1s2Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s2Map.decodeExact "不得对已受理设立申请逾期不予答复"
      "（一）已受理设立申请，逾期不予答复的；")

@[legal_model] def r63p1s3 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.2"
    "（二）批准不符合本法规定条件申请的；").literalModel
    "批准不符合条件的申请。"
    "仅定位第63条第1款第2项，适用条件见本模块的事实判断。" [.improperApproval]

@[legal_model] def r63p1s3Map : LegalModel.EnumerationMapping r63p1s3 :=
  r63p1s3.mapSingle "（二）批准不符合本法规定条件申请的；"

@[norm_projection] def r63p1s3Projection : LegalModel.EnumerationProjection r63p1s3 :=
  r63p1s3Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s3Map.decodeExact "不得批准不符合本法规定条件的申请"
      "（二）批准不符合本法规定条件申请的；")

@[legal_model] def r63p1s4 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.3"
    "（三）疏于管理，造成严重后果的；").literalModel
    "疏于管理并造成严重后果。"
    "仅定位第63条第1款第3项，适用条件见本模块的事实判断。" [.neglect]

@[legal_model] def r63p1s4Map : LegalModel.EnumerationMapping r63p1s4 :=
  r63p1s4.mapSingle "（三）疏于管理，造成严重后果的；"

@[norm_projection] def r63p1s4Projection : LegalModel.EnumerationProjection r63p1s4 :=
  r63p1s4Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s4Map.decodeExact "不得疏于管理，造成严重后果"
      "（三）疏于管理，造成严重后果的；")

@[legal_model] def r63p1s5 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.4"
    "（四）违反国家有关规定收取费用的；").literalModel
    "违反国家有关规定收取费用。"
    "仅定位第63条第1款第4项，适用条件见本模块的事实判断。" [.fee]

@[legal_model] def r63p1s5Map : LegalModel.EnumerationMapping r63p1s5 :=
  r63p1s5.mapSingle "（四）违反国家有关规定收取费用的；"

@[norm_projection] def r63p1s5Projection : LegalModel.EnumerationProjection r63p1s5 :=
  r63p1s5Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s5Map.decodeExact "不得违反国家有关规定收取费用"
      "（四）违反国家有关规定收取费用的；")

@[legal_model] def r63p1s6 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.5"
    "（五）侵犯民办学校合法权益的；").literalModel
    "侵犯民办学校合法权益。"
    "仅定位第63条第1款第5项，适用条件见本模块的事实判断。" [.infringement]

@[legal_model] def r63p1s6Map : LegalModel.EnumerationMapping r63p1s6 :=
  r63p1s6.mapSingle "（五）侵犯民办学校合法权益的；"

@[norm_projection] def r63p1s6Projection : LegalModel.EnumerationProjection r63p1s6 :=
  r63p1s6Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s6Map.decodeExact "不得侵犯民办学校合法权益"
      "（五）侵犯民办学校合法权益的；")

@[legal_model] def r63p1s7 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 63) "1.6"
    "（六）其他滥用职权、徇私舞弊的。").literalModel
    "其他滥用职权或徇私舞弊。"
    "仅定位第63条第1款第6项，适用条件见本模块的事实判断。" [.abuse]

@[legal_model] def r63p1s7Map : LegalModel.EnumerationMapping r63p1s7 :=
  r63p1s7.mapSingle "（六）其他滥用职权、徇私舞弊的。"

@[norm_projection] def r63p1s7Projection : LegalModel.EnumerationProjection r63p1s7 :=
  r63p1s7Map.statement .prohibition "县级以上人民政府教育行政部门、人力资源社会保障行政部门或者其他有关部门"
    (decode := r63p1s7Map.decodeExact "不得滥用职权、徇私舞弊"
      "（六）其他滥用职权、徇私舞弊的。")

@[legal_model] def r64p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_040", "2018-12-29"⟩ (.ordinary 64) "1"
    "违反国家有关规定擅自举办民办学校的，由所在地县级以上地方人民政府教育行政部门或者人力资源社会保障行政部门会同同级公安、民政或者市场监督管理等有关部门责令停止办学、退还所收费用，并对举办者处违法所得一倍以上五倍以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。").literalModel
    "擅自举办的联合处理、对举办者的倍数罚与独立责任。"
    "仅定位第64条第1款的对应规范，适用条件见本模块的事实判断。" [.unlicensed]

@[legal_model] def r64p1Map : LegalModel.EnumerationMapping r64p1 :=
  r64p1.mapSingle "违反国家有关规定擅自举办民办学校的，由所在地县级以上地方人民政府教育行政部门或者人力资源社会保障行政部门会同同级公安、民政或者市场监督管理等有关部门责令停止办学、退还所收费用，并对举办者处违法所得一倍以上五倍以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[norm_projection] def r64p1Projection : LegalModel.EnumerationProjection r64p1 :=
  r64p1Map.statement .penalty "违反国家有关规定擅自举办民办学校的举办者"
    (decode := r64p1Map.decodeExact "由所在地县级以上地方人民政府教育行政部门或者人力资源社会保障行政部门会同同级公安、民政或者市场监督管理等有关部门责令停止办学、退还所收费用，并对举办者处违法所得一倍以上五倍以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任"
      "违反国家有关规定擅自举办民办学校的，由所在地县级以上地方人民政府教育行政部门或者人力资源社会保障行政部门会同同级公安、民政或者市场监督管理等有关部门责令停止办学、退还所收费用，并对举办者处违法所得一倍以上五倍以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。")
    (prerequisites := ["违反国家有关规定擅自举办民办学校"])
    (quantityConstraint := some "违法所得一倍以上五倍以下罚款")

end CnLaw.Semantics.PrivateEducation.Liability
