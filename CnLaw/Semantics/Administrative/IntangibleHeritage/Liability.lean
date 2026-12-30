import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《非物质文化遗产法》境外调查与保护责任（第 38、40 至 42 条）

第 39 条调查侵俗处分已有 Survey.surveyDiscipline，本模块补其余责任条款。
对同一境内调查，第 41 条分别援引第 15 条整条和第一款。只核法定职责与
通常罚款方案，主管部门、调查进度、严重性及犯罪构成等事实由外部核实。

中华人民共和国非物质文化遗产法，版别 2011-02-25，施行日 2011-06-01。
https://whly.hebei.gov.cn/c/2024-04-08/576803.html
-/

namespace CnLaw.Semantics.IntangibleHeritage.Liability
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-- 限文化主管部门和其他有关部门的工作人员，情形择一。 -/
@[legal_model] def discipline : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 38) "1"
         "文化主管部门和其他有关部门的工作人员在非物质文化遗产保护、保存工作中玩忽职守、滥用职权、徇私舞弊的，依法给予处分。"
     methods := [.literal]
     conclusion := "有关工作人员在保护、保存工作中玩忽职守、滥用职权、徇私舞弊之一即应依法给予处分。"
     scopeNote := "不从调查中侵犯风俗习惯的专门规定移入严重后果门槛。"
     externalFacts := ["人员身份、是否在保护或保存工作中、三种失职事实。"] },
   fun staff role negligent abuse favoritism =>
     (staff.and role).and (negligent.or (abuse.or favoritism))⟩

/-- 受损对象是否属于本条保护的实物和场所，按具体对象核实。 -/
@[legal_model] def destruction : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 40) "1"
         "违反本法规定，破坏属于非物质文化遗产组成部分的实物和场所的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "违反本法破坏受保护对象，依法承担民事责任。构成违反治安管理行为的，依法给予治安管理处罚。"
     scopeNote := "只查两种责任的条件，不推定赔偿范围或治安处罚种类。"
     externalFacts := ["违反本法、对象属于非遗组成部分、破坏行为、治安违法构成。"] },
   fun breach protectedObject damage publicOrder =>
     let civil := breach.and (protectedObject.and damage)
     (civil, civil.and publicOrder)⟩

/-- 对已锁定的境外调查主体分别核验。报送字段均指向批准调查的文化主管部门。
经证实未取得对应实物或资料的，该项没有漏交，记为已满足。 -/
@[legal_model] structure Inquiry where
  domesticSurvey : FactStatus
  /-- 是否已获第十五条第一款所要求的相应层级批准。 -/
  approved : FactStatus
  /-- 调查结束且已到应提交的阶段，具体时点另核。 -/
  submissionDue : FactStatus
  report : FactStatus
  photos : FactStatus
  copies : FactStatus
  /-- 与境内非物质文化遗产学术研究机构合作。 -/
  partner : FactStatus

/-- 第十五条第一款的两条路径。调查尚未结束时不能把未提交视作漏报。 -/
@[legal_model] def commonBreach (q : Inquiry) : FactStatus :=
  q.approved.not.or
    (q.submissionDue.and (q.report.and (q.photos.and q.copies)).not)

/-- 三列为改正、警告并没收违法所得及调查所得实物和资料的触发状态，
严重时并处罚款的触发状态，拟罚金额是否符合该款。金额用整数分，零表示未罚。 -/
@[legal_model] def organization : LegalModel
    (Inquiry → FactStatus → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "1"
         "境外组织违反本法第十五条规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；情节严重的，并处十万元以上五十万元以下的罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 15) "1"
         "境外组织或者个人在中华人民共和国境内进行非物质文化遗产调查，应当报经省、自治区、直辖市人民政府文化主管部门批准；调查在两个以上省、自治区、直辖市行政区域进行的，应当报经国务院文化主管部门批准；调查结束后，应当向批准调查的文化主管部门提交调查报告和调查中取得的实物图片、资料复制件。", .relatedProvision,
         "境内调查的审批及调查结束后的提交义务。"⟩,
       ⟨.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 15) "2"
         "境外组织在中华人民共和国境内进行非物质文化遗产调查，应当与境内非物质文化遗产学术研究机构合作进行。", .relatedProvision,
         "与境内非遗学术研究机构合作的要求仅针对境外组织。"⟩]
     conclusion := "境外组织在境内调查违反审批、提交或合作要求之一，即由文化主管部门责令改正、警告并没收。情节严重并处十万至五十万元。"
     scopeNote := "仅适用于已核实境外组织身份的调查者。没收对象是否存在另核。"
     externalFacts := ["境内调查、相应层级批准、报送时点、材料提交、合作事实和严重性。"] },
   fun q serious fen =>
     let base := q.domesticSurvey.and ((commonBreach q).or q.partner.not)
     let fine := base.and serious
     (base, fine, fine.and (.ofBool (accepts (.band false 100000 500000) fen)))⟩

/-- 限已核实的境外个人。三列同上，完全不读取合作事实。 -/
@[legal_model] def individual : LegalModel
    (Inquiry → FactStatus → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "2"
         "境外个人违反本法第十五条第一款规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；情节严重的，并处一万元以上五万元以下的罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 15) "1"
         "境外组织或者个人在中华人民共和国境内进行非物质文化遗产调查，应当报经省、自治区、直辖市人民政府文化主管部门批准；调查在两个以上省、自治区、直辖市行政区域进行的，应当报经国务院文化主管部门批准；调查结束后，应当向批准调查的文化主管部门提交调查报告和调查中取得的实物图片、资料复制件。", .relatedProvision,
         "境内调查的审批及调查结束后的提交义务。"⟩]
     conclusion := "境外个人在境内调查违反审批或报送要求，即由文化主管部门责令改正、警告并没收。情节严重并处一万至五万元。"
     scopeNote := "只转致第十五条第一款，不能以欠缺合作机构认定境外个人违法。"
     externalFacts := ["境内调查、相应层级批准、报送时点、材料提交和严重性。"] },
   fun q serious fen =>
     let base := q.domesticSurvey.and (commonBreach q)
     let fine := base.and serious
     (base, fine, fine.and (.ofBool (accepts (.band false 10000 50000) fen)))⟩

@[legal_model] def criminal : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 42) "1"
         "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法并构成犯罪才触发本条刑事责任。"
     scopeNote := "不以行政罚款或情节严重代替犯罪构成。"
     externalFacts := ["本法违反事实及犯罪构成。"] },
   fun breach crime => breach.and crime⟩

theorem discipline_routes (s r n a f : FactStatus) :
    discipline.expected s r n a f = (s.and r).and (n.or (a.or f)) := rfl

theorem damage_routes (b o d p : FactStatus) :
    destruction.expected b o d p = (b.and (o.and d), (b.and (o.and d)).and p) := rfl

/-- 审批未通过，或已到报送阶段且有任一应报材料漏交。反面要求审批通过且未到期或已交齐。 -/
theorem common_evidence (q : Inquiry) :
    (commonBreach q = .established ↔ q.approved = .negated ∨
      (q.submissionDue = .established ∧
       (q.report = .negated ∨ q.photos = .negated ∨ q.copies = .negated))) ∧
    (commonBreach q = .negated ↔ q.approved = .established ∧
      (q.submissionDue = .negated ∨
       (q.report = .established ∧ q.photos = .established ∧ q.copies = .established))) := by
  simp only [commonBreach, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 同一合作事实改变对个人的三个输出均无影响。 -/
theorem partner_irrelevant_to_individual (q : Inquiry) (p s : FactStatus) (n : Nat) :
    individual.expected {q with partner := p} s n = individual.expected q s n := rfl

/-- 审批通过且尚未到报送阶段时，组织基本处理恰由合作与否决定，个人不触发。 -/
theorem cooperation_boundary (q : Inquiry) (s : FactStatus) (n : Nat)
    (domestic : q.domesticSurvey = .established) (ok : q.approved = .established)
    (early : q.submissionDue = .negated) :
    (organization.expected q s n).1 = q.partner.not ∧
    (individual.expected q s n).1 = .negated := by
  simp [organization, individual, commonBreach, domestic, ok, early,
    FactStatus.not, FactStatus.negated_and, FactStatus.negated_or, FactStatus.established_and]

theorem organization_outcome (q : Inquiry) (s : FactStatus) (n : Nat) :
    let b := q.domesticSurvey.and ((commonBreach q).or q.partner.not)
    organization.expected q s n =
      (b, b.and s, if 10000000 ≤ n ∧ n ≤ 50000000 then b.and s else .negated) := by
  have h : accepts (.band false 100000 500000) n = true ↔
      10000000 ≤ n ∧ n ≤ 50000000 := by simp [accepts_band]
  cases hb : accepts (.band false 100000 500000) n <;>
    simp [← h, organization, hb, FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]

theorem individual_outcome (q : Inquiry) (s : FactStatus) (n : Nat) :
    let b := q.domesticSurvey.and (commonBreach q)
    individual.expected q s n =
      (b, b.and s, if 1000000 ≤ n ∧ n ≤ 5000000 then b.and s else .negated) := by
  have h : accepts (.band false 10000 50000) n = true ↔
      1000000 ≤ n ∧ n ≤ 5000000 := by simp [accepts_band]
  cases hb : accepts (.band false 10000 50000) n <;>
    simp [← h, individual, hb, FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]

/-- 两档罚款没有公共金额。 -/
theorem disjoint_fines (o i : Inquiry) (x y : FactStatus) (n : Nat) :
    ¬ ((organization.expected o x n).2.2 = .established ∧
       (individual.expected i y n).2.2 = .established) := by
  rw [organization_outcome, individual_outcome]
  dsimp only
  split <;> split <;> simp_all <;> omega

theorem criminal_threshold (b c : FactStatus) :
    criminal.expected b c = b.and c := rfl

example :
    let q : Inquiry := ⟨.established, .established, .negated, .negated, .negated, .negated, .negated⟩
    organization.expected q .established 10000000 = (.established, .established, .established) ∧
    individual.expected q .established 1000000 = (.negated, .negated, .negated) ∧
    individual.expected {q with submissionDue := .established} .undetermined 5000000 =
      (.established, .undetermined, .undetermined) ∧
    (individual.expected {q with submissionDue := .established} .established 5000001).2.2 =
      .negated := by decide

/-! ## 原文逐项核对

按全国语料中的规范记录分段，枚举只标识本专题的条款位置。
下列文字投影供原文对照，事实条件与后果由上文函数和定理分别核验。
-/

@[legal_model, legal_non_action] inductive Clause where
  | officialDiscipline
  | civilDamage
  | publicOrder
  | organizationMeasures
  | organizationFine
  | individualMeasures
  | individualFine
  | criminal
  deriving DecidableEq, Repr

@[legal_model] def r38p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 38) "1"
    "文化主管部门和其他有关部门的工作人员在非物质文化遗产保护、保存工作中玩忽职守、滥用职权、徇私舞弊的，依法给予处分。").literalModel
    "保护、保存岗位的三类失职行为任一成立即进入处分。"
    "仅定位第38条第1款的对应规范，适用条件见本模块的事实判断。" [.officialDiscipline]

@[legal_model] def r38p1Map : LegalModel.EnumerationMapping r38p1 :=
  r38p1.mapSingle "文化主管部门和其他有关部门的工作人员在非物质文化遗产保护、保存工作中玩忽职守、滥用职权、徇私舞弊的，依法给予处分。"

@[norm_projection] def r38p1Projection : LegalModel.EnumerationProjection r38p1 :=
  r38p1Map.statement .penalty "文化主管部门和其他有关部门的工作人员"
    (decode := r38p1Map.decodeExact "玩忽职守、滥用职权、徇私舞弊的，依法给予处分"
      "文化主管部门和其他有关部门的工作人员在非物质文化遗产保护、保存工作中玩忽职守、滥用职权、徇私舞弊的，依法给予处分。")
    (prerequisites := ["在非物质文化遗产保护、保存工作中玩忽职守、滥用职权、徇私舞弊"])

@[legal_model] def r40p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 40) "1"
    "违反本法规定，破坏属于非物质文化遗产组成部分的实物和场所的，依法承担民事责任；").literalModel
    "违法破坏非遗组成部分的实物和场所，依法承担民事责任。"
    "仅定位第40条第1款的对应规范，适用条件见本模块的事实判断。" [.civilDamage]

@[legal_model] def r40p1Map : LegalModel.EnumerationMapping r40p1 :=
  r40p1.mapSingle "违反本法规定，破坏属于非物质文化遗产组成部分的实物和场所的，依法承担民事责任；"

@[norm_projection] def r40p1Projection : LegalModel.EnumerationProjection r40p1 :=
  r40p1Map.statement .penalty "违反本法规定破坏属于非物质文化遗产组成部分的实物和场所的行为人"
    (decode := r40p1Map.decodeExact "依法承担民事责任"
      "违反本法规定，破坏属于非物质文化遗产组成部分的实物和场所的，依法承担民事责任；")
    (prerequisites := ["违反本法规定", "破坏属于非物质文化遗产组成部分的实物和场所"])

@[legal_model] def r40p1s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 40) "1"
    "构成违反治安管理行为的，依法给予治安管理处罚。").literalModel
    "治安管理处罚还需查实构成违反治安管理行为。"
    "仅定位第40条第1款的对应规范，适用条件见本模块的事实判断。" [.publicOrder]

@[legal_model] def r40p1s2Map : LegalModel.EnumerationMapping r40p1s2 :=
  r40p1s2.mapSingle "构成违反治安管理行为的，依法给予治安管理处罚。"

@[norm_projection] def r40p1s2Projection : LegalModel.EnumerationProjection r40p1s2 :=
  r40p1s2Map.statement .penalty "构成违反治安管理行为的破坏者"
    (decode := r40p1s2Map.decodeExact "依法给予治安管理处罚"
      "构成违反治安管理行为的，依法给予治安管理处罚。")
    (prerequisites := ["违反本法规定破坏属于非物质文化遗产组成部分的实物和场所", "构成违反治安管理行为"])

@[legal_model] def r41p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "1"
    "境外组织违反本法第十五条规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；").literalModel
    "组织违反第十五条任何一款，责令改正、警告并没收法定对象。"
    "仅定位第41条第1款的对应规范，适用条件见本模块的事实判断。" [.organizationMeasures]

@[legal_model] def r41p1Map : LegalModel.EnumerationMapping r41p1 :=
  r41p1.mapSingle "境外组织违反本法第十五条规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；"

@[norm_projection] def r41p1Projection : LegalModel.EnumerationProjection r41p1 :=
  r41p1Map.statement .penalty "违反本法第十五条规定的境外组织"
    (decode := r41p1Map.decodeExact "由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料"
      "境外组织违反本法第十五条规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；")
    (prerequisites := ["境外组织违反本法第十五条规定"])

@[legal_model] def r41p1s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "1"
    "情节严重的，并处十万元以上五十万元以下的罚款。").literalModel
    "情节严重时对组织另并处罚款。"
    "仅定位第41条第1款的对应规范，适用条件见本模块的事实判断。" [.organizationFine]

@[legal_model] def r41p1s2Map : LegalModel.EnumerationMapping r41p1s2 :=
  r41p1s2.mapSingle "情节严重的，并处十万元以上五十万元以下的罚款。"

@[norm_projection] def r41p1s2Projection : LegalModel.EnumerationProjection r41p1s2 :=
  r41p1s2Map.statement .penalty "违反本法第十五条规定的境外组织"
    (decode := r41p1s2Map.decodeExact "并处十万元以上五十万元以下的罚款"
      "情节严重的，并处十万元以上五十万元以下的罚款。")
    (prerequisites := ["境外组织违反本法第十五条规定", "情节严重"])
    (quantityConstraint := some "十万元以上五十万元以下")

@[legal_model] def r41p2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "2"
    "境外个人违反本法第十五条第一款规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；").literalModel
    "个人只考察第十五条第一款，责令改正、警告并没收法定对象。"
    "仅定位第41条第2款的对应规范，适用条件见本模块的事实判断。" [.individualMeasures]

@[legal_model] def r41p2Map : LegalModel.EnumerationMapping r41p2 :=
  r41p2.mapSingle "境外个人违反本法第十五条第一款规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；"

@[norm_projection] def r41p2Projection : LegalModel.EnumerationProjection r41p2 :=
  r41p2Map.statement .penalty "违反本法第十五条第一款规定的境外个人"
    (decode := r41p2Map.decodeExact "由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料"
      "境外个人违反本法第十五条第一款规定的，由文化主管部门责令改正，给予警告，没收违法所得及调查中取得的实物、资料；")
    (prerequisites := ["境外个人违反本法第十五条第一款规定"])

@[legal_model] def r41p2s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 41) "2"
    "情节严重的，并处一万元以上五万元以下的罚款。").literalModel
    "情节严重时对个人另并处罚款。"
    "仅定位第41条第2款的对应规范，适用条件见本模块的事实判断。" [.individualFine]

@[legal_model] def r41p2s2Map : LegalModel.EnumerationMapping r41p2s2 :=
  r41p2s2.mapSingle "情节严重的，并处一万元以上五万元以下的罚款。"

@[norm_projection] def r41p2s2Projection : LegalModel.EnumerationProjection r41p2s2 :=
  r41p2s2Map.statement .penalty "违反本法第十五条第一款规定的境外个人"
    (decode := r41p2s2Map.decodeExact "并处一万元以上五万元以下的罚款"
      "情节严重的，并处一万元以上五万元以下的罚款。")
    (prerequisites := ["境外个人违反本法第十五条第一款规定", "情节严重"])
    (quantityConstraint := some "一万元以上五万元以下")

@[legal_model] def r42p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_056", "2011-02-25"⟩ (.ordinary 42) "1"
    "违反本法规定，构成犯罪的，依法追究刑事责任。").literalModel
    "违反本法且构成犯罪时依法追究刑事责任。"
    "仅定位第42条第1款的对应规范，适用条件见本模块的事实判断。" [.criminal]

@[legal_model] def r42p1Map : LegalModel.EnumerationMapping r42p1 :=
  r42p1.mapSingle "违反本法规定，构成犯罪的，依法追究刑事责任。"

@[norm_projection] def r42p1Projection : LegalModel.EnumerationProjection r42p1 :=
  r42p1Map.statement .penalty "违反本法规定构成犯罪的个人或单位"
    (decode := r42p1Map.decodeExact "依法追究刑事责任"
      "违反本法规定，构成犯罪的，依法追究刑事责任。")
    (prerequisites := ["违反本法规定", "构成犯罪"])

end CnLaw.Semantics.IntangibleHeritage.Liability
