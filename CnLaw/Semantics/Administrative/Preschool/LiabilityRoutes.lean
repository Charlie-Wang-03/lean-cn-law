import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国学前教育法》责任要件与特别适用
2024-11-08 通过，2025-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html

第77、80条分查行为与责任主体，第81、82条分查补充适用与损害，
第83、84条第2款核对同一事项应遵守的两组规范。逐案输入，冲突证据记未定。
-/

namespace CnLaw.Semantics.Administrative.Preschool.LiabilityRoutes
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的肯定真值表"]
private theorem yesOr (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值合取的否定真值表"]
private theorem noAnd (x y : FactStatus) :
    x.and y = .negated ↔ x = .negated ∨ y = .negated := by
  cases x <;> cases y <;> decide

/-- 首项只查行为，次项查能否据此对该建设单位启动限期改正。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 77 "1"
       "居住区建设单位未按照规定建设、移交配套幼儿园，或者改变配套幼儿园土地用途的，由县级以上地方人民政府自然资源、住房和城乡建设、教育等有关部门按照职责分工责令限期改正，依法给予处罚。"
     methods := [.literal]
     conclusion := "建设和移交各须合规，任一违反或改变土地用途即命中行为条件。"
     scopeNote := "限居住区建设单位。部门分工、改正期限及依法处罚的具体内容另核。"
     externalFacts := ["主体资格、建设违规、移交违规、改变配套园土地用途。"] },
   fun developer build transfer land =>
     let grounds := build.or (transfer.or land)
     (grounds, if developer = .established then grounds else .undetermined)⟩

theorem preschool_correction_grounds (d b t l : FactStatus) :
    ((correction.expected d b t l).1 = .established ↔
      b = .established ∨ t = .established ∨ l = .established) ∧
    ((correction.expected d b t l).1 = .negated ↔
      b = .negated ∧ t = .negated ∧ l = .negated) ∧
    (correction.expected d b t l).2 =
      if d = .established then (correction.expected d b t l).1 else .undetermined := by
  simp only [correction, yesOr, FactStatus.or_eq_negated_iff, iff_self, and_self, eq_self]

theorem preschool_transfer_alone (land : FactStatus) :
    correction.expected .established .negated .established land = (.established, .established) ∧
    correction.expected .negated .negated .established land = (.established, .undetermined) := by
  cases land <;> decide

/-- 第80条逐项录入行为及后果。 -/
@[legal_model] structure Conduct where
  /-- 第1项：体罚儿童。 -/
  corporal : FactStatus
  /-- 第1项：变相体罚儿童。 -/
  disguised : FactStatus
  /-- 第2项：歧视儿童。 -/
  discrimination : FactStatus
  /-- 第2项：侮辱儿童。 -/
  insult : FactStatus
  /-- 第2项：虐待儿童。 -/
  abuse : FactStatus
  /-- 第2项：性侵害儿童。 -/
  sexualAssault : FactStatus
  /-- 第3项：按适用的职业道德规范独立认定违规，不另要求行为直接针对儿童。 -/
  ethics : FactStatus
  /-- 第3项：危害儿童身心安全。 -/
  danger : FactStatus
  /-- 第3项：不良后果须能归因于所查的第3项行为。 -/
  adverse : FactStatus

/-- true 表示逗号后的结果要求统摄两支，false 仅作就近修饰的对照。 -/
@[legal_model] def staffGrounds : LegalModel (Bool → Conduct → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1.3"
       "（三）违反职业道德规范或者危害儿童身心安全，造成不良后果。"
     supporting := [
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1.1"
         "（一）体罚或者变相体罚儿童；", .relatedProvision, "两种体罚均独立成立。"⟩,
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1.2"
         "（二）歧视、侮辱、虐待、性侵害儿童；", .relatedProvision, "任一侵害均可。"⟩]
     methods := [.literal]
     conclusion := "前两项不附加结果要求。第3项比较句末条件修饰整个并列结构与只修饰后一支的区别。"
     scopeNote := "仅比较行为条件，未认定存在相互冲突的有权解释。"
     externalFacts := ["各行为及可归责的不良后果。"] },
   fun shared x =>
     let third := if shared then (x.ethics.or x.danger).and x.adverse
                  else x.ethics.or (x.danger.and x.adverse)
     (x.corporal.or x.disguised).or
       (((x.discrimination.or x.insult).or (x.abuse.or x.sexualAssault)).or third)⟩

theorem preschool_staff_conduct (s : Bool) (x : Conduct) :
    (staffGrounds.expected s x = .established ↔
      (x.corporal = .established ∨ x.disguised = .established) ∨
      ((x.discrimination = .established ∨ x.insult = .established) ∨
       x.abuse = .established ∨ x.sexualAssault = .established) ∨
      (if s then (x.ethics = .established ∨ x.danger = .established) ∧ x.adverse = .established
       else x.ethics = .established ∨ x.danger = .established ∧ x.adverse = .established)) ∧
    (staffGrounds.expected s x = .negated ↔
      (x.corporal = .negated ∧ x.disguised = .negated) ∧
      ((x.discrimination = .negated ∧ x.insult = .negated) ∧
       x.abuse = .negated ∧ x.sexualAssault = .negated) ∧
      (if s then (x.ethics = .negated ∧ x.danger = .negated) ∨ x.adverse = .negated
       else x.ethics = .negated ∧ (x.danger = .negated ∨ x.adverse = .negated))) := by
  cases s <;> simp [staffGrounds, yesOr, noAnd, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_negated_iff]

/-- 先核县级教育行政部门禁业的触发，再核吊销资格证书的严重情节。 -/
@[legal_model] def staffMeasures :
    LegalModel (Bool → Conduct → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1"
       "幼儿园教师或者其他工作人员有下列情形之一的，由所在幼儿园或者县级人民政府教育等有关部门根据情节轻重，依法给予当事人、幼儿园负责人处分，解除聘用合同或者劳动合同；由县级人民政府教育行政部门禁止其一定期限内直至终身从事学前教育工作或者举办幼儿园；情节严重的，吊销其资格证书："
     supporting := [
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1.1"
         "（一）体罚或者变相体罚儿童；", .relatedProvision, "第1项。"⟩,
       ⟨.inEdition ⟨"cn_04_080", "2025-06-01"⟩ 80 "1.2"
         "（二）歧视、侮辱、虐待、性侵害儿童；", .relatedProvision, "第2项。"⟩,
       ⟨staffGrounds.reading.source, .relatedProvision, "第3项的结果条件。"⟩]
     methods := [.literal]
     conclusion := "严重情节限定吊证，不是禁业前提。两项均须先确认工作人员身份。"
     scopeNote := "只查触发，不定禁业期限，不推定持证、实际吊证、处分或解约。"
     externalFacts := ["同一人员的行为、教师或其他工作人员身份、情节是否严重。"] },
   fun shared x staff serious =>
     let g := staffGrounds.expected shared x
     if staff = .established then (g, g.and serious) else (.undetermined, .undetermined)⟩

theorem preschool_staff_measures (s : Bool) (x : Conduct) (k h : FactStatus) :
    let g := staffGrounds.expected s x
    let r := staffMeasures.expected s x k h
    (k ≠ .established → r = (.undetermined, .undetermined)) ∧
    (k = .established → r.1 = g ∧
      (r.2 = .established ↔ g = .established ∧ h = .established) ∧
      (r.2 = .negated ↔ g = .negated ∨ h = .negated)) := by
  cases k <;> simp [staffMeasures, FactStatus.and_eq_established_iff, noAnd]

theorem preschool_ethics_scope :
    Interpretation.DisagreeOn (fun x : Conduct => x.ethics = .established ∧ x.adverse = .negated)
      (fun x => (staffMeasures.expected true x .established .negated).1 = .established)
      (fun x => (staffMeasures.expected false x .established .negated).1 = .established) := by
  exact ⟨⟨.negated, .negated, .negated, .negated, .negated, .negated,
    .established, .negated, .negated⟩, by decide⟩

-- 教师对家长的行为已构成职业道德违规，且造成可归责的不良后果。
-- 身份和情节严重均已确认。两种读法下，误把 ethics 记为否会同时漏掉禁业与吊证。
example (shared : Bool) (ethics : FactStatus) :
    staffMeasures.expected shared
      ⟨.negated, .negated, .negated, .negated, .negated, .negated,
       ethics, .negated, .established⟩ .established .established = (ethics, ethics) := by
  cases shared <;> cases ethics <;> rfl

-- 仍仅有职业道德违规，但未造成不良后果。共同修饰与就近修饰的两项触发结果相反。
example :
    let x : Conduct := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .established, .negated, .negated⟩
    staffMeasures.expected true x .established .established = (.negated, .negated) ∧
    staffMeasures.expected false x .established .established = (.established, .established) :=
  ⟨rfl, rfl⟩

example : staffMeasures.expected true
    ⟨.negated, .established, .negated, .negated, .negated, .negated,
     .negated, .negated, .negated⟩ .established .undetermined = (.established, .undetermined) := rfl

/-- 同一活动和责任事项，避免以别的责任种类替代所查责任。 -/
@[legal_model] def referral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 81 "1"
       "在学前教育活动中违反本法规定的行为，本法未规定法律责任，《中华人民共和国教育法》、《中华人民共和国未成年人保护法》、《中华人民共和国劳动法》等法律、行政法规有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "本法责任缺位与其他法律或行政法规有规定须同时满足。列举法律并未穷尽。"
     scopeNote := "仅查本条转致。不能由本条不触发推定其他规范不得独立适用。"
     externalFacts := ["活动范围、本法违反、同一责任有无本法规定及其他适用规定。"] },
   fun activity breach localRule other =>
     (activity.and breach).and (localRule.not.and other)⟩

theorem preschool_referral_test (a b l o : FactStatus) :
    (referral.expected a b l o = .established ↔
      (a = .established ∧ b = .established) ∧ l = .negated ∧ o = .established) ∧
    (referral.expected a b l o = .negated ↔
      (a = .negated ∨ b = .negated) ∨ l = .established ∨ o = .negated) := by
  cases l <;> simp [referral, FactStatus.and_eq_established_iff, noAnd, FactStatus.not]

theorem preschool_referral_uncertain (o : FactStatus) :
    referral.expected .established .established .undetermined o =
      if o = .negated then .negated else .undetermined := by
  cases o <;> decide

/-- 第82条民事责任分句的权益主体。 -/
@[legal_model, legal_non_action] inductive Holder where
  | child | kindergarten | staff
  deriving DecidableEq, Repr

@[legal_model] def holders : LegalModel (List Holder) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 82 "1"
       "学前儿童、幼儿园、教职工"
     methods := [.literal]
     conclusion := "逐类核查合法权益受侵害的事实，可同时涉及多类。"
     scopeNote := "只列本条民事责任分句的权益主体。" },
   [.child, .kindergarten, .staff]⟩

@[legal_model] def holderMapping : LegalModel.EnumerationMapping holders :=
  { entries := [("学前儿童", [.child]), ("幼儿园", [.kindergarten]), ("教职工", [.staff])] }


/-- 同一受害对象的权益侵犯及与之有因果联系的损害。 -/
@[legal_model] structure Injury where
  infringement : FactStatus
  bodily : FactStatus
  property : FactStatus

/-- 只要有一条肯定记录即可确认，清单未查全时不能仅因没有命中就否定。 -/
@[legal_model] def injurySearch (xs : List Injury) (complete : FactStatus) : FactStatus :=
  xs.foldr (fun r rest => (r.infringement.and (r.bodily.or r.property)).or rest)
    (if complete = .established then .negated else .undetermined)

/-- 分类别输入记录，完整性针对本次核查的全部对象。 -/
@[legal_model] def civilGrounds :
    LegalModel (FactStatus → (Holder → List Injury) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 82 "1"
       "违反本法规定，侵害学前儿童、幼儿园、教职工合法权益，造成人身损害或者财产损失的，依法承担民事责任；"
     methods := [.literal]
     conclusion := "同一违反行为须侵害所列主体合法权益并造成任一种损害。按受害对象先合取再汇总。"
     scopeNote := "仅核民事分句的明示要件，不推断赔偿范围、治安处罚或犯罪。"
     assumptions := ["每条记录对应同一对象。把人身损害归给园本身时，整批待核。"]
     externalFacts := ["违反本法、分组记录、清单完整性。"] },
   fun breach people complete =>
     if (people .kindergarten).any (fun r => decide (r.bodily = .established))
     then .undetermined
     else breach.and (injurySearch (holders.expected.flatMap people) complete)⟩

theorem preschool_injury_witness (xs : List Injury) (c : FactStatus) :
    injurySearch xs c = .established ↔ ∃ r ∈ xs, r.infringement = .established ∧
      (r.bodily = .established ∨ r.property = .established) := by
  induction xs with
  | nil => cases c <;> simp [injurySearch]
  | cons x xs ih =>
    unfold injurySearch at *
    simp only [List.foldr_cons, yesOr, FactStatus.and_eq_established_iff, ih]
    simp

theorem preschool_injury_exclusion (xs : List Injury) (c : FactStatus) :
    injurySearch xs c = .negated ↔ c = .established ∧
      ∀ r ∈ xs, r.infringement = .negated ∨ r.bodily = .negated ∧ r.property = .negated := by
  induction xs with
  | nil => cases c <;> simp [injurySearch]
  | cons x xs ih =>
    unfold injurySearch at *
    simp only [List.foldr_cons, FactStatus.or_eq_negated_iff, noAnd, ih]
    simp [and_left_comm]

theorem preschool_inconsistent_injury (b c : FactStatus) (p : Holder → List Injury)
    (h : ∃ r ∈ p .kindergarten, r.bodily = .established) :
    civilGrounds.expected b p c = .undetermined := by
  simp [civilGrounds, List.any_eq_true, h]

theorem preschool_civil_routes (b c : FactStatus) (p : Holder → List Injury)
    (h : ¬ ∃ r ∈ p .kindergarten, r.bodily = .established) :
    let xs := p .child ++ p .kindergarten ++ p .staff
    (civilGrounds.expected b p c = .established ↔ b = .established ∧
      ∃ r ∈ xs, r.infringement = .established ∧
        (r.bodily = .established ∨ r.property = .established)) ∧
    (civilGrounds.expected b p c = .negated ↔ b = .negated ∨ c = .established ∧
      ∀ r ∈ xs, r.infringement = .negated ∨ r.bodily = .negated ∧ r.property = .negated) := by
  simp [civilGrounds, List.any_eq_true, h, holders, FactStatus.and_eq_established_iff, noAnd,
    preschool_injury_witness, preschool_injury_exclusion]

/-- 一人权益受侵害但无损害，另一人有损失却未被侵权，不能合成肯定结论。 -/
theorem preschool_no_pooling (c : FactStatus) :
    civilGrounds.expected .established
      (fun k => if k = .child then [⟨.established, .negated, .negated⟩,
        ⟨.negated, .negated, .established⟩] else []) c =
      if c = .established then .negated else .undetermined := by
  cases c <;> decide

/-- 在主体已核实时分别返回适用条件及适用后未遵守任一组规范的状态。 -/
@[legal_model] def jointCheck (subject activity first second : FactStatus) :
    FactStatus × FactStatus :=
  if subject = .established then (activity, activity.and (first.not.or second.not))
  else (.undetermined, .undetermined)

@[legal_model] def militaryManagement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 83 "2"
       "军队幼儿园的管理，依照本法和军队有关规定执行。"
     methods := [.literal]
     conclusion := "管理事项同时核对本法与军队有关规定，一方合规不能代替另一方。"
     scopeNote := "限军队幼儿园管理，不推定规范冲突时的优先次序。"
     externalFacts := ["军队幼儿园身份、管理事项、遵守本法、遵守军队有关规定。"] },
   jointCheck⟩

theorem preschool_military_compliance (a l m : FactStatus) :
    let r := militaryManagement.expected .established a l m
    r.1 = a ∧
    (r.2 = .established ↔ a = .established ∧ (l = .negated ∨ m = .negated)) ∧
    (r.2 = .negated ↔ a = .negated ∨ l = .established ∧ m = .established) := by
  cases a <;> cases l <;> cases m <;> decide

@[legal_model] def nurseryCare :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_080", "2025-06-01"⟩ 84 "2"
       "幼儿园提供托育服务的，依照有关法律法规和国家有关规定执行。"
     methods := [.literal]
     conclusion := "以实际提供托育服务为条件，法律法规与国家有关规定两组要求均须核对。"
     scopeNote := "不从开班意向推定提供服务，不确定具体准入标准。"
     externalFacts := ["幼儿园身份、提供托育服务、遵守有关法律法规、遵守国家有关规定。"] },
   jointCheck⟩

theorem preschool_care_compliance (a l n : FactStatus) :
    let r := nurseryCare.expected .established a l n
    r.1 = a ∧
    (r.2 = .established ↔ a = .established ∧ (l = .negated ∨ n = .negated)) ∧
    (r.2 = .negated ↔ a = .negated ∨ l = .established ∧ n = .established) := by
  cases a <;> cases l <;> cases n <;> decide

theorem preschool_special_subject (k a l n : FactStatus) (h : k ≠ .established) :
    militaryManagement.expected k a l n = (.undetermined, .undetermined) ∧
    nurseryCare.expected k a l n = (.undetermined, .undetermined) := by
  simp [militaryManagement, nurseryCare, jointCheck, h]

example : nurseryCare.expected .established .established .established .undetermined =
    (.established, .undetermined) := rfl

-- 依条文顺序锁定各主引和辅引的位置，包括无辅引的模型。
example :
    [correction.reading, staffMeasures.reading, staffGrounds.reading, referral.reading,
     holders.reading, civilGrounds.reading, militaryManagement.reading, nurseryCare.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph)))) =
    [((77,"1"), []), ((80,"1"), [(80,"1.1"), (80,"1.2"), (80,"1.3")]),
     ((80,"1.3"), [(80,"1.1"), (80,"1.2")]), ((81,"1"), []), ((82,"1"), []),
     ((82,"1"), []), ((83,"2"), []), ((84,"2"), [])] := rfl

/-- 行为和改正分别对照原始事实。即使行为已确认，主体待核也不能直接归责。 -/
theorem preschool_correction_result (d b t l : FactStatus) :
    let g := b.or (t.or l)
    (correction.expected d b t l).1 = g ∧
    (correction.expected d b t l).2 = (if d = .established then g else .undetermined) :=
  ⟨rfl, rfl⟩

/-- 两款共用的核查及各自入口均逐项核对。适用与否不取决于合规事实。 -/
theorem preschool_joint_results (k a l n : FactStatus) :
    let check := fun r : FactStatus × FactStatus =>
      r.1 = (if k = .established then a else .undetermined) ∧
      r.2 = (if k = .established then a.and (l.not.or n.not) else .undetermined)
    check (jointCheck k a l n) ∧ check (militaryManagement.expected k a l n) ∧
      check (nurseryCare.expected k a l n) := by
  cases k <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- 两个候选只比较第80条第1款的行为条件。前两项不受第3项的修饰范围影响。 -/
@[legal_model] def sharedConsequence : Interpretation.Candidate Conduct where
  id := "preschool.sharedConsequence"
  provisionId := "cn_04_080:2025-06-01:80.1.3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国学前教育法第八十条第一款第三项"
             effectiveDate := some 20250601
             scopeNote := "逗号前两种行为并列，句末结果条件统摄两支。仅作文义比较，采纳情况待核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun x => staffGrounds.expected true x = .established

@[legal_model] def nearestConsequence : Interpretation.Candidate Conduct where
  id := "preschool.nearestConsequence"
  provisionId := "cn_04_080:2025-06-01:80.1.3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国学前教育法第八十条第一款第三项"
             effectiveDate := some 20250601
             scopeNote := "按就近修饰，结果条件只限定危害儿童身心安全。仅作文义比较，采纳情况待核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun x => staffGrounds.expected false x = .established

@[legal_model] def scopeCandidates :
    LegalModel (Interpretation.Candidate Conduct × Interpretation.Candidate Conduct) :=
  ⟨staffGrounds.reading, sharedConsequence, nearestConsequence⟩

/-- 固定投影、身份和争议条项。即使两个候选各自正确，交换或重复绑定仍会失败。 -/
theorem preschool_scope_binding :
    scopeCandidates.expected.1 = sharedConsequence ∧
    scopeCandidates.expected.2 = nearestConsequence ∧
    sharedConsequence.id = "preschool.sharedConsequence" ∧
    nearestConsequence.id = "preschool.nearestConsequence" ∧
    sharedConsequence.provisionId = "cn_04_080:2025-06-01:80.1.3" ∧
    nearestConsequence.provisionId = sharedConsequence.provisionId ∧
    sharedConsequence.basis.kind = .statutoryText ∧
    nearestConsequence.basis.kind = .statutoryText ∧
    sharedConsequence.basis.effectiveDate = some 20250601 ∧
    nearestConsequence.basis.effectiveDate = some 20250601 ∧
    sharedConsequence.methods = [.literal] ∧ nearestConsequence.methods = [.literal] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 两说在同一行为域比较。holds 只表示已肯定，否定另由 preschool_staff_conduct 判别。 -/
theorem preschool_scope_branches (x : Conduct) :
    sharedConsequence.applies x ∧ nearestConsequence.applies x ∧
    (sharedConsequence.holds x ↔ staffGrounds.expected true x = .established) ∧
    (nearestConsequence.holds x ↔ staffGrounds.expected false x = .established) :=
  ⟨trivial, trivial, Iff.rfl, Iff.rfl⟩

/-- 即使两说对个案一致，也没有已核实的候选支持现行结论。 -/
theorem preschool_scope_pending (day : Nat) (x : Conduct) (outcome : Prop) :
    let cs := scopeCandidates.expected
    cs.1.status = .unverified ∧ cs.2.status = .unverified ∧
    ¬ Interpretation.ConclusionAt [cs.1, cs.2] day x outcome := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨⟨c, hc, eligible⟩, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact Bool.false_ne_true eligible.1

/-- 仅有职业道德违规。无后果且情节不严重时，错接分支会颠倒禁业结论。
有可归责后果且情节严重时，两说均触发两项措施，排除把共同修饰恒判为否。 -/
theorem preschool_scope_controls :
    let x : Conduct := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .established, .negated, .negated⟩
    let y := { x with adverse := .established }
    let cs := scopeCandidates.expected
    ¬ cs.1.holds x ∧ cs.2.holds x ∧
    staffGrounds.expected true x = .negated ∧
    staffMeasures.expected true x .established .negated = (.negated, .negated) ∧
    staffMeasures.expected false x .established .negated = (.established, .negated) ∧
    cs.1.holds y ∧ cs.2.holds y ∧
    staffMeasures.expected true y .established .established = (.established, .established) ∧
    staffMeasures.expected false y .established .established = (.established, .established) :=
  ⟨(by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- 后果待核时，共同修饰下行为待核，就近修饰下违规已足够。身份未核时两项措施均待核。
example (s : Bool) (h : FactStatus) :
    let x : Conduct := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .established, .negated, .undetermined⟩
    staffGrounds.expected true x = .undetermined ∧
    staffGrounds.expected false x = .established ∧
    staffMeasures.expected s x .undetermined h = (.undetermined, .undetermined) :=
  ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.Administrative.Preschool.LiabilityRoutes
