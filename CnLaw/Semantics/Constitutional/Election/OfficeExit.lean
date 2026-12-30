import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 人大代表辞职、罢免与兼任职务

《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》
2020-10-17 第七次修正，2020-10-18 施行。
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3517580.html

第55条分开核对辞职书送达对象、接受辞职的票数及后续公告。
第54、56条比较同一职务在罢免、辞职获接受时的后果。是否已发生相应事件须另核，
不由提出辞职或票数一项推断。这里不判断罢免提案、表决程序或后续补选。
-/

namespace CnLaw.Semantics.Constitutional.Election.OfficeExit

open CnLaw CnLaw.Organization CnLaw.VotingThreshold

/-- 第55条第一款所列代表合为一组。县级、乡级适用第二款。 -/
@[legal_model, legal_non_action] inductive DeputyGroup where
  | nationalProvinceOrPrefecture
  | county
  | township
  deriving DecidableEq, Repr

/-- 相对于代表本人所属的人大区分收件机关。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | electingCongressStandingCommittee
  | ownStandingCommittee
  | ownCongress
  deriving DecidableEq, Repr

/-- 应向哪一个机关书面提出辞职。 -/
@[legal_model] def addressee : LegalModel (DeputyGroup → Recipient) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "1"
       "全国人民代表大会代表，省、自治区、直辖市、设区的市、自治州的人民代表大会代表，可以向选举他的人民代表大会的常务委员会书面提出辞职。"
     methods := [.literal]
     conclusion := "第一款看选出该代表的人大的常委会，县级看本级常委会，乡级看本级人大。"
     scopeNote := "限第55条明列的代表，须先核定代表所属层级与原选举单位。"
     supporting := [⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "2"
       "县级的人民代表大会代表可以向本级人民代表大会常务委员会书面提出辞职，乡级的人民代表大会代表可以向本级人民代表大会书面提出辞职。",
       .relatedProvision, "县级与乡级分别确定收件机关。"⟩] },
   fun g => match g with
   | .nationalProvinceOrPrefecture => .electingCongressStandingCommittee
   | .county => .ownStandingCommittee
   | .township => .ownCongress⟩

/-- 归组依据是第55条所列的三类收件路径。 -/
@[legal_model] def deputyGroups : LegalModel (List DeputyGroup) :=
  ⟨{ addressee.reading with
     conclusion := "第一款各级代表适用同一规则，第二款县级与乡级分列。" },
   [.nationalProvinceOrPrefecture, .county, .township]⟩

@[legal_model] def deputyTerms : LegalModel.EnumerationMapping deputyGroups where
  entries := [
    ("全国人民代表大会代表，省、自治区、直辖市、设区的市、自治州的人民代表大会代表",
      [.nationalProvinceOrPrefecture]),
    ("县级的人民代表大会代表", [.county]),
    ("乡级的人民代表大会代表", [.township])]

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ addressee.reading with
     conclusion := "按原选举单位与本级区分两类常委会，乡级收件机关为本级人大。" },
   [.electingCongressStandingCommittee, .ownStandingCommittee, .ownCongress]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients where
  entries := [
    ("选举他的人民代表大会的常务委员会", [.electingCongressStandingCommittee]),
    ("本级人民代表大会常务委员会", [.ownStandingCommittee]),
    ("向本级人民代表大会书面提出辞职", [.ownCongress])]

/-- 收件机关未明传 none。some (.inr ()) 表示已知是列举外机关。
未采用书面方式已可排除书面提交合规。 -/
@[legal_model] def submission :
    LegalModel (DeputyGroup → Option (Recipient ⊕ Unit) → FactStatus → FactStatus) :=
  ⟨{ source := addressee.reading.source
     methods := [.literal]
     conclusion := "书面方式与向相应机关提出两项均须满足。"
     scopeNote := "核对已提出的请求，未判断是否接受。"
     supporting := addressee.reading.supporting
     externalFacts := ["代表所属类别、实际收件机关、是否书面提出。"] },
   fun g body written => written.and (match body with
     | none => .undetermined
     | some (.inr _) => .negated
     | some (.inl b) => .ofBool (decide (b = addressee.expected g)))⟩

/-- 逐类给出书面辞职请求符合、违反或缺证的完整结果。 -/
theorem submission_by_group (g : DeputyGroup) (toBody : Option (Recipient ⊕ Unit)) (written : FactStatus) :
    submission.expected g toBody written =
      match toBody with
      | none => if written = .negated then .negated else .undetermined
      | some (.inr _) => .negated
      | some (.inl target) =>
        if (g = .nationalProvinceOrPrefecture ∧ target = .electingCongressStandingCommittee) ∨
           (g = .county ∧ target = .ownStandingCommittee) ∨
           (g = .township ∧ target = .ownCongress) then written else .negated := by
  cases toBody with
  | none => cases written <;> rfl
  | some actual =>
    cases actual with
    | inr _ => cases written <;> rfl
    | inl target => cases g <;> cases target <;> cases written <;> rfl

/-- 总人数为有权接受辞职的常委会全体组成人员数，乡级为本级人大全体代表数。
人数缺失、零基数或赞成票超出全体时，要求核实数据。 -/
@[legal_model] def majority : LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "1"
       "常务委员会接受辞职，须经常务委员会组成人员的过半数通过。"
     methods := [.literal]
     conclusion := "以全体为基数严格过半，恰为一半不够。"
     scopeNote := "只检验接受辞职的票数，不检查会议召集或认定决议已作出。"
     externalFacts := ["第55条对应表决机关的全体人数、对同一请求的赞成票数。"]
     supporting := [⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "2"
       "县级的人民代表大会常务委员会接受辞职，须经常务委员会组成人员的过半数通过。乡级的人民代表大会接受辞职，须经人民代表大会过半数的代表通过。",
       .relatedProvision, "第二款按县乡层级确定全体基数。"⟩] },
   fun total votes => match total, votes with
   | some n, some y =>
     if n = 0 ∨ n < y then .undetermined else .ofBool (strictHalf.meets y n)
   | _, _ => .undetermined⟩

/-- 任意输入的完整票数判据。正反两侧都要求数据相容。 -/
theorem majority_iff (total votes : Option Nat) :
    (majority.expected total votes = .established ↔
      ∃ n y, total = some n ∧ votes = some y ∧ y ≤ n ∧ n < y + y) ∧
    (majority.expected total votes = .negated ↔
      ∃ n y, total = some n ∧ votes = some y ∧ 0 < n ∧ y + y ≤ n) := by
  cases total <;> cases votes <;>
    simp [majority, strictHalf, RatioThreshold.meets, FactStatus.ofBool] <;> split <;>
    (try split) <;> simp_all <;> omega

/-- 全体人数为正偶数时，平票与增加一张赞成票分居界限两侧。 -/
theorem even_split (k : Nat) (positive : 0 < k) :
    majority.expected (some (2*k)) (some k) = .negated ∧
    majority.expected (some (2*k)) (some (k+1)) = .established := by
  constructor
  · exact (majority_iff _ _).2.mpr ⟨_, _, rfl, rfl, by omega, by omega⟩
  · exact (majority_iff _ _).1.mpr ⟨_, _, rfl, rfl, by omega, by omega⟩

/-- 两项分别为报上一级常委会备案、公告与第二款直接规定的公告义务。 -/
@[legal_model] def disclosure :
    LegalModel (DeputyGroup → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "1"
       "接受辞职的决议，须报送上一级人民代表大会常务委员会备案、公告。"
     methods := [.literal]
     conclusion := "已接受辞职才触发相应后续程序。县乡适用第二款的公告规定。"
     scopeNote := "第二项只问第55条第二款，不能据其否定第一款中的公告。"
     externalFacts := ["代表类别及请求是否已被接受。"]
     supporting := [⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 55 "2"
       "接受辞职的，应当予以公告。", .relatedProvision, "县乡的公告。"⟩] },
   fun g accepted => if g = .nationalProvinceOrPrefecture
     then (accepted, .negated) else (.negated, accepted)⟩

theorem disclosure_by_group (g : DeputyGroup) (accepted : FactStatus) :
    disclosure.expected g accepted =
      match g with
      | .county | .township => (.negated, accepted)
      | .nationalProvinceOrPrefecture => (accepted, .negated) := by
  cases g <;> rfl

/-- 两类职务变动事由。是否已实际发生另传三态证据。 -/
@[legal_model, legal_non_action] inductive Basis where
  | recall
  | acceptedResignation
  deriving DecidableEq, Repr

/-- 县级以上人大常委会组成人员或专门委员会成员，乡级人大主席或副主席。 -/
@[legal_model, legal_non_action] inductive Office where
  | nationalCommitteeMember
  | localCommitteeMember
  | townshipChairOrDeputy
  deriving DecidableEq, Repr

/-- 按条文明列的公告主体分类。 -/
@[legal_model, legal_non_action] inductive Publisher where
  | nationalPresidium
  | localPresidium
  | nationalStandingCommittee
  | localStandingCommittee
  deriving DecidableEq, Repr

/-- 对一项拟核查的兼任职务，分别返回相应撤销、相应终止和所询主体公告该变动的依据。
第三项只查法定主体与触发事实，不能推断已经发布。地方主体指已核定属于该地方人大的主体。
所询主体已知为其他地区或在列举外时传 .inr ()。 -/
@[legal_model] def officeEffect :
    LegalModel (Basis → Office → FactStatus → FactStatus → (Publisher ⊕ Unit) →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_002", "2020-10-17"⟩ 54 "1"
       "县级以上的各级人民代表大会常务委员会组成人员，县级以上的各级人民代表大会专门委员会成员的代表职务被罢免的，其常务委员会组成人员或者专门委员会成员的职务相应撤销，由主席团或者常务委员会予以公告。"
     methods := [.literal]
     conclusion := "罢免使兼任职务撤销，辞职获接受使其终止。乡级均由主席团公告，其他所列职务按事由区分。"
     scopeNote := "分开核对全国人大与地方人大。地方主体须确属相应地方人大。只核兼任职务变动公告。"
     externalFacts := ["事由、兼任职务类别、是否担任、代表职务变动是否已发生、所询公告主体。"]
     supporting := [
       ⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 54 "2"
         "乡、民族乡、镇的人民代表大会主席、副主席的代表职务被罢免的，其主席、副主席的职务相应撤销，由主席团予以公告。",
         .relatedProvision, "乡级罢免。"⟩,
       ⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 56 "1"
         "县级以上的各级人民代表大会常务委员会组成人员，县级以上的各级人民代表大会的专门委员会成员，辞去代表职务的请求被接受的，其常务委员会组成人员、专门委员会成员的职务相应终止，由常务委员会予以公告。",
         .relatedProvision, "县级以上辞职获接受。"⟩,
       ⟨.inEdition ⟨"cn_02_002", "2020-10-17"⟩ 56 "2"
         "乡、民族乡、镇的人民代表大会主席、副主席，辞去代表职务的请求被接受的，其主席、副主席的职务相应终止，由主席团予以公告。",
         .relatedProvision, "乡级辞职获接受。"⟩] },
   fun basis office held occurred who =>
     let active := held.and occurred
     let publication : Bool := match office, basis with
       | .townshipChairOrDeputy, _ => who == .inl .localPresidium
       | .nationalCommitteeMember, .recall =>
           who == .inl .nationalPresidium || who == .inl .nationalStandingCommittee
       | .localCommitteeMember, .recall =>
           who == .inl .localPresidium || who == .inl .localStandingCommittee
       | .nationalCommitteeMember, .acceptedResignation => who == .inl .nationalStandingCommittee
       | .localCommitteeMember, .acceptedResignation => who == .inl .localStandingCommittee
     let issue := if publication = true then active else FactStatus.negated
     match basis with
     | .recall => (active, .negated, issue)
     | .acceptedResignation => (.negated, active, issue)⟩

/-- 第54条与第56条分别给出代表职务变动的事实依据。 -/
@[legal_model] def bases : LegalModel (List Basis) :=
  ⟨{ officeEffect.reading with
     conclusion := "区分罢免已经发生与辞职请求已获接受两类事实。" },
   [.recall, .acceptedResignation]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping bases where
  entries := [("代表职务被罢免", [.recall]),
              ("辞去代表职务的请求被接受", [.acceptedResignation])]

@[legal_model] def offices : LegalModel (List Office) :=
  ⟨{ officeEffect.reading with
     conclusion := "第一款的县级以上各级区分全国和地方，第二款单列乡级职务。" },
   [.nationalCommitteeMember, .localCommitteeMember, .townshipChairOrDeputy]⟩

@[legal_model] def officeTerms : LegalModel.EnumerationMapping offices where
  entries := [("常务委员会组成人员或者专门委员会成员",
               [.nationalCommitteeMember, .localCommitteeMember]),
              ("乡、民族乡、镇的人民代表大会主席、副主席", [.townshipChairOrDeputy])]

@[legal_model] def publishers : LegalModel (List Publisher) :=
  ⟨{ officeEffect.reading with
     conclusion := "仅列公告主体，是否在具体变动中负责公告另看事由及职务。" },
   [.nationalPresidium, .localPresidium, .nationalStandingCommittee, .localStandingCommittee]⟩

@[legal_model] def publisherTerms : LegalModel.EnumerationMapping publishers where
  entries := [("主席团", [.nationalPresidium, .localPresidium]),
              ("常务委员会", [.nationalStandingCommittee, .localStandingCommittee])]

/-- 第54条第2款与第56条第2款的主席团属于相应乡级人大。
第一款涉及地方人大时，同样不能将本级主席团识别为全国人大会议主席团。 -/
@[legal_model] def localPresidiumType : OrgType := ⟨"prc.local_people_congress_presidium"⟩

@[legal_model] def localPresidiumClass : LegalModel OrgType :=
  ⟨{ officeEffect.reading with
     conclusion := "地方人大兼任职务变动的公告主体中，主席团指相应地方人大的主席团。"
     scopeNote := "只标识地方人大主席团类别，不确认具体地区的组织、届次或成员。" },
   localPresidiumType⟩

@[legal_model, legal_organization] def localPresidiumNames : IdentityNames localPresidiumClass :=
  ⟨["主席团"], by decide, by decide, by decide, false, []⟩

/-- 关联各自的机关或类别。第54条、第56条按职务所属层级确定公告权限。 -/
@[legal_model, legal_organization_use] def publisherRefs : OrganizationReferences publisherTerms :=
  ⟨fun
    | .nationalPresidium =>
        some (.organizationType CnLaw.Semantics.Constitution.Congress.presidiumIdentity.expected)
    | .localPresidium => some (.organizationType localPresidiumClass.expected)
    | .nationalStandingCommittee =>
        some (.organization CnLaw.Semantics.OrganizationAuthority.npcscIdentity.expected)
    | .localStandingCommittee =>
        some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localStandingCommitteeClass.expected)⟩

/-- 六组事由与职位下，逐项核对撤销、终止及公告主体。 -/
theorem office_effect_by_basis (basis : Basis) (office : Office) (held occurred : FactStatus)
    (who : Publisher ⊕ Unit) :
    officeEffect.expected basis office held occurred who =
      let applies := held.and occurred
      match basis, office with
      | .recall, .nationalCommitteeMember =>
        (applies, .negated, if who = .inl .nationalPresidium ∨ who = .inl .nationalStandingCommittee
          then applies else .negated)
      | .recall, .localCommitteeMember =>
        (applies, .negated, if who = .inl .localPresidium ∨ who = .inl .localStandingCommittee
          then applies else .negated)
      | .recall, .townshipChairOrDeputy =>
        (applies, .negated, if who = .inl .localPresidium then applies else .negated)
      | .acceptedResignation, .nationalCommitteeMember =>
        (.negated, applies, if who = .inl .nationalStandingCommittee then applies else .negated)
      | .acceptedResignation, .localCommitteeMember =>
        (.negated, applies, if who = .inl .localStandingCommittee then applies else .negated)
      | .acceptedResignation, .townshipChairOrDeputy =>
        (.negated, applies, if who = .inl .localPresidium then applies else .negated) := by
  cases who with
  | inl publisher => cases basis <;> cases office <;> cases publisher <;> rfl
  | inr outside => cases basis <;> cases office <;> cases outside <;> rfl

/-- 代表职务变动已核实时，尚未确认是否兼任仍不得自动撤销或终止。 -/
theorem office_evidence (basis : Basis) (office : Office) (held occurred : FactStatus)
    (who : Publisher ⊕ Unit) :
    let out := officeEffect.expected basis office held occurred who
    ((out.1.or out.2.1) = .established ↔ held = .established ∧ occurred = .established) ∧
    ((out.1.or out.2.1) = .negated ↔ held = .negated ∨ occurred = .negated) := by
  cases basis <;> cases office <;>
    simp [office_effect_by_basis, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 公告权限成立或证据尚待核实时，所询主体必须有机关或机关类别的法源关联。
    对列举外的机关，模型始终不给出公告权限。 -/
theorem announcement_has_referent (basis : Basis) (office : Office)
    (held occurred : FactStatus) (who : Publisher ⊕ Unit)
    (h : (officeEffect.expected basis office held occurred who).2.2 ≠ .negated) :
    ∃ p, who = .inl p ∧ (publisherRefs.referent p).isSome = true := by
  cases who with
  | inl p =>
    refine ⟨p, rfl, ?_⟩
    cases p <;> rfl
  | inr other =>
    cases basis <;> cases office <;> simp [office_effect_by_basis] at h

/-- 第54条和第56条的公告主体按其所属人大分别核实。
    逐项对照机关档案中的标识，防止引用仍然存在却错指另一层级。 -/
theorem national_presidium_referent :
    publisherRefs.referent .nationalPresidium =
      some (.organizationType CnLaw.Semantics.Constitution.Congress.presidiumType) := rfl

/-- 乡级与其他地方人大使用地方人大主席团类别。 -/
theorem local_presidium_referent :
    publisherRefs.referent .localPresidium =
      some (.organizationType localPresidiumType) := rfl

/-- 全国人大常委会对应具名中央机关。 -/
theorem national_standing_committee_referent :
    publisherRefs.referent .nationalStandingCommittee =
      some (.organization CnLaw.Semantics.OrganizationAuthority.npcscOrgId) := rfl

/-- 地方人大常委会对应机关类别，具体辖区仍须在模型外核实。 -/
theorem local_standing_committee_referent :
    publisherRefs.referent .localStandingCommittee =
      some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localStandingCommitteeType) := rfl

/-! ## 第55条第一款　接受辞职的表决与决议报送

沿用票数和公告模型各自的解释。表决基数与通过比例分别核对，决议报送与接受辞职的表决分别核对。 -/

/-- 第55条第一款的表决要件及后续程序，不据表决结果推定决议已经报送。 -/
@[legal_model, legal_non_action] inductive AcceptanceClause where
  | acceptanceVote | fullMembership | strictMajority
  | acceptedResolution | nextStandingCommittee | filing | announcement
  deriving DecidableEq, Repr

@[legal_model] def voteClauses : LegalModel (List AcceptanceClause) :=
  ⟨majority.reading, [.acceptanceVote, .fullMembership, .strictMajority]⟩

@[legal_model] def voteTerms : LegalModel.EnumerationMapping voteClauses where
  entries := [("常务委员会接受辞职", [.acceptanceVote]),
              ("须经常务委员会组成人员的", [.fullMembership]),
              ("过半数通过", [.strictMajority])]

@[norm_projection] def voteProjection : LegalModel.EnumerationProjection voteClauses where
  relation := .procedure
  actor := "常务委员会"
  focus := .statement
  prerequisites := []
  quantityConstraint := some "过半数"
  decode := fun text => do
    let [vote, requirement] := text.splitOn "须经" | none
    let [membership, threshold] := requirement.splitOn "的" | none
    let decision ← voteTerms.decode ("常务委员会" ++ vote)
    let basis ← voteTerms.decode ("须经" ++ membership ++ "的")
    let ratio ← voteTerms.decode threshold
    return decision ++ basis ++ ratio
  variants := [(fun s => s.replace "组成人员" "出席人员", none),
               (fun s => s.replace "过半数" "半数以上", none)]
  wrongActors := ["主席团"]
  auditModelOmissions := true

@[legal_model] def resolutionClauses : LegalModel (List AcceptanceClause) :=
  ⟨{ disclosure.reading with
      scopeNote := "仅核第一款接受辞职的决议所触发的报送、备案、公告，不据此判断是否已经履行。" },
   [.acceptedResolution, .nextStandingCommittee, .filing, .announcement]⟩

@[legal_model] def resolutionTerms : LegalModel.EnumerationMapping resolutionClauses where
  entries := [("接受辞职的决议", [.acceptedResolution]),
              ("须报送上一级人民代表大会常务委员会", [.nextStandingCommittee]),
              ("备案", [.filing]), ("公告", [.announcement])]

@[norm_projection] def resolutionProjection : LegalModel.EnumerationProjection resolutionClauses where
  relation := .duty
  actor := "接受辞职的常务委员会"
  focus := .statement
  prerequisites := []
  decode := fun text => do
    let tail ← text.dropPrefix? "将"
    let [decision, destination] := tail.toString.splitOn "报送" | none
    let [body, duties] := destination.splitOn "常务委员会" | none
    let resolution ← resolutionTerms.decode decision
    let superior ← resolutionTerms.decode ("须报送" ++ body ++ "常务委员会")
    let steps ← LegalModel.decodeCoveredClauses "、" resolutionTerms.decode duties
    guard (resolution == [.acceptedResolution] && steps.all fun v => v == .filing || v == .announcement)
    return resolution ++ superior ++ steps
  variants := [(fun s => s.replace "上一级" "本级", none),
               (fun s => s.replace "备案、" "", some false),
               (fun s => s.replace "、公告" "", some false)]
  wrongActors := ["上一级人民代表大会常务委员会"]
  auditModelOmissions := true

end CnLaw.Semantics.Constitutional.Election.OfficeExit
