import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国公益事业捐赠法》受赠、履约与用途监督
1999-06-28 通过，1999-09-01 施行（权威版别键 `1999-06-28`）。第4、10、11、12、14、15、16、21、28条。
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3510220.html

一次核同一笔捐赠。先看行为与受赠资格，再查协议、工程、入境、收据保管及事后处理。
事实未查清或证据冲突用未定。否定只针对所问条件，不能推出免责。
-/

namespace CnLaw.Semantics.PublicWelfareDonation
open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Semantics.Constitution.LocalOrgans

@[legal_auxiliary "展开三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 分开报告自愿无偿、摊派和假借捐赠营利。即使形式上声明自愿，仍查摊派。 -/
@[legal_model] def conduct :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_014", "1999-06-28", .ordinary 4, "1"⟩,
        "捐赠应当是自愿和无偿的，禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动。"⟩
     methods := [.literal]
     conclusion := "自愿和无偿须兼具。两种摊派任一成立均属禁止，营利禁令独立。"
     scopeNote := "只列各项事实判断，不合成捐赠效力。"
     externalFacts := ["真实意愿、无偿性、强行与变相摊派、以捐赠为名营利。"] },
   fun willing free forced disguised profit =>
     (willing.and free, forced.or disguised, profit)⟩

theorem clean_iff (w f a b p : FactStatus) :
    conduct.expected w f a b p = (.established, .negated, .negated) ↔
      (w = .established ∧ f = .established) ∧
      (a = .negated ∧ b = .negated) ∧ p = .negated := by
  simp only [conduct, Prod.mk.injEq, FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 依第10条第2、3款核定完整资格，不能仅凭机构名称认定。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | publicGroup
  | nonprofitInstitution
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := conduct.reading.source.atPosition 10 "1"
        "公益性社会团体和公益性非营利的事业单位可以依照本法接受捐赠。"
     methods := [.literal]
     conclusion := "两类各自可以受赠。公益性社会团体须依法成立且以发展公益事业为宗旨，事业单位须依法成立、从事公益事业且非营利。"
     scopeNote := "由外部依第2、3款核定类别，例示机构不作为封闭名单。"
     supporting := [
       ⟨conduct.reading.source.atPosition 10 "2"
        "本法所称公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体。", .relatedProvision, "公益性社会团体的资格。"⟩,
       ⟨conduct.reading.source.atPosition 10 "3"
        "本法所称公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等。", .relatedProvision, "公益性非营利的事业单位的资格。"⟩] },
   [.publicGroup, .nonprofitInstitution]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("公益性社会团体", [.publicGroup]), ("公益性非营利的事业单位", [.nonprofitInstitution])] }

@[legal_model, legal_organization_use] def groupRef : OrganizationReferences recipientTerms :=
  ⟨fun
    | .publicGroup => some (.organizationType Constitution.IndependentPowers.socialGroupType)
    | .nonprofitInstitution => none⟩

/-- 两项资格分别取证。第28条按同一名单选择接管人。 -/
@[legal_model] def ordinary : LegalModel ((Recipient → FactStatus) → FactStatus) :=
  ⟨recipients.reading, fun qualification =>
    recipients.expected.foldr (fun r rest => (qualification r).or rest) .negated⟩

theorem ordinary_iff (q : Recipient → FactStatus) :
    ordinary.expected q = .established ↔
      q .publicGroup = .established ∨ q .nonprofitInstitution = .established := by
  simp [ordinary, recipients, either]

/-- 地方政府、中央政府及政府部门。层级按所属政府核定。 -/
@[legal_model, legal_non_action] inductive Authority where
  | localGov | centralGov | department
  deriving DecidableEq

@[legal_model] def publicBodies : LegalModel (List (Authority × Level)) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "1" "县级以上人民政府及其部门可以接受捐赠"
     methods := [.literal]
     conclusion := "以上包含县级。政府与所属部门均在列，中央人民政府归入高于县级。"
     scopeNote := "只列主体范围，实际身份、隶属及触发条件另核。" },
   [(.localGov, .county), (.localGov, .aboveCounty), (.centralGov, .aboveCounty),
    (.department, .county), (.department, .aboveCounty)]⟩

@[legal_model] def bodyTerms : LegalModel.EnumerationMapping publicBodies :=
  { entries := [("县级以上人民政府", [(.localGov, .county), (.localGov, .aboveCounty),
      (.centralGov, .aboveCounty)]), ("其部门", [(.department, .county), (.department, .aboveCounty)])] }

@[legal_model, legal_organization_use] def bodyRefs : OrganizationReferences bodyTerms :=
  ⟨fun
    | (.localGov, _) => some (.organizationType localGovernmentType)
    | (.centralGov, _) => some (.organization OrganizationAuthority.stateCouncilOrgId)
    | (.department, _) => none⟩

/-- 先给出事件是否满足，再给出机关受赠依据。身份不明、层级矛盾或主体不在列时不作授权判断。 -/
@[legal_model] def acceptance :
    LegalModel (Option Authority → Option Level → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "1"
        "在发生自然灾害时或者境外捐赠人要求县级以上人民政府及其部门作为受赠人时，县级以上人民政府及其部门可以接受捐赠，并依照本法的有关规定对捐赠财产进行管理。"
     methods := [.literal]
     conclusion := "自然灾害独立触发。另一途径须境外捐赠人要求该机关受赠。"
     scopeNote := "只问本款接受捐赠的依据，不判后续管理是否合法。"
     externalFacts := ["候选机关及层级、发生自然灾害、境外身份、指定该机关为受赠人的要求。"] },
   fun actor level disaster overseas request =>
     let trigger := disaster.or (overseas.and request)
     (trigger, match actor, level with
       | some a, some l =>
         if (a, l) ∈ publicBodies.expected then trigger else .undetermined
       | _, _ => .undetermined)⟩

theorem event_iff (a l) (d o r : FactStatus) :
    (acceptance.expected a l d o r).1 = .established ↔
      d = .established ∨ (o = .established ∧ r = .established) := by
  simp only [acceptance, either, FactStatus.and_eq_established_iff]

theorem county_boundary (d o r : FactStatus) :
    let event := d.or (o.and r)
    (acceptance.expected (some .localGov) (some .belowCounty) d o r).2 = .undetermined ∧
    (acceptance.expected (some .localGov) (some .county) d o r).2 = event ∧
    (acceptance.expected (some .department) (some .county) d o r).2 = event ∧
    (acceptance.expected (some .localGov) (some .aboveCounty) d o r).2 = event ∧
    (acceptance.expected (some .department) (some .aboveCounty) d o r).2 = event ∧
    (acceptance.expected (some .centralGov) (some .aboveCounty) d o r).2 = event := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem uncertain_body (a l) (d o r : FactStatus) :
    (acceptance.expected a none d o r).2 = .undetermined ∧
    (acceptance.expected none l d o r).2 = .undetermined ∧
    (acceptance.expected (some .centralGov) (some .county) d o r).2 = .undetermined := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- 已受赠机关拟转交给候选人，或拟按捐赠人意愿分发、兴办公益事业。
并列核对两条路径，任一路径均不得使本机关受益。 -/
@[legal_model] def disposition :
    LegalModel (FactStatus → (Recipient → FactStatus) → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 11 "2"
        "县级以上人民政府及其部门可以将受赠财产转交公益性社会团体或者公益性非营利的事业单位；也可以按照捐赠人的意愿分发或者兴办公益事业，但是不得以本机关为受益对象。"
     methods := [.literal, .systematic]
     conclusion := "转交核对接收主体，分发或兴办公益事业核对捐赠人意愿。末句禁止本机关受益。"
     scopeNote := "比较两种拟议安排，未确认属于本款受赠机关时不判。"
     supporting := [⟨recipients.reading.source, .relatedProvision, "转交对象限同法两类机构。"⟩]
     externalFacts := ["本款受赠机关身份、候选人资格、分发或兴办是否符合捐赠人意愿、本机关受益。"] },
   fun agency q wishes selfBenefit =>
     if agency = .established then
       ((ordinary.expected q).and selfBenefit.not, wishes.and selfBenefit.not)
     else (.undetermined, .undetermined)⟩

/-- 机关转交须核接收资格，分发或兴办须核捐赠人意愿，两路均不得使本机关受益。 -/
theorem disposition_status (agency : FactStatus) (q : Recipient → FactStatus)
    (wishes selfBenefit : FactStatus) :
    disposition.expected agency q wishes selfBenefit =
      match agency with
      | .established =>
        (.all [.any [q .publicGroup, q .nonprofitInstitution], selfBenefit.not],
         .all [wishes, selfBenefit.not])
      | _ => (.undetermined, .undetermined) := by
  cases agency <;> simp [disposition, ordinary, recipients, FactStatus.all, FactStatus.and_established, FactStatus.any, FactStatus.or_negated]

theorem no_self_benefit (q : Recipient → FactStatus) (w : FactStatus) :
    disposition.expected .established q w .established = (.negated, .negated) ∧
    disposition.expected .established q w .negated = (ordinary.expected q, w) := by
  simp only [disposition, ite_true, FactStatus.not]
  cases ordinary.expected q <;> cases w <;> decide

/-- 对有约定截止时点的转移，差值为实际转移时点减截止时点，按约定精度计。
未转移时不填差值。尚未转移不等于逾期。 -/
@[legal_model] def performance :
    LegalModel (FactStatus → FactStatus → Option Int → FactStatus → FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 12 "2"
        "捐赠人应当依法履行捐赠协议，按照捐赠协议约定的期限和方式将捐赠财产转移给受赠人。"
     methods := [.literal]
     conclusion := "在协议约束下，交给受赠人、未超过约定截止时点、符合约定方式须同时满足。"
     scopeNote := "核对是否已按约完成转移。无适用协议或事实矛盾时未定，不判违约、撤销与强制履行。"
     assumptions := ["按有最迟时点且允许提前履行的约定计算，零表示恰到期。"]
     externalFacts := ["协议适用、转移给受赠人、时间差、方式符合约定。"] },
   fun applies delivered offset manner =>
     match applies, delivered, offset with
     | .established, .established, some delta => (FactStatus.ofBool (decide (delta ≤ 0))).and manner
     | .established, .negated, none => .negated
     | _, _, _ => .undetermined⟩

theorem performance_iff (a t : FactStatus) (d : Option Int) (m : FactStatus) :
    performance.expected a t d m = .established ↔
      a = .established ∧ t = .established ∧ (∃ n : Int, d = some n ∧ n ≤ 0) ∧
      m = .established := by
  cases a <;> cases t <;> cases d <;> simp [performance, FactStatus.and_eq_established_iff]
  rename_i n
  by_cases h : n ≤ 0 <;> simp [h, FactStatus.ofBool]

theorem deadline (m : FactStatus) :
    performance.expected .established .established (some (-1)) m = m ∧
    performance.expected .established .established (some 0) m = m ∧
    performance.expected .established .established (some 1) m = .negated := by
  cases m <;> decide

theorem missing_or_inconsistent (a t m : FactStatus) (n : Int) :
    performance.expected a t none m =
      (if a = .established ∧ t = .negated then .negated else .undetermined) ∧
    performance.expected a .negated (some n) m = .undetermined := by
  cases a <;> cases t <;> exact ⟨rfl, rfl⟩

/-- 本工程捐赠人身份、单独捐赠、主要出资、所提名称已报县级以上人民政府批准并获准。
依次回答留名、提名、提名且获准三问。 -/
@[legal_model] def naming :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 14 "1"
        "捐赠人对于捐赠的公益事业工程项目可以留名纪念；捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目，可以由捐赠人提出工程项目的名称，报县级以上人民政府批准。"
     methods := [.literal]
     conclusion := "留名不受出资主次限制。单独捐赠或主要出资可提名，提名不代替政府批准。"
     scopeNote := "不设主要出资比例，不推定政府应批准。"
     externalFacts := ["工程捐赠人身份、单独捐赠、主要出资及法定政府批准事实。"] },
   fun donor sole main approval =>
     if donor = .established then
       let proposal := sole.or main
       (.established, proposal, proposal.and approval)
     else (.undetermined, .undetermined, .undetermined)⟩

/-- 工程捐赠人可留名，单独或主要出资可提名，获批另核政府批准。 -/
theorem naming_status (donor sole main approval : FactStatus) :
    naming.expected donor sole main approval =
      match donor with
      | .established => (.established, .any [sole, main], .all [.any [sole, main], approval])
      | _ => (.undetermined, .undetermined, .undetermined) := by
  cases donor <;> simp [naming, FactStatus.all, FactStatus.and_established, FactStatus.any, FactStatus.or_negated]

theorem approved_iff (d s m a : FactStatus) :
    (naming.expected d s m a).2.2 = .established ↔
      d = .established ∧ (s = .established ∨ m = .established) ∧ a = .established := by
  cases d <;> simp [naming, FactStatus.and_eq_established_iff, either]

theorem inscription_only (a : FactStatus) :
    naming.expected .established .negated .negated a = (.established, .negated, .negated) := by
  rfl

example : naming.expected .established .negated .established .undetermined =
    (.established, .established, .undetermined) := by decide

/-- 境外捐赠入境场景。分别核对受赠人入境手续义务、申领义务、海关凭证条件。
最后一项只问是否有证可凭，不预测验放决定。 -/
@[legal_model] def entry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 15 "1"
        "境外捐赠人捐赠的财产，由受赠人按照国家有关规定办理入境手续；捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续，海关凭许可证验放、监管。"
     methods := [.literal]
     conclusion := "境外财产须办理入境手续。受许可证管理时另办申领，申请本身不能代替许可证。"
     scopeNote := "限境外捐赠入境。未确认境外身份时不判其他情形的手续。"
     externalFacts := ["境外捐赠人、物品受许可证管理、已具备相应有效许可证。"] },
   fun overseas controlled permit =>
     if overseas = .established then
       (.established, controlled, controlled.and permit)
     else (.undetermined, .undetermined, .undetermined)⟩

/-- 境外捐赠须办入境手续，许可证管理决定申领义务，凭证验放另核持证。 -/
theorem entry_status (overseas controlled permit : FactStatus) :
    entry.expected overseas controlled permit =
      match overseas, controlled with
      | .established, .established => (.established, .established, permit)
      | .established, .negated => (.established, .negated, .negated)
      | .established, .undetermined => (.established, .undetermined,
          if permit = .negated then .negated else .undetermined)
      | _, _ => (.undetermined, .undetermined, .undetermined) := by
  cases overseas <;> cases controlled <;> cases permit <;> decide

theorem permit_iff (o c p : FactStatus) :
    (entry.expected o c p).2.2 = .established ↔
      o = .established ∧ c = .established ∧ p = .established := by
  cases o <;> simp [entry, FactStatus.and_eq_established_iff]

theorem entry_without_license_duty (p : FactStatus) :
    entry.expected .established .negated p = (.established, .negated, .negated) ∧
    entry.expected .established .established .undetermined =
      (.established, .established, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-- 对捐赠人关于受赠财产使用或管理的查询，区分答复义务和已查明的未如实答复。 -/
@[legal_model] def inquiry :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 21 "1"
        "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议。对于捐赠人的查询，受赠人应当如实答复。"
     methods := [.literal]
     conclusion := "捐赠人就使用或管理任一事项查询即须如实答复，无须先证明擅改用途。"
     scopeNote := "只查答复，不从查询权推出投诉权。"
     externalFacts := ["查询者为捐赠人、查询使用、查询管理、受赠人已如实答复。"] },
   fun donor use management truthful =>
     if donor = .established then
       let duty := use.or management
       (duty, duty.and truthful.not)
     else (.undetermined, .undetermined)⟩

/-- 捐赠人查询使用或管理情况即须答复，违反义务还须核实未如实答复。 -/
theorem inquiry_status (donor use management truthful : FactStatus) :
    inquiry.expected donor use management truthful =
      match donor with
      | .established => (.any [use, management], .all [.any [use, management], truthful.not])
      | _ => (.undetermined, .undetermined) := by
  cases donor <;> simp [inquiry, FactStatus.any, FactStatus.or_negated, FactStatus.all, FactStatus.and_established]

theorem reply_failure_iff (d u m t : FactStatus) :
    (inquiry.expected d u m t).2 = .established ↔
      d = .established ∧ (u = .established ∨ m = .established) ∧ t = .negated := by
  cases d <;> cases t <;> simp [inquiry, FactStatus.and_eq_established_iff, either, FactStatus.not]

example : inquiry.expected .established .negated .established .undetermined =
    (.established, .undetermined) := by decide

/-- 同一次擅改的处置。两项改变指擅改事实。若同一行为既有许可又认定擅改，证据冲突。
拒绝指经有权部门责令后拒不改正，征求意见指拒绝之后、移交之前的程序。
候选管理人的宗旨比对由外部核实。 -/
@[legal_model] structure Change where
  recipient : FactStatus
  permission : FactStatus
  nature : FactStatus
  purpose : FactStatus
  refusedAfterOrder : FactStatus
  consultedAfterRefusal : FactStatus
  candidate : Recipient → FactStatus
  sameOrSimilarAim : FactStatus

/-- 依次为有关部门责令改正并警告的事由，以及政府交给该候选人管理的条件。
未核实受赠人身份时不对其作处置判断。 -/
@[legal_model] def response : LegalModel (Change → FactStatus × FactStatus) :=
  ⟨{ source := conduct.reading.source.atPosition 28 "1"
        "受赠人未征得捐赠人的许可，擅自改变捐赠财产的性质、用途的，由县级以上人民政府有关部门责令改正，给予警告。拒不改正的，经征求捐赠人的意见，由县级以上人民政府将捐赠财产交由与其宗旨相同或者相似的公益性社会团体或者公益性非营利的事业单位管理。"
     methods := [.literal, .systematic]
     conclusion := "未获许可擅改性质或用途触发县级以上人民政府有关部门责令改正并警告。拒不改正后须征求捐赠人意见，由县级以上人民政府交给适格且宗旨相同或相似者管理。"
     scopeNote := "许可与征求意见分属不同阶段。不判断处罚裁量、实际管辖或宗旨比较对象。"
     supporting := [⟨recipients.reading.source, .relatedProvision, "接管者的两类主体资格沿用本法第10条。"⟩]
     externalFacts := ["受赠人身份、许可、擅改事实、拒改及征求意见的先后、接管资格与宗旨。"] },
   fun c =>
     if c.recipient = .established ∧
        ¬(c.permission = .established ∧ (c.nature.or c.purpose) = .established) then
       let cause := c.permission.not.and (c.nature.or c.purpose)
       (cause, cause.and (c.refusedAfterOrder.and (c.consultedAfterRefusal.and
         ((ordinary.expected c.candidate).and c.sameOrSimilarAim))))
     else (.undetermined, .undetermined)⟩

/-- 擅改性质或用途可触发责改警告，移交另须拒改、征求意见、接管资格及宗旨相同或相似。 -/
theorem response_status (c : Change) :
    response.expected c =
      if c.recipient ≠ .established ∨
          (c.permission = .established ∧ (c.nature = .established ∨ c.purpose = .established)) then
        (.undetermined, .undetermined)
      else
        let changed := FactStatus.any [c.nature, c.purpose]
        (.all [c.permission.not, changed],
         .all [c.permission.not, changed, c.refusedAfterOrder, c.consultedAfterRefusal,
           ordinary.expected c.candidate, c.sameOrSimilarAim]) := by
  have assoc (x y z : FactStatus) : (x.and y).and z = x.and (y.and z) := by
    cases x <;> cases y <;> cases z <;> decide
  simp [response, FactStatus.or_eq_established_iff, FactStatus.any, FactStatus.or_negated, FactStatus.all, FactStatus.and_established, assoc]
  split <;> split <;> grind

theorem correction_iff (c : Change) :
    (response.expected c).1 = .established ↔
      c.recipient = .established ∧ c.permission = .negated ∧
      (c.nature = .established ∨ c.purpose = .established) := by
  cases h : c.recipient <;> cases k : c.permission <;>
    simp [response, h, k, FactStatus.not, FactStatus.and_eq_established_iff, either]
  split <;> simp [FactStatus.and]

theorem transfer_iff (c : Change) :
    (response.expected c).2 = .established ↔
      (response.expected c).1 = .established ∧ c.refusedAfterOrder = .established ∧
      c.consultedAfterRefusal = .established ∧
      (c.candidate .publicGroup = .established ∨ c.candidate .nonprofitInstitution = .established) ∧
      c.sameOrSimilarAim = .established := by
  simp only [response]
  split <;> simp [FactStatus.and_eq_established_iff, ordinary_iff]

/-- 仅擅改用途、已拒改且候选人适格时，缺少征求意见的证据仍不能确认移交条件。 -/
theorem consultation_matters (heard : FactStatus) :
    response.expected ⟨.established, .negated, .negated, .established, .established, heard,
      (fun | .publicGroup => .negated | .nonprofitInstitution => .established), .established⟩ =
      (.established, heard) := by
  cases heard <;> decide

example (c : Change) : response.expected { c with recipient := .negated } =
    (.undetermined, .undetermined) := by rfl

example (c : Change) : response.expected
    { c with recipient := .established, permission := .established, nature := .established } =
    (.undetermined, .undetermined) := by rfl

-- 防止资格、机关引用及程序条款在重排时错位。
example :
    groupRef.referent .publicGroup = some (.organizationType Constitution.IndependentPowers.socialGroupType) ∧
    bodyRefs.referent (.localGov, .county) = some (.organizationType localGovernmentType) ∧
    bodyRefs.referent (.centralGov, .aboveCounty) = some (.organization OrganizationAuthority.stateCouncilOrgId) := by
  decide

example :
    ([conduct.reading, recipients.reading, publicBodies.reading, acceptance.reading,
      disposition.reading, performance.reading, naming.reading, entry.reading, inquiry.reading,
      response.reading].map fun r => (r.source.provision.article, r.source.provision.paragraph)) =
      [(4,"1"), (10,"1"), (11,"1"), (11,"1"), (11,"2"), (12,"2"), (14,"1"), (15,"1"),
       (21,"1"), (28,"1")] ∧
    (recipients.reading.supporting.map fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(10,"2"), (10,"3")] := by decide

/-! ## 第12条第1款、第15条第2款与第16条补齐建模 -/

/-- 第12条第1款核验输入：捐赠协议要素约定与捐赠人自主决定权。 -/
@[legal_model] structure Art12AgreementCase where
  donor : FactStatus
  donee : FactStatus
  specifiesKind : FactStatus
  specifiesQuality : FactStatus
  specifiesQuantity : FactStatus
  specifiesPurpose : FactStatus
  donorDecidesQuantity : FactStatus
  donorDecidesPurpose : FactStatus
  donorDecidesManner : FactStatus
  deriving DecidableEq, Repr

/-- 第12条第1款核验结果：协议要素齐备性与捐赠人自主决定权落实情况。 -/
@[legal_model] structure Art12AgreementOutcome where
  agreementTermsComplete : FactStatus
  donorDiscretionRespected : FactStatus
  deriving DecidableEq, Repr

/-- 第12条第1款：捐赠人可以与受赠人就种类、质量、数量和用途等订立捐赠协议，并有权决定捐赠的数量、用途和方式。 -/
@[legal_model] def agreementAndDiscretion :
    LegalModel (Art12AgreementCase → Art12AgreementOutcome) :=
  LegalModel.literal
    (conduct.reading.source.atPosition (.ordinary 12) "1"
      "捐赠人可以与受赠人就捐赠财产的种类、质量、数量和用途等内容订立捐赠协议。捐赠人有权决定捐赠的数量、用途和方式。")
    "订立捐赠协议属许可权利，协议要素涵盖种类、质量、数量和用途；捐赠人自主决定捐赠数量、用途和方式的权利独立核验。"
    "未核实捐赠人身份时两项均保持未决；未订立书面协议不影响捐赠人自主决定权。"
    (fun c =>
      match c.donor with
      | .established =>
          ⟨FactStatus.all
             [c.donee, c.specifiesKind, c.specifiesQuality, c.specifiesQuantity, c.specifiesPurpose],
           FactStatus.all
             [c.donorDecidesQuantity, c.donorDecidesPurpose, c.donorDecidesManner]⟩
      | _ => ⟨.undetermined, .undetermined⟩)
    (externalFacts := ["捐赠人与受赠人身份、协议四项内容约定及捐赠人对数量、用途和方式的决定权是否受尊重。"])

theorem agreement_discretion_status (c : Art12AgreementCase) :
    agreementAndDiscretion.expected c =
      (match c.donor with
        | .established =>
            ⟨FactStatus.all
               [c.donee, c.specifiesKind, c.specifiesQuality, c.specifiesQuantity, c.specifiesPurpose],
             FactStatus.all
               [c.donorDecidesQuantity, c.donorDecidesPurpose, c.donorDecidesManner]⟩
        | _ => ⟨.undetermined, .undetermined⟩) := by
  rfl

theorem agreement_discretion_iff (c : Art12AgreementCase) :
    ((agreementAndDiscretion.expected c).agreementTermsComplete = .established ↔
      c.donor = .established ∧ c.donee = .established ∧ c.specifiesKind = .established ∧
      c.specifiesQuality = .established ∧ c.specifiesQuantity = .established ∧
      c.specifiesPurpose = .established) ∧
    ((agreementAndDiscretion.expected c).donorDiscretionRespected = .established ↔
      c.donor = .established ∧ c.donorDecidesQuantity = .established ∧
      c.donorDecidesPurpose = .established ∧ c.donorDecidesManner = .established) := by
  cases c with
  | mk d dn k q qty p dq dp dm =>
    cases d <;> simp [agreementAndDiscretion, LegalModel.literal, FactStatus.all_eq_established_iff]

/-- 第15条第2款核验输入：华侨向境内捐赠时县级以上人民政府侨务部门协助入境与项目实施帮助。 -/
@[legal_model] structure Art15OverseasChineseCase where
  isOverseasChineseDonor : FactStatus
  donatesToDomestic : FactStatus
  isOverseasAffairsDept : FactStatus
  govLevel : Option Level
  deriving DecidableEq

/-- 第15条第2款：华侨向境内捐赠的，县级以上人民政府侨务部门可以协助办理有关入境手续并为实施捐赠项目提供帮助。 -/
@[legal_model] def overseasChineseEntryAssistance :
    LegalModel (Art15OverseasChineseCase → FactStatus) :=
  LegalModel.literal
    (conduct.reading.source.atPosition (.ordinary 15) "2"
      "华侨向境内捐赠的，县级以上人民政府侨务部门可以协助办理有关入境手续，为捐赠人实施捐赠项目提供帮助。")
    "须同时具备华侨向境内捐赠、主体为侨务部门且所属人民政府达到县级以上；低于县级排除，层级不明保持未决。"
    "本款属许可协助权限，不替代第15条第1款受赠人自身办理入境与许可证手续的义务。"
    (fun c =>
      let levelOk := match c.govLevel with
        | some .county | some .aboveCounty => .established
        | some .belowCounty => .negated
        | none => .undetermined
      FactStatus.all
        [c.isOverseasChineseDonor, c.donatesToDomestic, c.isOverseasAffairsDept, levelOk])
    (externalFacts := ["捐赠人华侨身份、向境内捐赠事实、部门侨务职能及所属政府层级。"])

theorem overseas_chinese_assistance_iff (c : Art15OverseasChineseCase) :
    overseasChineseEntryAssistance.expected c = .established ↔
      c.isOverseasChineseDonor = .established ∧ c.donatesToDomestic = .established ∧
      c.isOverseasAffairsDept = .established ∧
      (c.govLevel = some .county ∨ c.govLevel = some .aboveCounty) := by
  cases c with
  | mk oc dom dept lv =>
    cases lv with
    | none => simp [overseasChineseEntryAssistance, LegalModel.literal, FactStatus.all_eq_established_iff]
    | some l =>
      cases l <;> simp [overseasChineseEntryAssistance, LegalModel.literal, FactStatus.all_eq_established_iff]

theorem overseas_chinese_county_boundary :
    overseasChineseEntryAssistance.expected ⟨.established, .established, .established, some .belowCounty⟩ = .negated ∧
    overseasChineseEntryAssistance.expected ⟨.established, .established, .established, some .county⟩ = .established ∧
    overseasChineseEntryAssistance.expected ⟨.established, .established, .established, some .aboveCounty⟩ = .established ∧
    overseasChineseEntryAssistance.expected ⟨.established, .established, .established, none⟩ = .undetermined := by
  decide

/-- 第16条核验输入：受赠人接受捐赠后的收据出具、登记造册与妥善保管义务。 -/
@[legal_model] structure Art16ReceiptCustodyCase where
  acceptedDonation : FactStatus
  issuedLawfulValidReceipt : FactStatus
  registeredInInventory : FactStatus
  properlySafeguarded : FactStatus
  deriving DecidableEq, Repr

/-- 第16条：受赠人接受捐赠后，应当向捐赠人出具合法、有效的收据，将受赠财产登记造册，妥善保管。 -/
@[legal_model] def receiptAndCustody : LegalModel (Art16ReceiptCustodyCase → FactStatus) :=
  LegalModel.literal
    (conduct.reading.source.atPosition (.ordinary 16) "1"
      "受赠人接受捐赠后，应当向捐赠人出具合法、有效的收据，将受赠财产登记造册，妥善保管。")
    "受赠人接受捐赠后，出具合法有效收据、登记造册与妥善保管三项义务须同时满足，缺一即不合本条要求。"
    "尚未接受捐赠或是否接受未决时返回未决，不预先认定违反受赠后义务。"
    (fun c =>
      match c.acceptedDonation with
      | .established =>
          FactStatus.all [c.issuedLawfulValidReceipt, c.registeredInInventory, c.properlySafeguarded]
      | _ => .undetermined)
    (externalFacts := ["是否已接受捐赠、收据合法有效性、受赠财产登记造册及妥善保管事实。"])

theorem receipt_and_custody_iff (c : Art16ReceiptCustodyCase) :
    receiptAndCustody.expected c = .established ↔
      c.acceptedDonation = .established ∧ c.issuedLawfulValidReceipt = .established ∧
      c.registeredInInventory = .established ∧ c.properlySafeguarded = .established := by
  cases c with
  | mk acc rec reg safe =>
    cases acc <;> simp [receiptAndCustody, LegalModel.literal, FactStatus.all_eq_established_iff]

theorem receipt_and_custody_full_spec (c : Art16ReceiptCustodyCase) :
    receiptAndCustody.expected c =
      (match c.acceptedDonation with
        | .established =>
            FactStatus.all [c.issuedLawfulValidReceipt, c.registeredInInventory, c.properlySafeguarded]
        | _ => .undetermined) ∧
    receiptAndCustody.expected ⟨.negated, .negated, .negated, .negated⟩ = .undetermined ∧
    receiptAndCustody.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 逐条机器核验投影（第4、10、11、12、14、15、16、21、28条） -/

@[legal_model, legal_non_action] inductive AcceptanceNormClause where
  | art4p1VoluntaryPrinciple
  | art4p1AntiApportionmentAndProfit
  | art10p1QualifiedDonees
  | art10p2SocialGroupDef
  | art10p3NonprofitInstitutionDef
  | art11p1GovAcceptance
  | art11p2GovDisposition
  | art12p1AgreementOption
  | art12p1DonorDiscretion
  | art12p2AgreementPerformance
  | art14p1InscriptionMemorial
  | art14p1ProjectNamingApproval
  | art15p1OverseasEntryProcedure
  | art15p1ControlledGoodsPermit
  | art15p1CustomsRelease
  | art15p2OverseasChineseHelp
  | art16p1ReceiptRegisterCustody
  | art21p1DonorInquiryRight
  | art21p1DoneeTruthfulReply
  | art28p1UnauthorizedChangeWarning
  | art28p1RefusalTransferManagement
  deriving DecidableEq, Repr

@[legal_model] def art4p1PrincipleModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 4) "1"
    "捐赠应当是自愿和无偿的，禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动。").literalModel
    "第4条前半句确立捐赠的自愿与无偿原则（上游结构化抽取引文未覆盖该前半句，本项保留逐字原文映射）。"
    "仅绑定第4条前半句逐字原文映射，与后半句禁止条款投影分离。"
    [.art4p1VoluntaryPrinciple]

@[legal_model] def art4p1PrincipleMapping : EnumerationMapping art4p1PrincipleModel :=
  art4p1PrincipleModel.mapSingleExplicit "捐赠应当是自愿和无偿的" [.art4p1VoluntaryPrinciple]

@[legal_model] def art4p1BanModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 4) "1"
    "禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动。").literalModel
    "任何组织和个人禁止强行摊派或变相摊派，不得以捐赠为名从事营利活动。"
    "仅核对第4条后半句禁止条款。"
    [.art4p1AntiApportionmentAndProfit]

@[legal_model] def art4p1BanMapping : EnumerationMapping art4p1BanModel :=
  art4p1BanModel.mapSingleExplicit "禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动"
    [.art4p1AntiApportionmentAndProfit]

@[norm_projection] def art4p1BanProjection : EnumerationProjection art4p1BanModel :=
  art4p1BanMapping.statement .prohibition "任何组织和个人"
    (decode := art4p1BanMapping.decodeExact
      "禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动"
      "禁止强行摊派或者变相摊派，不得以捐赠为名从事营利活动")

@[legal_model] def art10p1Model : LegalModel (List AcceptanceNormClause) :=
  recipients.reading.source.literalModel
    "公益性社会团体和公益性非营利的事业单位可以依照本法接受捐赠。"
    "仅核对第10条第1款。"
    [.art10p1QualifiedDonees]

@[legal_model] def art10p1Mapping : EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit "公益性社会团体和公益性非营利的事业单位可以依照本法接受捐赠"
    [.art10p1QualifiedDonees]

@[norm_projection] def art10p1Projection : EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .permission "公益性社会团体和公益性非营利的事业单位"
    (decode := art10p1Mapping.decodeExact
      "可以依照本法接受捐赠"
      "公益性社会团体和公益性非营利的事业单位可以依照本法接受捐赠")

@[legal_model] def art10p2Model : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 10) "2"
    "本法所称公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体。").literalModel
    "第10条第2款界定公益性社会团体的法定构成要件与例示范围。"
    "仅核对第10条第2款。"
    [.art10p2SocialGroupDef]

@[legal_model] def art10p2Mapping : EnumerationMapping art10p2Model :=
  art10p2Model.mapSingleExplicit
    "本法所称公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体"
    [.art10p2SocialGroupDef]

@[norm_projection] def art10p2Projection : EnumerationProjection art10p2Model :=
  art10p2Mapping.statement .composition "本法"
    (decode := art10p2Mapping.decodeExact
      "公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体"
      "本法所称公益性社会团体是指依法成立的，以发展公益事业为宗旨的基金会、慈善组织等社会团体")

@[legal_model] def art10p3Model : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 10) "3"
    "本法所称公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等。").literalModel
    "第10条第3款界定公益性非营利事业单位的法定构成要件与例示范围。"
    "仅核对第10条第3款。"
    [.art10p3NonprofitInstitutionDef]

@[legal_model] def art10p3Mapping : EnumerationMapping art10p3Model :=
  art10p3Model.mapSingleExplicit
    "本法所称公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等"
    [.art10p3NonprofitInstitutionDef]

@[norm_projection] def art10p3Projection : EnumerationProjection art10p3Model :=
  art10p3Mapping.statement .composition "本法"
    (decode := art10p3Mapping.decodeExact
      "公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等"
      "本法所称公益性非营利的事业单位是指依法成立的，从事公益事业的不以营利为目的的教育机构、科学研究机构、医疗卫生机构、社会公共文化机构、社会公共体育机构和社会福利机构等")

@[legal_model] def art11p1Model : LegalModel (List AcceptanceNormClause) :=
  acceptance.reading.source.literalModel
    "发生自然灾害时或境外捐赠人要求县级以上人民政府及其部门受赠时，该机关可以接受并依法管理捐赠财产。"
    "仅核对第11条第1款。"
    [.art11p1GovAcceptance]

@[legal_model] def art11p1Mapping : EnumerationMapping art11p1Model :=
  art11p1Model.mapSingleExplicit
    "在发生自然灾害时或者境外捐赠人要求县级以上人民政府及其部门作为受赠人时，县级以上人民政府及其部门可以接受捐赠，并依照本法的有关规定对捐赠财产进行管理"
    [.art11p1GovAcceptance]

@[norm_projection] def art11p1Projection : EnumerationProjection art11p1Model :=
  art11p1Mapping.statement .permission "县级以上人民政府及其部门"
    (decode := art11p1Mapping.decodeExact
      "可以接受捐赠，并依照本法的有关规定对捐赠财产进行管理"
      "在发生自然灾害时或者境外捐赠人要求县级以上人民政府及其部门作为受赠人时，县级以上人民政府及其部门可以接受捐赠，并依照本法的有关规定对捐赠财产进行管理")
    (prerequisites := ["在发生自然灾害时或者境外捐赠人要求县级以上人民政府及其部门作为受赠人时"])

@[legal_model] def art11p2Model : LegalModel (List AcceptanceNormClause) :=
  disposition.reading.source.literalModel
    "县级以上人民政府及其部门可转交受赠财产或按捐赠人意愿分发、兴办公益事业，但不得以本机关为受益对象。"
    "仅核对第11条第2款。"
    [.art11p2GovDisposition]

@[legal_model] def art11p2Mapping : EnumerationMapping art11p2Model :=
  art11p2Model.mapSingleExplicit
    "县级以上人民政府及其部门可以将受赠财产转交公益性社会团体或者公益性非营利的事业单位；也可以按照捐赠人的意愿分发或者兴办公益事业，但是不得以本机关为受益对象"
    [.art11p2GovDisposition]

@[norm_projection] def art11p2Projection : EnumerationProjection art11p2Model :=
  art11p2Mapping.statement .permission "县级以上人民政府及其部门"
    (decode := art11p2Mapping.decodeExact
      "可以将受赠财产转交公益性社会团体或者公益性非营利的事业单位；也可以按照捐赠人的意愿分发或者兴办公益事业"
      "县级以上人民政府及其部门可以将受赠财产转交公益性社会团体或者公益性非营利的事业单位；也可以按照捐赠人的意愿分发或者兴办公益事业，但是不得以本机关为受益对象")
    (exceptions := ["不得以本机关为受益对象"])

@[legal_model] def art12p1OptionModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 12) "1"
    "捐赠人可以与受赠人就捐赠财产的种类、质量、数量和用途等内容订立捐赠协议。").literalModel
    "捐赠人可以与受赠人就种类、质量、数量和用途等内容订立捐赠协议。"
    "仅核对第12条第1款前句。"
    [.art12p1AgreementOption]

@[legal_model] def art12p1OptionMapping : EnumerationMapping art12p1OptionModel :=
  art12p1OptionModel.mapSingleExplicit
    "捐赠人可以与受赠人就捐赠财产的种类、质量、数量和用途等内容订立捐赠协议"
    [.art12p1AgreementOption]

@[norm_projection] def art12p1OptionProjection : EnumerationProjection art12p1OptionModel :=
  art12p1OptionMapping.statement .permission "捐赠人"
    (decode := art12p1OptionMapping.decodeExact
      "可以与受赠人就捐赠财产的种类、质量、数量和用途等内容订立捐赠协议"
      "捐赠人可以与受赠人就捐赠财产的种类、质量、数量和用途等内容订立捐赠协议")

@[legal_model] def art12p1DiscretionModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 12) "1"
    "捐赠人有权决定捐赠的数量、用途和方式。").literalModel
    "捐赠人有权决定捐赠的数量、用途和方式。"
    "仅核对第12条第1款后句。"
    [.art12p1DonorDiscretion]

@[legal_model] def art12p1DiscretionMapping : EnumerationMapping art12p1DiscretionModel :=
  art12p1DiscretionModel.mapSingleExplicit
    "捐赠人有权决定捐赠的数量、用途和方式"
    [.art12p1DonorDiscretion]

@[norm_projection] def art12p1DiscretionProjection : EnumerationProjection art12p1DiscretionModel :=
  art12p1DiscretionMapping.statement .right "捐赠人"
    (decode := art12p1DiscretionMapping.decodeExact
      "有权决定捐赠的数量、用途和方式"
      "捐赠人有权决定捐赠的数量、用途和方式")

@[legal_model] def art12p2Model : LegalModel (List AcceptanceNormClause) :=
  performance.reading.source.literalModel
    "捐赠人应当依法履行捐赠协议，按约定期限和方式转移捐赠财产给受赠人。"
    "仅核对第12条第2款。"
    [.art12p2AgreementPerformance]

@[legal_model] def art12p2Mapping : EnumerationMapping art12p2Model :=
  art12p2Model.mapSingleExplicit
    "捐赠人应当依法履行捐赠协议，按照捐赠协议约定的期限和方式将捐赠财产转移给受赠人"
    [.art12p2AgreementPerformance]

@[norm_projection] def art12p2Projection : EnumerationProjection art12p2Model :=
  art12p2Mapping.statement .duty "捐赠人"
    (decode := art12p2Mapping.decodeExact
      "应当依法履行捐赠协议，按照捐赠协议约定的期限和方式将捐赠财产转移给受赠人"
      "捐赠人应当依法履行捐赠协议，按照捐赠协议约定的期限和方式将捐赠财产转移给受赠人")
    (prerequisites := ["订立捐赠协议"])
    (proceduralTiming := some "按照捐赠协议约定的期限")

@[legal_model] def art14p1InscriptionModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 14) "1"
    "捐赠人对于捐赠的公益事业工程项目可以留名纪念；").literalModel
    "捐赠人对于捐赠的公益事业工程项目可以留名纪念。"
    "仅核对第14条第1款前句。"
    [.art14p1InscriptionMemorial]

@[legal_model] def art14p1InscriptionMapping : EnumerationMapping art14p1InscriptionModel :=
  art14p1InscriptionModel.mapSingleExplicit
    "捐赠人对于捐赠的公益事业工程项目可以留名纪念"
    [.art14p1InscriptionMemorial]

@[norm_projection] def art14p1InscriptionProjection : EnumerationProjection art14p1InscriptionModel :=
  art14p1InscriptionMapping.statement .permission "捐赠人"
    (decode := art14p1InscriptionMapping.decodeExact
      "对于捐赠的公益事业工程项目可以留名纪念"
      "捐赠人对于捐赠的公益事业工程项目可以留名纪念")
    (prerequisites := ["捐赠人捐赠公益事业工程项目"])

@[legal_model] def art14p1NamingModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 14) "1"
    "捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目，可以由捐赠人提出工程项目的名称，报县级以上人民政府批准。").literalModel
    "单独捐赠或主要由捐赠人出资兴建的工程项目，可由捐赠人提出名称并报县级以上人民政府批准。"
    "仅核对第14条第1款后句。"
    [.art14p1ProjectNamingApproval]

@[legal_model] def art14p1NamingMapping : EnumerationMapping art14p1NamingModel :=
  art14p1NamingModel.mapSingleExplicit
    "捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目，可以由捐赠人提出工程项目的名称，报县级以上人民政府批准"
    [.art14p1ProjectNamingApproval]

@[norm_projection] def art14p1NamingProjection : EnumerationProjection art14p1NamingModel :=
  art14p1NamingMapping.statement .permission "捐赠人"
    (decode := art14p1NamingMapping.decodeExact
      "可以由捐赠人提出工程项目的名称，报县级以上人民政府批准"
      "捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目，可以由捐赠人提出工程项目的名称，报县级以上人民政府批准")
    (prerequisites := ["捐赠人单独捐赠的工程项目或者主要由捐赠人出资兴建的工程项目"])

@[legal_model] def art15p1EntryModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 15) "1"
    "境外捐赠人捐赠的财产，由受赠人按照国家有关规定办理入境手续；").literalModel
    "境外捐赠财产由受赠人依国家有关规定办理入境手续。"
    "仅核对第15条第1款前句。"
    [.art15p1OverseasEntryProcedure]

@[legal_model] def art15p1EntryMapping : EnumerationMapping art15p1EntryModel :=
  art15p1EntryModel.mapSingleExplicit
    "境外捐赠人捐赠的财产，由受赠人按照国家有关规定办理入境手续"
    [.art15p1OverseasEntryProcedure]

@[norm_projection] def art15p1EntryProjection : EnumerationProjection art15p1EntryModel :=
  art15p1EntryMapping.statement .duty "受赠人"
    (decode := art15p1EntryMapping.decodeExact
      "按照国家有关规定办理入境手续"
      "境外捐赠人捐赠的财产，由受赠人按照国家有关规定办理入境手续")
    (prerequisites := ["境外捐赠人捐赠的财产"])

@[legal_model] def art15p1PermitModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 15) "1"
    "捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续，海关凭许可证验放、监管。").literalModel
    "捐赠实行许可证管理的物品由受赠人按照国家有关规定办理许可证申领手续。"
    "仅核对第15条第1款后句中上游已抽取的受赠人申领许可证义务；末分句海关凭许可证验放、监管另保留未投影逐字原文映射。"
    [.art15p1ControlledGoodsPermit]

@[legal_model] def art15p1PermitMapping : EnumerationMapping art15p1PermitModel :=
  art15p1PermitModel.mapSingleExplicit
    "捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续"
    [.art15p1ControlledGoodsPermit]

@[norm_projection] def art15p1PermitProjection : EnumerationProjection art15p1PermitModel :=
  art15p1PermitMapping.statement .duty "受赠人"
    (decode := art15p1PermitMapping.decodeExact
      "按照国家有关规定办理许可证申领手续"
      "捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续")
    (prerequisites := ["捐赠实行许可证管理的物品"])

@[legal_model] def art15p1CustomsReleaseModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 15) "1"
    "捐赠实行许可证管理的物品，由受赠人按照国家有关规定办理许可证申领手续，海关凭许可证验放、监管。").literalModel
    "第15条第1款末分句规定海关凭许可证验放、监管（上游结构化字段未单独抽取该海关监管分句，保留未投影逐字原文映射）。"
    "仅绑定第15条第1款末分句逐字原文映射，不掩盖上游结构化抽取漏项。"
    [.art15p1CustomsRelease]

@[legal_model] def art15p1CustomsReleaseMapping : EnumerationMapping art15p1CustomsReleaseModel :=
  art15p1CustomsReleaseModel.mapSingleExplicit
    "海关凭许可证验放、监管"
    [.art15p1CustomsRelease]

@[legal_model] def art15p2Model : LegalModel (List AcceptanceNormClause) :=
  overseasChineseEntryAssistance.reading.source.literalModel
    "华侨向境内捐赠的，县级以上人民政府侨务部门可协助办理入境手续并为实施项目提供帮助。"
    "仅核对第15条第2款。"
    [.art15p2OverseasChineseHelp]

@[legal_model] def art15p2Mapping : EnumerationMapping art15p2Model :=
  art15p2Model.mapSingleExplicit
    "华侨向境内捐赠的，县级以上人民政府侨务部门可以协助办理有关入境手续，为捐赠人实施捐赠项目提供帮助"
    [.art15p2OverseasChineseHelp]

@[norm_projection] def art15p2Projection : EnumerationProjection art15p2Model :=
  art15p2Mapping.statement .permission "县级以上人民政府侨务部门"
    (decode := art15p2Mapping.decodeExact
      "可以协助办理有关入境手续，为捐赠人实施捐赠项目提供帮助"
      "华侨向境内捐赠的，县级以上人民政府侨务部门可以协助办理有关入境手续，为捐赠人实施捐赠项目提供帮助")
    (prerequisites := ["华侨向境内捐赠的"])

@[legal_model] def art16p1Model : LegalModel (List AcceptanceNormClause) :=
  receiptAndCustody.reading.source.literalModel
    "受赠人接受捐赠后，应当出具合法有效收据，登记造册，妥善保管。"
    "仅核对第16条第1款。"
    [.art16p1ReceiptRegisterCustody]

@[legal_model] def art16p1Mapping : EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit
    "受赠人接受捐赠后，应当向捐赠人出具合法、有效的收据，将受赠财产登记造册，妥善保管"
    [.art16p1ReceiptRegisterCustody]

@[norm_projection] def art16p1Projection : EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .duty "受赠人"
    (decode := art16p1Mapping.decodeExact
      "向捐赠人出具合法、有效的收据，将受赠财产登记造册，妥善保管"
      "受赠人接受捐赠后，应当向捐赠人出具合法、有效的收据，将受赠财产登记造册，妥善保管")
    (prerequisites := ["受赠人接受捐赠后"])
    (proceduralTiming := some "接受捐赠后")

@[legal_model] def art21p1InquiryModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 21) "1"
    "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议。").literalModel
    "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议。"
    "仅核对第21条第1款前句。"
    [.art21p1DonorInquiryRight]

@[legal_model] def art21p1InquiryMapping : EnumerationMapping art21p1InquiryModel :=
  art21p1InquiryModel.mapSingleExplicit
    "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议"
    [.art21p1DonorInquiryRight]

@[norm_projection] def art21p1InquiryProjection : EnumerationProjection art21p1InquiryModel :=
  art21p1InquiryMapping.statement .right "捐赠人"
    (decode := art21p1InquiryMapping.decodeExact
      "有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议"
      "捐赠人有权向受赠人查询捐赠财产的使用、管理情况，并提出意见和建议")

@[legal_model] def art21p1ReplyModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 21) "1"
    "对于捐赠人的查询，受赠人应当如实答复。").literalModel
    "对于捐赠人的查询，受赠人应当如实答复。"
    "仅核对第21条第1款后句。"
    [.art21p1DoneeTruthfulReply]

@[legal_model] def art21p1ReplyMapping : EnumerationMapping art21p1ReplyModel :=
  art21p1ReplyModel.mapSingleExplicit
    "对于捐赠人的查询，受赠人应当如实答复"
    [.art21p1DoneeTruthfulReply]

@[norm_projection] def art21p1ReplyProjection : EnumerationProjection art21p1ReplyModel :=
  art21p1ReplyMapping.statement .duty "受赠人"
    (decode := art21p1ReplyMapping.decodeExact
      "对于捐赠人的查询，应当如实答复"
      "对于捐赠人的查询，受赠人应当如实答复")
    (prerequisites := ["捐赠人查询"])

@[legal_model] def art28p1WarningModel : LegalModel (List AcceptanceNormClause) :=
  (conduct.reading.source.atPosition (.ordinary 28) "1"
    "受赠人未征得捐赠人的许可，擅自改变捐赠财产的性质、用途的，由县级以上人民政府有关部门责令改正，给予警告。").literalModel
    "受赠人未经许可擅改捐赠财产性质或用途，由县级以上人民政府有关部门责令改正并给予警告，拒不改正可移交管理。"
    "仅核对第28条第1款上游抽取记录（上游引文止于首句，次句另见逐字原文映射）。"
    [.art28p1UnauthorizedChangeWarning]

@[legal_model] def art28p1WarningMapping : EnumerationMapping art28p1WarningModel :=
  art28p1WarningModel.mapSingleExplicit
    "受赠人未征得捐赠人的许可，擅自改变捐赠财产的性质、用途的，由县级以上人民政府有关部门责令改正，给予警告"
    [.art28p1UnauthorizedChangeWarning]

@[norm_projection] def art28p1WarningProjection : EnumerationProjection art28p1WarningModel :=
  art28p1WarningMapping.statement .penalty "受赠人"
    (decode := art28p1WarningMapping.decodeExact
      "由县级以上人民政府有关部门责令改正，给予警告；拒不改正的，经征求捐赠人的意见，由县级以上人民政府将捐赠财产交由与其宗旨相同或者相似的公益性社会团体或者公益性非营利的事业单位管理"
      "受赠人未征得捐赠人的许可，擅自改变捐赠财产的性质、用途的，由县级以上人民政府有关部门责令改正，给予警告")
    (prerequisites := ["未征得捐赠人的许可，擅自改变捐赠财产的性质、用途"])

@[legal_model] def art28p1TransferModel : LegalModel (List AcceptanceNormClause) :=
  response.reading.source.literalModel
    "第28条次句规定拒不改正时经征求捐赠人意见由县级以上人民政府移交管理（上游抽取引文未包含该句，保留逐字原文映射）。"
    "仅绑定第28条次句逐字原文映射。"
    [.art28p1RefusalTransferManagement]

@[legal_model] def art28p1TransferMapping : EnumerationMapping art28p1TransferModel :=
  art28p1TransferModel.mapSingleExplicit
    "拒不改正的，经征求捐赠人的意见，由县级以上人民政府将捐赠财产交由与其宗旨相同或者相似的公益性社会团体或者公益性非营利的事业单位管理"
    [.art28p1RefusalTransferManagement]

end CnLaw.Semantics.PublicWelfareDonation
