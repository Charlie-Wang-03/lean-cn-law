import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 学校及其他教育机构的手续、治理与法人资格
教育法第28、31、32条，2021-04-29 第三次修正，2021-04-30 施行。2026-12-29 核对教育部文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

每次只考察同一机构的同一事项。未知事实留待核实。手续齐备、负责人适格与取得法人资格分别判断。
-/

namespace CnLaw.Semantics.Administrative.Education.SchoolStatus
open CnLaw CnLaw.Organization

/-! ## 第28条 逐项识别漏办 -/

@[legal_source] def procedureText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 28) "1"
    "学校及其他教育机构的设立、变更和终止，应当按照国家有关规定办理审核、批准、注册或者备案手续。"

@[legal_model] structure Step where
  required : FactStatus
  completed : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def missing : LegalModel (Step → FactStatus) :=
  ⟨{ source := procedureText, methods := [.literal]
     conclusion := "国家有关规定要求办理该手续而未办理。"
     scopeNote := "只判断该项缺漏，不判断处分、民事效力或法人资格。"
     assumptions := ["已限定为学校或其他教育机构的一次设立、变更或终止。"]
     externalFacts := ["结合组织类别、适用规定及所处环节核定该手续是否应办、是否办妥。"] },
    fun s => s.required.and s.completed.not⟩

theorem missing_iff (s : Step) :
    (missing.expected s = .established ↔ s.required = .established ∧ s.completed = .negated) ∧
    (missing.expected s = .negated ↔ s.required = .negated ∨ s.completed = .established) := by
  simp only [missing, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def anyOmission : LegalModel (Step → Step → Step → Step → FactStatus) :=
  ⟨{ source := procedureText, methods := [.literal]
     conclusion := "审核、批准、注册、备案中至少有一项应办而未办。"
     scopeNote := "四项独立核对，不假设四项均必办或任办一项即可。"
     assumptions := ["同一事项逐项输入，不适用与未查明分开。"]
     externalFacts := ["审核、批准、注册和备案各自的要求及办理情况。"] },
    fun review approval registration filing =>
      (missing.expected review).or ((missing.expected approval).or
        ((missing.expected registration).or (missing.expected filing)))⟩

theorem any_omission_iff (a b c d : Step) :
    (anyOmission.expected a b c d = .established ↔
      missing.expected a = .established ∨ missing.expected b = .established ∨
      missing.expected c = .established ∨ missing.expected d = .established) ∧
    (anyOmission.expected a b c d = .negated ↔
      missing.expected a = .negated ∧ missing.expected b = .negated ∧
      missing.expected c = .negated ∧ missing.expected d = .negated) := by
  simp only [anyOmission, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

theorem registration_still_needed (done : FactStatus) :
    anyOmission.expected ⟨.negated, .negated⟩ ⟨.established, .established⟩
      ⟨.established, done⟩ ⟨.established, .established⟩ = done.not := by
  cases done <;> rfl

/-! ## 第31条 体制、任职与参与保障 -/

@[legal_model] def managementSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 31) "1"
       "学校及其他教育机构的举办者按照国家有关规定，确定其所举办的学校或者其他教育机构的管理体制。"
     methods := [.literal]
     conclusion := "由举办者按照国家有关规定确定管理体制。"
     scopeNote := "只审查管理体制确定这一事项。"
     assumptions := ["已确认举办关系及所涉学校或其他教育机构。"]
     externalFacts := ["作出决定的主体及决定是否符合国家有关规定。"] },
    fun bySponsor followsRules => bySponsor.and followsRules⟩

theorem management_iff (bySponsor followsRules : FactStatus) :
    (managementSystem.expected bySponsor followsRules = .established ↔
      bySponsor = .established ∧ followsRules = .established) ∧
    (managementSystem.expected bySponsor followsRules = .negated ↔
      bySponsor = .negated ∨ followsRules = .negated) := by
  simp only [managementSystem, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_source] def headText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 31) "2"
    "学校及其他教育机构的校长或者主要行政负责人必须由具有中华人民共和国国籍、在中国境内定居、并具备国家规定任职条件的公民担任，其任免按照国家有关规定办理。学校的教学及其他行政管理，由校长负责。"

@[legal_model] def qualifiedHead : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := headText, methods := [.literal]
     conclusion := "校长或主要行政负责人同时满足国籍、定居及任职条件。"
     scopeNote := "只核本款明列的任职要求，不据此认定任免合法。"
     assumptions := ["同一拟任人，已核适用本款。"]
     externalFacts := ["中华人民共和国国籍、中国境内定居、国家规定的任职条件。"] },
    fun citizen settled eligible => citizen.and (settled.and eligible)⟩

theorem head_iff (a b c : FactStatus) :
    (qualifiedHead.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (qualifiedHead.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) := by
  simp only [qualifiedHead, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def appointment : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := headText, methods := [.literal]
     conclusion := "任职条件与依规任命两项均满足。"
     scopeNote := "只核任命。免职另须依规，学校教学及其他行政管理由校长负责。"
     assumptions := ["同一人同一次任命，不把实际履职当作任命合规。"]
     externalFacts := ["三项任职条件与依国家有关规定办理任命的事实。"] },
    fun a b c regular => (qualifiedHead.expected a b c).and regular⟩

theorem appointment_iff (a b c regular : FactStatus) :
    (appointment.expected a b c regular = .established ↔
      qualifiedHead.expected a b c = .established ∧ regular = .established) ∧
    (appointment.expected a b c regular = .negated ↔
      qualifiedHead.expected a b c = .negated ∨ regular = .negated) := by
  simp only [appointment, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def participation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 31) "3"
       "学校及其他教育机构应当按照国家有关规定，通过以教师为主体的教职工代表大会等组织形式，保障教职工参与民主管理和监督。"
     methods := [.literal]
     conclusion := "通过合规组织形式保障教职工参与民主管理和监督。"
     scopeNote := "组织形式包括以教师为主体的教职工代表大会等，不限单一形式。"
     assumptions := ["同一学校或其他教育机构内的参与保障。"]
     externalFacts := ["组织形式是否符合国家有关规定、教职工参与民主管理及监督是否分别得到保障。"] },
    fun channel management oversight => channel.and (management.and oversight)⟩

theorem participation_iff (channel management oversight : FactStatus) :
    (participation.expected channel management oversight = .established ↔
      channel = .established ∧ management = .established ∧ oversight = .established) ∧
    (participation.expected channel management oversight = .negated ↔
      channel = .negated ∨ management = .negated ∨ oversight = .negated) := by
  simp only [participation, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 第32条 取得资格的时点及民事关系 -/

@[legal_source] def personText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 32) "1"
    "学校及其他教育机构具备法人条件的，自批准设立或者登记注册之日起取得法人资格。"

/-- 已排除发生、发生与否或日期未明、已查明日期。采用同一基准的日序。 -/
@[legal_auxiliary "编码事件发生及日期的证据状态，法律规定的取得事由在路径判断中另核。"]
inductive EventDate where
  | absent
  | unresolved
  | onDay (day : Nat)
  deriving Repr, DecidableEq

/-- 条件须在该路径对应事件的当日判断。 -/
@[legal_model] structure Route where
  applicable : FactStatus
  qualifiedOnEvent : FactStatus
  event : EventDate
  deriving Repr, DecidableEq

@[legal_model] def viaRoute : LegalModel (Route → Nat → FactStatus) :=
  ⟨{ source := personText, methods := [.literal]
     conclusion := "截至查询日，适用的取得事由已发生且发生时具备法人条件。"
     scopeNote := "只问是否已依此事由取得，日期未明而其他条件未排除时保留待定。"
     assumptions := ["批准设立、登记注册分两条路径输入。日期未明且与查询日的先后亦无法核实才用未明。"]
     externalFacts := ["适用的取得依据、事由当日的法人条件、事件与查询日的时间关系。"] },
    fun r t => r.applicable.and (r.qualifiedOnEvent.and (match r.event with
      | .absent => .negated
      | .unresolved => .undetermined
      | .onDay d => if d ≤ t then .established else .negated))⟩

theorem dated_route_iff (a q : FactStatus) (d t : Nat) :
    (viaRoute.expected ⟨a, q, .onDay d⟩ t = .established ↔
      a = .established ∧ q = .established ∧ d ≤ t) ∧
    (viaRoute.expected ⟨a, q, .onDay d⟩ t = .negated ↔
      a = .negated ∨ q = .negated ∨ t < d) := by
  by_cases h : d ≤ t
  · simp [viaRoute, h, Nat.not_lt.mpr h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]
  · simp [viaRoute, h, Nat.lt_of_not_ge h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem unresolved_route (a q : FactStatus) (t : Nat) :
    viaRoute.expected ⟨a, q, .absent⟩ t = .negated ∧
    (viaRoute.expected ⟨a, q, .unresolved⟩ t = .undetermined ↔
      a ≠ .negated ∧ q ≠ .negated) := by
  cases a <;> cases q <;> simp [viaRoute, FactStatus.and]

@[legal_model] def acquiredBy : LegalModel (Route → Route → Nat → FactStatus) :=
  ⟨{ source := personText, methods := [.literal]
     conclusion := "截至查询日，已有适用的批准设立或登记注册事由使该机构取得法人资格。"
     scopeNote := "不以备案代替登记，不机械取较早日期，不裁判当前是否仍然存续。"
     assumptions := ["两条路径限同一学校或其他教育机构，结合其类型核定取得事由。"]
     externalFacts := ["分别核定批准设立与登记注册两条路径的适用性、当日条件及日期。"] },
    fun approval registration t =>
      (viaRoute.expected approval t).or (viaRoute.expected registration t)⟩

theorem acquisition_iff (a b : Route) (t : Nat) :
    (acquiredBy.expected a b t = .established ↔
      viaRoute.expected a t = .established ∨ viaRoute.expected b t = .established) ∧
    (acquiredBy.expected a b t = .negated ↔
      viaRoute.expected a t = .negated ∧ viaRoute.expected b t = .negated) := by
  simp only [acquiredBy, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

theorem registration_day (t : Nat) :
    let approval : Route := ⟨.negated, .established, .onDay t⟩
    let registration : Route := ⟨.established, .established, .onDay (t + 1)⟩
    acquiredBy.expected approval registration t = .negated ∧
    acquiredBy.expected approval registration (t + 1) = .established := by
  have next : ¬ t + 1 ≤ t := by omega
  simp [acquiredBy, viaRoute, next, FactStatus.and, FactStatus.or]

@[legal_model] def institutionCivilScope : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 32) "2"
       "学校及其他教育机构在民事活动中依法享有民事权利，承担民事责任。"
     methods := [.literal]
     conclusion := "学校或其他教育机构在民事活动中依法享有民事权利、承担民事责任的适用范围。"
     scopeNote := "只确定本款所指主体及场景，不推定具体债权债务成立。"
     assumptions := ["以机构自身为所问主体，不替校办产业归责。"]
     externalFacts := ["机构身份以及是否参与该民事活动。"] },
    fun institution civilActivity => institution.and civilActivity⟩

theorem civil_scope_iff (institution civilActivity : FactStatus) :
    (institutionCivilScope.expected institution civilActivity = .established ↔
      institution = .established ∧ civilActivity = .established) ∧
    (institutionCivilScope.expected institution civilActivity = .negated ↔
      institution = .negated ∨ civilActivity = .negated) := by
  simp only [institutionCivilScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def stateOwnership : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 32) "3"
       "学校及其他教育机构中的国有资产属于国家所有。"
     methods := [.literal]
     conclusion := "学校及其他教育机构中的国有资产属于国家所有。"
     scopeNote := "不从占有、使用或学校性质反推特定资产为国有。"
     assumptions := ["仅问本款所涉资产的所有权规则是否适用。"]
     externalFacts := ["资产在机构中的归属关系与国有资产认定。"] },
    fun withinInstitution stateAsset => withinInstitution.and stateAsset⟩

theorem state_asset_iff (withinInstitution stateAsset : FactStatus) :
    (stateOwnership.expected withinInstitution stateAsset = .established ↔
      withinInstitution = .established ∧ stateAsset = .established) ∧
    (stateOwnership.expected withinInstitution stateAsset = .negated ↔
      withinInstitution = .negated ∨ stateAsset = .negated) := by
  simp only [stateOwnership, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def industryLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 32) "4"
       "学校及其他教育机构兴办的校办产业独立承担民事责任。"
     methods := [.literal]
     conclusion := "学校或其他教育机构兴办的校办产业独立承担民事责任。"
     scopeNote := "不代算具体赔偿额，不排除学校因自身其他行为承担责任。"
     assumptions := ["同一产业，所问为其自身民事责任的承担方式。"]
     externalFacts := ["校办产业属性与该机构的兴办关系。"] },
    fun schoolRun foundedByInstitution => schoolRun.and foundedByInstitution⟩

theorem industry_iff (schoolRun foundedByInstitution : FactStatus) :
    (industryLiability.expected schoolRun foundedByInstitution = .established ↔
      schoolRun = .established ∧ foundedByInstitution = .established) ∧
    (industryLiability.expected schoolRun foundedByInstitution = .negated ↔
      schoolRun = .negated ∨ foundedByInstitution = .negated) := by
  simp only [industryLiability, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem school_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [missing.reading.source.provision, anyOmission.reading.source.provision,
     managementSystem.reading.source.provision, qualifiedHead.reading.source.provision,
     appointment.reading.source.provision, participation.reading.source.provision,
     viaRoute.reading.source.provision, acquiredBy.reading.source.provision,
     institutionCivilScope.reading.source.provision, stateOwnership.reading.source.provision,
     industryLiability.reading.source.provision] =
    [item 28 "1", item 28 "1", item 31 "1", item 31 "2", item 31 "2", item 31 "3",
     item 32 "1", item 32 "1", item 32 "2", item 32 "3", item 32 "4"] := by rfl

-- 合成反例：手续均已办理，但事由当日不具备法人条件。
example :
    anyOmission.expected ⟨.established, .established⟩ ⟨.established, .established⟩
      ⟨.established, .established⟩ ⟨.established, .established⟩ = .negated ∧
    acquiredBy.expected ⟨.negated, .established, .onDay 4⟩
      ⟨.established, .negated, .onDay 6⟩ 6 = .negated := by decide

end CnLaw.Semantics.Administrative.Education.SchoolStatus
