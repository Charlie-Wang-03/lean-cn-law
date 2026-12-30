import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国节约能源法》工业节能政策与机组新建禁令
2018-10-26 第二次修正并施行。第30条核技术政策制定，第33条核机组新建禁令。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html

每次核同一主体、事项与考察期。单一事实证据冲突或未核定均输入未定。
制定主体未确认适格时不评价其履行。下文不推断处罚或全法合规。
-/

namespace CnLaw.Semantics.EnergySaving.UnitPlanning
open CnLaw CnLaw.Organization
open CnLaw.Semantics.OrganizationAuthority (stateCouncilOrgId)

/-- 第30条点名的主要耗能行业。未匹配明列名称时另查行业性质。 -/
@[legal_model, legal_non_action] inductive Industry where
  | power | steel | nonferrous | materials | petroleumProcessing | chemicals | coal
  deriving DecidableEq

@[legal_model] def industries : LegalModel (List Industry) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 30 "1"
       "电力、钢铁、有色金属、建材、石油加工、化工、煤炭等主要耗能行业"
     methods := [.literal]
     conclusion := "等字前七类明列，不穷尽主要耗能行业。"
     scopeNote := "不自行划定其他行业的能耗门槛。" },
   [.power, .steel, .nonferrous, .materials, .petroleumProcessing, .chemicals, .coal]⟩

@[legal_model] def industryTerms : LegalModel.EnumerationMapping industries :=
  { entries := [("电力", [.power]), ("钢铁", [.steel]), ("有色金属", [.nonferrous]),
                ("建材", [.materials]), ("石油加工", [.petroleumProcessing]),
                ("化工", [.chemicals]), ("煤炭", [.coal])] }

@[legal_model] def policyParent : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 30 "1"
       "国务院管理节能工作的部门会同国务院有关部门制定电力、钢铁、有色金属、建材、石油加工、化工、煤炭等主要耗能行业的节能技术政策"
     methods := [.literal]
     conclusion := "牵头与会同部门均隶属国务院。"
     scopeNote := "不把制定主体改成国务院本身。" },
   [stateCouncilOrgId]⟩

@[legal_model] def policyParentTerm : LegalModel.EnumerationMapping policyParent :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def policyParentRef : OrganizationReferences policyParentTerm :=
  ⟨fun o => some (.organization o)⟩

/-- 名称匹配与独立行业认定分开。无匹配不代表已核定在范围外。 -/
@[legal_model] def industryScope : LegalModel (Option Industry → FactStatus → FactStatus) :=
  ⟨{ source := industries.reading.source
     methods := [.literal]
     conclusion := "明列本身可确立范围。无明列匹配时依据主要耗能行业认定。"
     assumptions := ["明列与独立认定相矛盾时要求复核。"]
     scopeNote := "仅查技术政策的行业范围。"
     externalFacts := ["已核实的明列匹配，未匹配或不明用空值。另查是否属主要耗能行业。"] },
   fun named major => match named with
     | none => major
     | some i => if i ∈ industries.expected then
         if major = .negated then .undetermined else .established
       else major⟩

/-- 在已确认的权限和行业范围内查制定程序。 -/
@[legal_model] def technologyPolicy : LegalModel
    (OrgId → FactStatus → Option Industry → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := policyParent.reading.source
     methods := [.literal]
     conclusion := "国务院管理节能工作的部门须会同国务院有关部门制定相关行业节能技术政策。"
     scopeNote := "会同指共同参与制定过程，不推定已完成。未核推动企业技术改造的工作。"
     externalFacts := ["所属机关、节能管理职责、行业匹配与认定、该政策已制定、会同国务院有关部门。"] },
   fun parent lead named major made joint =>
     if parent ∈ policyParent.expected ∧ lead = .established ∧
         industryScope.expected named major = .established
     then made.and joint else .undetermined⟩

theorem energy_industry_named (i : Industry) (m : FactStatus) :
    industryScope.expected (some i) m =
      if m = .negated then .undetermined else .established := by
  cases i <;> cases m <;> decide

theorem energy_industry_open (m a j : FactStatus) :
    industryScope.expected none m = m ∧
    technologyPolicy.expected stateCouncilOrgId .established none m a j =
      if m = .established then a.and j else .undetermined := by
  cases m <;> exact ⟨rfl, rfl⟩

theorem energy_policy_procedure (p : OrgId) (l : FactStatus) (i : Option Industry)
    (m a j : FactStatus) :
    technologyPolicy.expected p l i m a j =
      if p ≠ stateCouncilOrgId ∨ l ≠ .established ∨ industryScope.expected i m ≠ .established
      then .undetermined
      else if a = .negated ∨ j = .negated then .negated
      else if a = .established ∧ j = .established then .established else .undetermined := by
  have hp : p ∈ policyParent.expected ↔ p = stateCouncilOrgId := List.mem_singleton
  simp only [technologyPolicy, hp]
  by_cases h : p = stateCouncilOrgId
  · subst p
    cases l <;> cases industryScope.expected i m <;> cases a <;> cases j <;> decide
  · simp [h]

theorem energy_policy_joint_required (i : Industry) (j : FactStatus) :
    technologyPolicy.expected stateCouncilOrgId .established (some i) .undetermined .established j =
      j := by
  cases i <;> cases j <;> rfl

/-- 第33条的机组种类。不要求事实分类互斥。 -/
@[legal_model, legal_non_action] inductive GeneratorKind where
  | coalPower | oilPower | coalCogeneration
  deriving DecidableEq

@[legal_model] def generators : LegalModel (List GeneratorKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 33 "1"
       "禁止新建不符合国家规定的燃煤发电机组、燃油发电机组和燃煤热电机组。"
     methods := [.literal]
     conclusion := "三类均受新建及不符合国家规定的限定。"
     scopeNote := "只列本条明示对象。" },
   [.coalPower, .oilPower, .coalCogeneration]⟩

@[legal_model] def generatorTerms : LegalModel.EnumerationMapping generators :=
  { entries := [("燃煤发电机组", [.coalPower]), ("燃油发电机组", [.oilPower]),
                ("燃煤热电机组", [.coalCogeneration])] }

/-- 同一台机组命中任一类即足够，另两类可未知。 -/
@[legal_model] def listedGenerator : LegalModel ((GeneratorKind → FactStatus) → FactStatus) :=
  ⟨{ source := generators.reading.source
     methods := [.literal]
     conclusion := "列举各自足以满足机组种类要件。"
     scopeNote := "尚未判断建设性质或合规性。"
     externalFacts := ["同一机组的三项分类事实。"] },
   fun kinds => generators.expected.foldr (fun k acc => (kinds k).or acc) .negated⟩

@[legal_model] def newUnitBan : LegalModel
    ((GeneratorKind → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := generators.reading.source
     methods := [.literal]
     conclusion := "新建、属于明列机组、不符合国家规定三者齐备才命中禁令。"
     scopeNote := "未命中不构成建设许可。"
     externalFacts := ["机组分类、是否新建、是否符合国家规定。"] },
   fun kinds newBuild compliant => (listedGenerator.expected kinds).and (newBuild.and compliant.not)⟩

theorem energy_generator_scope (k : GeneratorKind → FactStatus) :
    listedGenerator.expected k =
      if k .coalPower = .established ∨ k .oilPower = .established ∨
          k .coalCogeneration = .established then .established
      else if k .coalPower = .negated ∧ k .oilPower = .negated ∧
          k .coalCogeneration = .negated then .negated else .undetermined := by
  change (k .coalPower).or ((k .oilPower).or ((k .coalCogeneration).or .negated)) = _
  cases k .coalPower <;> cases k .oilPower <;> cases k .coalCogeneration <;> decide

theorem energy_generator_ban (k : GeneratorKind → FactStatus) (n c : FactStatus) :
    newUnitBan.expected k n c =
      if listedGenerator.expected k = .negated ∨ n = .negated ∨ c = .established then .negated
      else if listedGenerator.expected k = .established ∧ n = .established ∧ c = .negated
        then .established else .undetermined := by
  change (listedGenerator.expected k).and (n.and c.not) = _
  cases listedGenerator.expected k <;> cases n <;> cases c <;> decide

theorem energy_generator_oil (k : GeneratorKind → FactStatus) (h : k .oilPower = .established)
    (c : FactStatus) :
    newUnitBan.expected k .established c = c.not ∧
    newUnitBan.expected k .negated c = .negated := by
  rw [energy_generator_ban, energy_generator_ban, energy_generator_scope, h]
  cases c <;> simp <;> rfl

example : policyParentRef.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) := rfl

-- 同一明列行业，政策已制定。只改变会同事实。
example :
    let check := technologyPolicy.expected stateCouncilOrgId .established (some .steel)
      .undetermined .established
    [check .negated, check .undetermined, check .established] =
      [.negated, .undetermined, .established] := rfl

-- 仅确认燃油发电分类。合规性待核时仍可排除非新建情形。
example :
    let check := newUnitBan.expected (fun | .oilPower => .established | _ => .undetermined)
    [check .established .negated, check .established .undetermined,
     check .established .established, check .negated .undetermined] =
      [.established, .undetermined, .negated, .negated] := rfl

-- 按条文顺序固定主引和每条辅引。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [industries.reading, policyParent.reading, industryScope.reading, technologyPolicy.reading,
     generators.reading, listedGenerator.reading, newUnitBan.reading].map positions =
      [[(30,"1")], [(30,"1")], [(30,"1")], [(30,"1")],
       [(33,"1")], [(33,"1")], [(33,"1")]] := rfl

end CnLaw.Semantics.EnergySaving.UnitPlanning
