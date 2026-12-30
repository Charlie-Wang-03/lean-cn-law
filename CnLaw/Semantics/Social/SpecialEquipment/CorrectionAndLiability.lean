import CnLaw.Semantics.Social.SpecialEquipment.UseSafety

/-!
# 《中华人民共和国特种设备安全法》限期改正与事故责任
2013-06-29 通过，2014-01-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html

第86条第2项、第87条第1项核整改先后，第90、91条分核单位和主要负责人，
第92条核人员资格吊销，第100条区分监督管理范围。每次只核同一事件、同一事由。主体不符或不明时
不作归责，否定只针对所问条件。金额以分计，事故等级复用同法类型。
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.CorrectionAndLiability
open CnLaw CnLaw.Organization FactStatus CnLaw.Semantics.SpecialEquipment.UseSafety

/-- 首个输出是应责令限期改正，第二个输出是应责令停止使用有关设备或停产停业整顿并处罚款。
order 是已责令限改，late 是该令期限届满仍未改正。无令却称逾期时，后阶段未决。 -/
@[legal_model] def stages (subject breach order late : FactStatus) : FactStatus × FactStatus :=
  if subject = .established then
    (breach, if order = .negated ∧ late = .established then .undetermined
             else breach.and (order.and late))
  else (.undetermined, .undetermined)

/-- 对一个具体岗位核对实际使用与相应资格。 -/
@[legal_model] def staffing : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 86 "1"
        "违反本法规定，特种设备生产、经营、使用单位有下列情形之一的，责令限期改正；逾期未改正的，责令停止使用有关特种设备或者停产停业整顿，处一万元以上五万元以下罚款"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_06_022", "2014-01-01"⟩ 86 "1.2"
        "（二）使用未取得相应资格的人员从事特种设备安全管理、检测和作业的；", .relatedProvision, "第2项。"⟩]
     conclusion := "对属于生产、经营、使用单位的主体，须实际使用人员从事所列工作且其未取得相应资格。逾期后才进入第二阶段。"
     scopeNote := "仅第2项。两阶段分核，不选择停用或停产停业措施，不定罚款金额。"
     externalFacts := ["单位身份、从事所列工作的用人事实、相应资格、限改令与逾期未改。"] },
   fun u used qualified => stages u (used.and qualified.not)⟩

theorem equipment_unqualified_stages (u w q o l : FactStatus) :
    staffing.expected u w q o l = stages u (w.and q.not) o l ∧
    ((staffing.expected u w q o l).1 = .negated ↔
      u = .established ∧ (w = .negated ∨ q = .established)) ∧
    ((staffing.expected u w q o l).1 = .established ↔
      u = .established ∧ w = .established ∧ q = .negated) ∧
    ((staffing.expected u w q o l).2 = .established ↔
      u = .established ∧ w = .established ∧ q = .negated ∧ o = .established ∧ l = .established) := by
  cases u <;> cases w <;> cases q <;> cases o <;> cases l <;> decide

/-- 机构和专职人员是两条替代路径。 -/
@[legal_model] def operatorSetup : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 87 "1"
        "违反本法规定，电梯、客运索道、大型游乐设施的运营使用单位有下列情形之一的，责令限期改正；逾期未改正的，责令停止使用有关特种设备或者停产停业整顿，处二万元以上十万元以下罚款"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_06_022", "2014-01-01"⟩ 87 "1.1"
        "（一）未设置特种设备安全管理机构或者配备专职的特种设备安全管理人员的；", .relatedProvision, "第1项。"⟩]
     conclusion := "将未理解为否定整个选择，已设机构或已配专职人员均排除本项事由。"
     scopeNote := "仅限电梯、客运索道、大型游乐设施的运营使用单位第1项，第二阶段只核触发。"
     externalFacts := ["运营使用单位身份、机构、专职配备、限改令与逾期未改。"] },
   fun u office staff => stages u (office.or staff).not⟩

theorem equipment_operator_alternatives (u a b o l : FactStatus) :
    operatorSetup.expected u a b o l = stages u (a.not.and b.not) o l ∧
    ((operatorSetup.expected u a b o l).1 = .established ↔
      u = .established ∧ a = .negated ∧ b = .negated) ∧
    ((operatorSetup.expected u a b o l).1 = .negated ↔
      u = .established ∧ (a = .established ∨ b = .established)) ∧
    ((operatorSetup.expected u a b o l).2 = .established ↔
      u = .established ∧ a = .negated ∧ b = .negated ∧ o = .established ∧ l = .established) := by
  cases u <;> cases a <;> cases b <;> cases o <;> cases l <;> decide

/-- 两条共用的程序约束。即使事由确立，逾期未改仍需独立核定。 -/
theorem equipment_correction_record (u v o l : FactStatus) :
    (stages u v o l).1 = (if u = .established then v else .undetermined) ∧
    ((stages u v o l).2 = .negated ↔
      u = .established ∧ ¬ (o = .negated ∧ l = .established) ∧
      (v = .negated ∨ o = .negated ∨ l = .negated)) ∧
    ((stages u v o l).2 = .established ↔
      u = .established ∧ v = .established ∧ o = .established ∧ l = .established) := by
  cases u <;> cases v <;> cases o <;> cases l <;> decide

example : staffing.expected .established .established .negated .negated .established =
    (.established, .undetermined) ∧
    operatorSetup.expected .established .negated .undetermined .established .established =
    (.undetermined, .undetermined) := by decide

@[legal_model] def generalBand : LegalModel (List (Grade × (Nat × Nat))) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 90 "1.1"
        "（一）发生一般事故，处十万元以上二十万元以下罚款；"
     methods := [.literal]
     conclusion := "以上、以下按含本数理解，万元换算为分。"
     scopeNote := "仅列一般事故单位罚款区间。" },
   [(.general, (10000000, 20000000))]⟩

@[legal_model] def generalBandTerms : LegalModel.EnumerationMapping generalBand where
  entries := [("发生一般事故，处十万元以上二十万元以下罚款", [(.general, (10000000, 20000000))])]

@[legal_model] def largerBand : LegalModel (List (Grade × (Nat × Nat))) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 90 "1.2"
        "（二）发生较大事故，处二十万元以上五十万元以下罚款；"
     methods := [.literal]
     conclusion := "以上、以下按含本数理解，万元换算为分。"
     scopeNote := "仅列较大事故单位罚款区间。" },
   [(.larger, (20000000, 50000000))]⟩

@[legal_model] def largerBandTerms : LegalModel.EnumerationMapping largerBand where
  entries := [("发生较大事故，处二十万元以上五十万元以下罚款", [(.larger, (20000000, 50000000))])]

@[legal_model] def majorBand : LegalModel (List (Grade × (Nat × Nat))) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 90 "1.3"
        "（三）发生重大事故，处五十万元以上二百万元以下罚款。"
     methods := [.literal]
     conclusion := "以上、以下按含本数理解，万元换算为分。"
     scopeNote := "仅列重大事故单位罚款区间。" },
   [(.major, (50000000, 200000000))]⟩

@[legal_model] def majorBandTerms : LegalModel.EnumerationMapping majorBand where
  entries := [("发生重大事故，处五十万元以上二百万元以下罚款", [(.major, (50000000, 200000000))])]

/-- 仅当发生事故且单位归责成立时，给出本条可用的闭区间。 -/
@[legal_model] def unitFine : LegalModel
    (FactStatus → FactStatus → Option Grade → Option (Nat × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 90 "1"
        "发生事故，对负有责任的单位除要求其依法承担相应的赔偿等责任外，依照下列规定处以罚款"
     methods := [.literal]
     supporting := [
       ⟨generalBand.reading.source, .relatedProvision, "第1项。"⟩,
       ⟨largerBand.reading.source, .relatedProvision, "第2项。"⟩,
       ⟨majorBand.reading.source, .relatedProvision, "第3项。"⟩]
     conclusion := "事故单位须负有责任。罚款与依法承担赔偿等责任并行，罚款档位另依事故等级查取。"
     scopeNote := "仅返回本条明列区间，缺档或主体责任未核实时不推定金额或免责。"
     externalFacts := ["事故发生及单位关联、单位责任、事故等级。"] },
   fun linked responsible grade =>
     if linked.and responsible = .established then
       grade.bind fun g => (generalBand.expected ++ largerBand.expected ++ majorBand.expected).lookup g
     else none⟩

/-- 全部整分金额，包括端点和紧邻端点的金额。 -/
theorem equipment_unit_amount (a r : FactStatus) (g : Option Grade) (n : Nat) :
    (∃ lo hi, unitFine.expected a r g = some (lo, hi) ∧ lo ≤ n ∧ n ≤ hi) ↔
      a = .established ∧ r = .established ∧
      ((g = some .general ∧ 9999999 < n ∧ n < 20000001) ∨
       (g = some .larger ∧ 19999999 < n ∧ n < 50000001) ∨
       (g = some .major ∧ 49999999 < n ∧ n < 200000001)) := by
  cases a <;> cases r <;> cases g with
  | none => simp +decide [unitFine]
  | some g =>
    cases g <;> simp +decide [unitFine, generalBand, largerBand, majorBand, List.lookup,
      show ∀ x y : Grade, (x == y) = decide (x = y) from fun _ _ => rfl, and_assoc] <;> omega

theorem equipment_unit_no_band (a r : FactStatus) (g : Option Grade) :
    unitFine.expected a r g = none ↔
      a ≠ .established ∨ r ≠ .established ∨ g = none ∨ g = some .extraordinary := by
  cases a <;> cases r <;> cases g with
  | none => decide
  | some g => cases g <;> decide

@[legal_model] def generalRate : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 91 "1.1"
        "（一）发生一般事故，处上一年年收入百分之三十的罚款；"
     methods := [.literal]
     conclusion := "百分数以100为分母，基数是上一年年收入。"
     scopeNote := "仅列一般事故主要负责人罚款比例。" },
   [(.general, 30)]⟩

@[legal_model] def generalRateTerms : LegalModel.EnumerationMapping generalRate where
  entries := [("发生一般事故，处上一年年收入百分之三十的罚款", [(.general, 30)])]

@[legal_model] def largerRate : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 91 "1.2"
        "（二）发生较大事故，处上一年年收入百分之四十的罚款；"
     methods := [.literal]
     conclusion := "百分数以100为分母，基数是上一年年收入。"
     scopeNote := "仅列较大事故主要负责人罚款比例。" },
   [(.larger, 40)]⟩

@[legal_model] def largerRateTerms : LegalModel.EnumerationMapping largerRate where
  entries := [("发生较大事故，处上一年年收入百分之四十的罚款", [(.larger, 40)])]

@[legal_model] def majorRate : LegalModel (List (Grade × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 91 "1.3"
        "（三）发生重大事故，处上一年年收入百分之六十的罚款。"
     methods := [.literal]
     conclusion := "百分数以100为分母，基数是上一年年收入。"
     scopeNote := "仅列重大事故主要负责人罚款比例。" },
   [(.major, 60)]⟩

@[legal_model] def majorRateTerms : LegalModel.EnumerationMapping majorRate where
  entries := [("发生重大事故，处上一年年收入百分之六十的罚款", [(.major, 60)])]

/-- 百分数与处分分别输出。未能取到本条比例不表示依法免罚。 -/
@[legal_model] def principalFine : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Option Grade → Option Nat × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 91 "1"
        "对事故发生负有责任的单位的主要负责人未依法履行职责或者负有领导责任的，依照下列规定处以罚款；属于国家工作人员的，并依法给予处分"
     methods := [.literal]
     supporting := [
       ⟨generalRate.reading.source, .relatedProvision, "第1项。"⟩,
       ⟨largerRate.reading.source, .relatedProvision, "第2项。"⟩,
       ⟨majorRate.reading.source, .relatedProvision, "第3项。"⟩]
     conclusion := "责任单位的主要负责人未依法履职或负领导责任即具备个人事由。处分另需国家工作人员身份。"
     scopeNote := "仅返回本条明列百分数和处分条件。未定档不补比例。处分按统领句单独判断，不以档位为要件。"
     externalFacts := ["事故发生、单位归责及主要负责人身份、未依法履职、领导责任、国家工作人员身份、事故等级。"] },
   fun linked failure leadership official grade =>
     if linked = .established then
       let ground := failure.or leadership
       (if ground = .established then
          grade.bind fun g => (generalRate.expected ++ largerRate.expected ++ majorRate.expected).lookup g
        else none, ground.and official)
     else (none, .undetermined)⟩

theorem equipment_principal_percent (a f l s : FactStatus) (g : Option Grade) (p : Nat) :
    (principalFine.expected a f l s g).1 = some p ↔
      a = .established ∧ (f = .established ∨ l = .established) ∧
      ((g = some .general ∧ p = 30) ∨ (g = some .larger ∧ p = 40) ∨
       (g = some .major ∧ p = 60)) := by
  cases a <;> cases f <;> cases l <;> cases g with
  | none => simp +decide [principalFine]
  | some g =>
    cases g <;> simp +decide [principalFine, generalRate, largerRate, majorRate, List.lookup,
      show ∀ x y : Grade, (x == y) = decide (x = y) from fun _ _ => rfl, eq_comm]

theorem equipment_principal_no_rate (a f l s : FactStatus) (g : Option Grade) :
    (principalFine.expected a f l s g).1 = none ↔
      a ≠ .established ∨ (f ≠ .established ∧ l ≠ .established) ∨
        g = none ∨ g = some .extraordinary := by
  cases a <;> cases f <;> cases l <;> cases g with
  | none => exact of_decide_eq_true rfl
  | some g => cases g <;> exact of_decide_eq_true rfl

theorem equipment_principal_discipline (a f l s : FactStatus) (g : Option Grade) :
    ((principalFine.expected a f l s g).2 = .established ↔
      a = .established ∧ (f = .established ∨ l = .established) ∧ s = .established) ∧
    ((principalFine.expected a f l s g).2 = .negated ↔
      a = .established ∧ ((f = .negated ∧ l = .negated) ∨ s = .negated)) := by
  cases a <;> cases f <;> cases l <;> cases s <;> exact of_decide_eq_true rfl

example : unitFine.expected .established .established (some .larger) = some (20000000, 50000000) ∧
    principalFine.expected .established .negated .negated .established (some .larger) =
      (none, .negated) := by decide


/-- “和”连接两类规范。分别测试须同时违反和违反任一类即足两种读法。 -/
@[legal_model, legal_non_action] inductive RuleReading where
  | both | either
  deriving DecidableEq

@[legal_model] def ruleReadings : LegalModel (List RuleReading) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 92 "1"
        "违反操作规程和有关安全规章制度"
     methods := [.literal]
     conclusion := "和可按同时违反理解，也可将两类规范看成一个应遵守的整体，违反其中一类即破坏整体。"
     scopeNote := "检验读法对结果的影响，不确认有权解释。" },
   [.both, .either]⟩

@[legal_model] def ruleTerms : LegalModel.EnumerationMapping ruleReadings where
  entries := [("违反操作规程和有关安全规章制度", [.both, .either])]

/-- 核一名安全管理人员、检测人员或作业人员。因果指该人涉案行为造成事故，
独立于是否违反特定规范。不从发生事故倒推失职。 -/
@[legal_model] def revocation : LegalModel
    (RuleReading → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 92 "1"
        "违反本法规定，特种设备安全管理人员、检测人员和作业人员不履行岗位职责，违反操作规程和有关安全规章制度，造成事故的，吊销相关人员的资格。"
     methods := [.literal]
     supporting := [⟨ruleReadings.reading.source, .relatedProvision, "比较两类规范的连接方式。"⟩]
     conclusion := "两种读法都要求未履行岗位职责且该行为造成事故，另核所违反的规范。"
     scopeNote := "仅判断相关人员资格吊销条件，不推断事故原因。"
     externalFacts := ["列明人员身份、未履职、违反操作规程、违反有关安全规章制度、行为致事故。"] },
   fun reading person omitted procedure safety cause =>
     if person = .established then
       let violation := match reading with
         | .both => procedure.and safety
         | .either => procedure.or safety
       (omitted.and violation).and cause
     else .undetermined⟩

theorem equipment_revocation_conditions (k : RuleReading) (u d p s c : FactStatus) :
    revocation.expected k u d p s c = .established ↔
      u = .established ∧ d = .established ∧ c = .established ∧
      (if k = .both then p = .established ∧ s = .established
       else p = .established ∨ s = .established) := by
  cases k <;> cases u <;> cases d <;> cases p <;> cases s <;> cases c <;> decide

theorem equipment_revocation_negative (k : RuleReading) (u d p s c : FactStatus) :
    revocation.expected k u d p s c = .negated ↔
      u = .established ∧ (d = .negated ∨ c = .negated ∨
      (if k = .both then p = .negated ∨ s = .negated
       else p = .negated ∧ s = .negated)) := by
  cases k <;> cases u <;> cases d <;> cases p <;> cases s <;> cases c <;> decide

/-- 两类规范恰有一类违反时，因果未明也可能产生“否”与“未定”的差异。 -/
theorem equipment_revocation_divergence (d c : FactStatus) :
    revocation.expected .both .established d .established .negated c ≠
    revocation.expected .either .established d .established .negated c ↔
    d ≠ .negated ∧ c ≠ .negated := by
  cases d <;> cases c <;> decide

example : revocation.expected .both .established .established .negated .established .established =
    .negated ∧
    revocation.expected .either .established .established .negated .established .established =
    .established := by decide

/-- 同一人、同一行为的五项外核事实。两种解释只改变两类违反的连接方式。 -/
@[legal_model] structure RevocationFacts where
  person : FactStatus
  omitted : FactStatus
  procedure : FactStatus
  safety : FactStatus
  cause : FactStatus

@[legal_model] def bothBreachesCandidate : Interpretation.Candidate RevocationFacts where
  id := "cn_06_022-art92-both"
  provisionId := "cn_06_022#art92"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国特种设备安全法》第九十二条"
             effectiveDate := some 20140101
             scopeNote := "对所列人员，按“和”连接两个违反条件理解，须同时违反操作规程和有关安全规章制度。" }
  status := .unverified
  applies := fun x => x.person = .established
  holds := fun x =>
    revocation.expected .both x.person x.omitted x.procedure x.safety x.cause = .established

@[legal_model] def eitherBreachCandidate : Interpretation.Candidate RevocationFacts where
  id := "cn_06_022-art92-either"
  provisionId := "cn_06_022#art92"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国特种设备安全法》第九十二条"
             effectiveDate := some 20140101
             scopeNote := "对所列人员，按“和”连接整体遵守义务的两个对象理解，违反任一类即破坏整体。" }
  status := .unverified
  applies := fun x => x.person = .established
  holds := fun x =>
    revocation.expected .either x.person x.omitted x.procedure x.safety x.cause = .established

/-- 两种读法共用第92条的法源和判定函数，合并绑定以便逐条核验。 -/
@[legal_model] def revocationCandidates :
    LegalModel (Interpretation.Candidate RevocationFacts × Interpretation.Candidate RevocationFacts) :=
  ⟨revocation.reading, (bothBreachesCandidate, eitherBreachCandidate)⟩

/-- 成对入口按顺序返回两个完整候选，包括各自对任意事实的判定。 -/
theorem equipment_revocation_candidates_projections :
    revocationCandidates.expected.1 = bothBreachesCandidate ∧
    revocationCandidates.expected.2 = eitherBreachCandidate :=
  ⟨rfl, rfl⟩

-- 只违反操作规程，身份、失职与因果均确认。错接后第二项不再满足投影等式。
example :
    let wrong := { eitherBreachCandidate with holds := bothBreachesCandidate.holds }
    let x : RevocationFacts := ⟨.established, .established, .established, .negated, .established⟩
    revocationCandidates.expected.2.holds x ∧ ¬ wrong.holds x ∧
      wrong ≠ eitherBreachCandidate := by
  intro wrong x
  have yes : eitherBreachCandidate.holds x := rfl
  have no : ¬ wrong.holds x := by intro h; cases h
  rw [equipment_revocation_candidates_projections.2]
  exact ⟨yes, no, fun h => no (h.symm ▸ yes)⟩

/-- 两候选同条异名。不能以失职、违规或因果未明为由把案件移出比较范围。 -/
theorem equipment_revocation_candidates_apply (x : RevocationFacts) :
    bothBreachesCandidate.provisionId = "cn_06_022#art92" ∧
    eitherBreachCandidate.provisionId = bothBreachesCandidate.provisionId ∧
    bothBreachesCandidate.id ≠ eitherBreachCandidate.id ∧
    bothBreachesCandidate.basis.effectiveDate = some 20140101 ∧
    eitherBreachCandidate.basis.effectiveDate = some 20140101 ∧
    (bothBreachesCandidate.applies x ↔ x.person = .established) ∧
    (eitherBreachCandidate.applies x ↔ x.person = .established) :=
  ⟨rfl, rfl, by decide, rfl, rfl, Iff.rfl, Iff.rfl⟩

/-- 分别从五项事实刻画成立条件。只违反操作规程且其余要件齐备时，互换或合并分支均会失败。
候选的 holds 只表示成立，不能把未成立一律读作否定。 -/
theorem equipment_revocation_candidates_hold (x : RevocationFacts) :
    (bothBreachesCandidate.holds x ↔ x.person = .established ∧ x.omitted = .established ∧
      x.cause = .established ∧ x.procedure = .established ∧ x.safety = .established) ∧
    (eitherBreachCandidate.holds x ↔ x.person = .established ∧ x.omitted = .established ∧
      x.cause = .established ∧ (x.procedure = .established ∨ x.safety = .established)) :=
  ⟨equipment_revocation_conditions .both _ _ _ _ _, equipment_revocation_conditions .either _ _ _ _ _⟩

/-- 人员与失职已核实。两类均违反时两读法都随因果变化。只违反操作规程时，
因果待核必须得到否和待核，若将待核折为否，最后一式失败。 -/
theorem equipment_revocation_causation_review (c : FactStatus) :
    revocation.expected .both .established .established .established .established c = c ∧
    revocation.expected .either .established .established .established .established c = c ∧
    revocation.expected .both .established .established .established .negated c = .negated ∧
    revocation.expected .either .established .established .established .negated c = c := by
  cases c <;> decide

example : bothBreachesCandidate.holds
    ⟨.established, .established, .established, .established, .established⟩ ∧
    eitherBreachCandidate.holds
    ⟨.established, .established, .established, .established, .established⟩ :=
  ⟨rfl, rfl⟩

example : ¬ bothBreachesCandidate.holds
    ⟨.established, .established, .established, .negated, .established⟩ ∧
    eitherBreachCandidate.holds
    ⟨.established, .established, .established, .negated, .established⟩ :=
  ⟨(by intro h; cases h), rfl⟩

/-- 任一读法被提前纳入现行规则集都会违反此式。 -/
theorem equipment_revocation_candidates_unverified :
    bothBreachesCandidate.status = .unverified ∧ eitherBreachCandidate.status = .unverified ∧
    bothBreachesCandidate.isCurrent = false ∧ eitherBreachCandidate.isCurrent = false :=
  ⟨rfl, rfl, Interpretation.unverified_not_in_current _ rfl,
    Interpretation.unverified_not_in_current _ rfl⟩

/-- 即使两种读法均算出成立，也不能仅凭这两个待核候选作出现行结论。 -/
theorem equipment_revocation_no_current_conclusion (day : Nat) (x : RevocationFacts) (outcome : Prop) :
    ¬ Interpretation.ConclusionAt [bothBreachesCandidate, eitherBreachCandidate] day x outcome := by
  rintro ⟨⟨cand, hmem, helig⟩, _⟩
  obtain ⟨_, _, hb, he⟩ := equipment_revocation_candidates_unverified
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact Bool.false_ne_true (hb.symm.trans helig.1)
  · exact Bool.false_ne_true (he.symm.trans helig.1)

/-- 第100条第1款列明的使用环境。 -/
@[legal_model, legal_non_action] inductive Setting where
  | militaryEquipment | nuclearFacility | aerospaceCraft
  deriving DecidableEq

@[legal_model] def excludedSettings : LegalModel (List Setting) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 100 "1"
        "军事装备、核设施、航空航天器使用的特种设备"
     methods := [.literal]
     conclusion := "三类使用环境分别核查，不要求同时具备。"
     scopeNote := "仅为监督管理排除范围提供环境分类。" },
   [.militaryEquipment, .nuclearFacility, .aerospaceCraft]⟩

@[legal_model] def settingTerms : LegalModel.EnumerationMapping excludedSettings where
  entries := [("军事装备", [.militaryEquipment]), ("核设施", [.nuclearFacility]),
    ("航空航天器", [.aerospaceCraft])]

/-- 只判断本法对该特种设备安全监督管理的明文排除。 -/
@[legal_model] def exclusion : LegalModel ((Setting → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 100 "1"
        "军事装备、核设施、航空航天器使用的特种设备安全的监督管理不适用本法。"
     methods := [.literal]
     supporting := [⟨excludedSettings.reading.source, .relatedProvision, "使用环境。"⟩]
     conclusion := "任一列明环境成立即命中第1款。均否仅排除此项依据。"
     scopeNote := "不推出人员免责或其他法律是否适用。"
     externalFacts := ["同一特种设备在各列明环境中的使用情况。"] },
   fun used => excludedSettings.expected.foldl (fun r x => r.or (used x)) .negated⟩

theorem equipment_exclusion_scope (u : Setting → FactStatus) :
    (exclusion.expected u = .established ↔
      u .militaryEquipment = .established ∨ u .nuclearFacility = .established ∨
      u .aerospaceCraft = .established) ∧
    (exclusion.expected u = .negated ↔
      u .militaryEquipment = .negated ∧ u .nuclearFacility = .negated ∧
      u .aerospaceCraft = .negated) := by
  simp only [exclusion, excludedSettings, List.foldl]
  cases u .militaryEquipment <;> cases u .nuclearFacility <;> cases u .aerospaceCraft <;> decide

/-- 第2款工地分句。先核该分句自身条件，再查能否据此确定由有关部门依本法和其他
有关法律实施监督管理。两款同时命中或排除范围未定时，不擅定适用顺序。 -/
@[legal_model] def constructionSupervision : LegalModel
    ((Setting → FactStatus) → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2014-01-01"⟩ 100 "2"
        "房屋建筑工地、市政工程工地用起重机械和场（厂）内专用机动车辆的安装、使用的监督管理，由有关部门依照本法和其他有关法律的规定实施。"
     methods := [.literal, .systematic]
     supporting := [⟨exclusion.reading.source, .relatedProvision, "同条第1款的排除。"⟩]
     conclusion := "工地与设备均须符合，安装或使用任一足够。第1款是否排除另核。"
     scopeNote := "只核工地分句，不指认具体部门，不处理其他行业分句。"
     externalFacts := ["使用环境、是否所列工地、是否所列设备、是否安装监督、是否使用监督。"] },
   fun used site machine install use =>
     let covered := (site.and machine).and (install.or use)
     (covered, if exclusion.expected used = .negated then covered else .undetermined)⟩

theorem equipment_construction_route (u : Setting → FactStatus) (s m i w : FactStatus) :
    let result := constructionSupervision.expected u s m i w
    (result.1 = .established ↔ s = .established ∧ m = .established ∧
      (i = .established ∨ w = .established)) ∧
    (result.1 = .negated ↔ s = .negated ∨ m = .negated ∨ (i = .negated ∧ w = .negated)) ∧
    result.2 = (if exclusion.expected u = .negated then result.1 else .undetermined) ∧
    result.2 = (if u .militaryEquipment = .negated ∧ u .nuclearFacility = .negated ∧
      u .aerospaceCraft = .negated then (s.and m).and (i.or w) else .undetermined) := by
  simp only [← (equipment_exclusion_scope u).2]
  cases s <;> cases m <;> cases i <;> cases w <;> simp [constructionSupervision] <;> decide

theorem equipment_supervision_overlap (u : Setting → FactStatus)
    (h : u .nuclearFacility = .established) (w : FactStatus) :
    constructionSupervision.expected u .established .established .established w =
      (.established, .undetermined) := by
  have e := (equipment_exclusion_scope u).1.mpr (Or.inr (Or.inl h))
  simp only [constructionSupervision, e]
  cases w <;> rfl

-- 逐项锁定主引与辅引位置，含无辅引的独立档位。
example :
    [staffing.reading,
     operatorSetup.reading,
     generalBand.reading,
     largerBand.reading,
     majorBand.reading,
     unitFine.reading,
     generalRate.reading,
     largerRate.reading,
     majorRate.reading,
     principalFine.reading,
     ruleReadings.reading,
     revocation.reading,
     excludedSettings.reading,
     exclusion.reading,
     constructionSupervision.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map fun s => (s.source.provision.article, s.source.provision.paragraph))) =
    [((86, "1"), [(86, "1.2")]),
     ((87, "1"), [(87, "1.1")]),
     ((90, "1.1"), []),
     ((90, "1.2"), []),
     ((90, "1.3"), []),
     ((90, "1"), [(90, "1.1"), (90, "1.2"), (90, "1.3")]),
     ((91, "1.1"), []),
     ((91, "1.2"), []),
     ((91, "1.3"), []),
     ((91, "1"), [(91, "1.1"), (91, "1.2"), (91, "1.3")]),
     ((92, "1"), []),
     ((92, "1"), [(92, "1")]),
     ((100, "1"), []),
     ((100, "1"), [(100, "1")]),
     ((100, "2"), [(100, "1")])] := rfl

end CnLaw.Semantics.Social.SpecialEquipment.CorrectionAndLiability
