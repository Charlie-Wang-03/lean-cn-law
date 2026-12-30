import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborContract.OutdoorHeat

/-!
《防暑降温措施管理办法》（安监总安健〔2012〕89号，2012-06-29 印发）
第三、八（一）、十一、十七、二十四条。仅处理已确认适用本办法的同一劳动者、工作场所和作业期间。
原文 https://www.bjdch.gov.cn/zwgk/tzgg/202208/t20220802_3000518.html
-/
namespace CnLaw.Semantics.HeatBenefits
open CnLaw CnLaw.Organization

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := ⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 11, "1"⟩
  quotation := "用人单位应当为高温作业、高温天气作业的劳动者供给足够的、符合卫生标准的防暑降温饮料及必需的药品。"

@[legal_source] def art17p2 : LawSource.SourceText where
  provision := ⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 17, "2"⟩
  quotation := "用人单位安排劳动者在35℃以上高温天气从事室外露天作业以及不能采取有效措施将工作场所温度降低到33℃以下的，应当向劳动者发放高温津贴，并纳入工资总额。高温津贴标准由省级人力资源社会保障行政部门会同有关部门制定，并根据社会经济发展状况适时调整。"

/-- 两项均须按实际岗位认定，不能由气象公告或普通温度计读数推断。 -/
@[legal_model] def hotWork : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "1"⟩,
       "高温作业是指有高气温、或有强烈的热辐射、或伴有高气湿(相对湿度≥80%RH)相结合的异常作业条件、湿球黑球温度指数(WBGT指数)超过规定限值的作业。"⟩
     methods := [.literal]
     conclusion := "异常作业条件与湿球黑球温度指数超过适用限值共同构成高温作业。"
     scopeNote := "异常条件整体认定，测量方法与职业接触限值依第三条第四款另核。"
     externalFacts := ["异常作业条件", "按适用标准核验的 WBGT 指数超限事实"] },
   FactStatus.and⟩

/-- 只输入符合第三条第二款的公开日最高气温，单位为十分之一摄氏度。 -/
@[legal_model] def weather : LegalModel (Option Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "2"⟩,
       "高温天气是指地市级以上气象主管部门所属气象台站向公众发布的日最高气温35℃以上的天气。"⟩
     methods := [.literal, .systematic]
     conclusion := "按第二十四条，日最高气温恰达35℃即属高温天气。"
     scopeNote := "台站资格、发布日期与内容未核实则传 none。"
     externalFacts := ["地市级以上气象主管部门所属气象台站向公众发布的日最高气温"] },
   fun t => match t with
     | none => .undetermined
     | some x => if 350 ≤ x then .established else .negated⟩

@[legal_model] def weatherWork : LegalModel (Option Int → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 3, "3"⟩,
       "高温天气作业是指用人单位在高温天气期间安排劳动者在高温自然气象环境下进行的作业。"⟩
     methods := [.literal]
     conclusion := "高温天气期间由单位安排在高温自然气象环境下作业，属于高温天气作业。"
     scopeNote := "不移入第十七条的室外露天条件。"
     externalFacts := ["公告气温", "单位安排在高温自然气象环境下作业的事实"] },
   fun t natural => (weather.expected t).and natural⟩

/-- 已核定采取有效措施所能达到的最低场所温度时，换算能否降至目标。
未核定最低值时仍可直接提交能否降温的认定，不要求存在最低值。 -/
@[legal_model] def canCoolAtBest : LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 24, "1"⟩,
       "本办法所称\"以上\"摄氏度(℃)含本数，\"以下\"摄氏度(℃)不含本数。"⟩
     methods := [.systematic, .literal]
     conclusion := "第十七条第二款的33℃以下严格排除33℃。"
     scopeNote := "仅供有能力评估结果时换算，输入单位为十分之一摄氏度。"
     externalFacts := ["单位采取有效措施可达到的最低温度，单次实测不足以认定"] },
   fun x => if x < 330 then .established else .negated⟩

@[legal_model] def postAllowance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 17, "1"⟩,
       "劳动者从事高温作业的，依法享受岗位津贴。"⟩
     methods := [.literal]
     conclusion := "从事高温作业的劳动者依法享受岗位津贴。"
     scopeNote := "仅核本款依据，不计算金额。"
     externalFacts := ["第三条第一款的高温作业认定"] }, fun hot => hot⟩

/-- 第十七条第二款中气温前提的作用范围与“以及”的连接方式。 -/
@[legal_model, legal_non_action] inductive Reading where
  | separate
  | sharedWeather
  | cumulative
  deriving DecidableEq, Repr

@[legal_model] def readings : LegalModel (List Reading) :=
  ⟨{ source := art17p2
     methods := [.literal, .systematic]
     conclusion := "对照并列、共用高温天气前提、条件累积三种解释。"
     scopeNote := "同一句的待核解释，未声称穷尽所有读法。" },
   [.separate, .sharedWeather, .cumulative]⟩

@[legal_model] def readingTerms : LegalModel.EnumerationMapping readings :=
  { entries := [("在35℃以上高温天气从事室外露天作业以及",
      [.separate, .sharedWeather, .cumulative])] }

/-- 三种读法的输出均表示发放高温津贴并纳入工资总额这一组义务。
canCool 指单位能采取有效措施将该劳动者工作场所温度降至严格低于33℃。 -/
@[legal_model] def allowance :
    LegalModel (Reading → Option Int → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.systematic, .literal]
     conclusion := "并列读法允许两条路径独立成立。共用天气前提时，先核高温天气，再核露天安排或降温能力。累积读法要求两项同时满足。"
     scopeNote := "三种读法均待复核。场所路径不附加室内条件。省级标准和适用范围另核。"
     externalFacts := ["公告气温", "单位安排室外露天作业", "单位有效降温能力"] },
   fun reading t outdoor canCool =>
     let hot := weather.expected t
     match reading with
     | .separate => (hot.and outdoor).or canCool.not
     | .sharedWeather => hot.and (outdoor.or canCool.not)
     | .cumulative => (hot.and outdoor).and canCool.not⟩

/-- 适用范围由外部核实。气象、露天安排与降温能力均可保留未知。 -/
@[legal_model] structure WorkFacts where
  covered : FactStatus
  published : Option Int
  outdoor : FactStatus
  canCool : FactStatus

/-- 候选只记录能否肯定该款义务。未能肯定时仍须回看三值结果。 -/
@[legal_model] def payCandidate (reading : Reading) : Interpretation.Candidate WorkFacts where
  id := match reading with
    | .separate => "heat.art17.alternatives"
    | .sharedWeather => "heat.art17.sharedWeather"
    | .cumulative => "heat.art17.cumulative"
  provisionId := "heat_prevention_measures#17.2"
  methods := match reading with
    | .cumulative => [.literal]
    | _ => [.systematic, .literal]
  basis := {
    kind := .adminNormative
    sourceTitle := "防暑降温措施管理办法"
    documentNumber := "安监总安健〔2012〕89号"
    effectiveDate := some 20120629
    scopeNote := match reading with
      | .separate => "两项并列，只有露天作业路径以高温天气为前提。"
      | .sharedWeather => "高温天气是共同前提，露天作业或不能有效降温满足其一。"
      | .cumulative => "将以及理解为条件累积，限于文义对照，不据此拒付。"
  }
  status := .unverified
  applies := fun f => f.covered = .established
  holds := fun f => allowance.expected reading f.published f.outdoor f.canCool = .established

@[legal_model] def candidateRule : LegalModel (Reading → Interpretation.Candidate WorkFacts) :=
  ⟨{ source := art17p2
     methods := [.systematic, .literal]
     conclusion := "并列、共用天气前提和累积三种候选均待核。"
     scopeNote := "候选状态未表示任何读法已获有权确认。" }, payCandidate⟩

@[legal_model] def supplyDue : LegalModel (FactStatus → Option Int → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal, .systematic]
     conclusion := "高温作业或高温天气作业均要求供给足量合规饮料及必需药品。"
     scopeNote := "不以任何津贴的认定或支付为前提。"
     externalFacts := ["高温作业认定", "公告气温", "单位安排在高温自然气象环境下作业"] },
   fun hot t natural => hot.or (weatherWork.expected t natural)⟩

/-- 核查实物缺项，是否负有供给义务由 supplyDue 另判。药品项指全部必需药品已供给。 -/
@[legal_model] def missingSupplies : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal]
     conclusion := "饮料数量不足、不符合卫生标准或缺少必需药品，任一项即构成供给不足。"
     scopeNote := "仅核实物，不因另发津贴改变结论。"
     externalFacts := ["饮料足量", "饮料符合卫生标准", "必需药品供给"] },
   fun enough sanitary medicine => (enough.and (sanitary.and medicine)).not⟩

@[legal_model] def supplyBreach :
    LegalModel (FactStatus → Option Int → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art11p1
     methods := [.literal, .systematic]
     conclusion := "供给义务成立且实物有缺项时，认定未按本款供给。"
     scopeNote := "义务待查时，即使已经确认缺项，也不能直接认定违反本款。"
     externalFacts := ["高温作业认定、公告气温及自然环境下作业安排", "饮料数量、卫生标准和药品供给"] },
   fun hot t natural q h m => (supplyDue.expected hot t natural).and (missingSupplies.expected q h m)⟩

@[legal_model] def prohibitions : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "heat_prevention_measures", "2012-06-29", .ordinary 11, "2"⟩,
       "不得以发放钱物替代提供防暑降温饮料。防暑降温饮料不得充抵高温津贴。"⟩
     methods := [.literal]
     conclusion := "钱物替代饮料与饮料充抵高温津贴分别违反两项禁令。"
     scopeNote := "直接核查替代、充抵行为。并发钱物或同时提供饮料本身不足以认定。"
     externalFacts := ["已查明以钱物替代饮料的事实状态", "以饮料充抵高温津贴的事实状态"] },
   fun substitution offset => (substitution, offset)⟩

@[legal_auxiliary "三值析取的成立条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值取反的成立条件"]
private theorem denied (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem published_iff (t : Option Int) :
    (weather.expected t = .established ↔ ∃ x, t = some x ∧ 350 ≤ x) ∧
    (weather.expected t = .undetermined ↔ t = none) := by
  cases t with
  | none => simp [weather]
  | some x => by_cases h : 350 ≤ x <;> simp [weather, h]

theorem post_iff (abnormal exceeded : FactStatus) :
    postAllowance.expected (hotWork.expected abnormal exceeded) = .established ↔
      abnormal = .established ∧ exceeded = .established :=
  FactStatus.and_eq_established_iff _ _

theorem separate_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool = .established ↔
      ((∃ x, t = some x ∧ 350 ≤ x) ∧ outdoor = .established) ∨ canCool = .negated := by
  simp only [allowance, either, FactStatus.and_eq_established_iff, (published_iff t).1, denied]

theorem shared_weather_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .sharedWeather t outdoor canCool = .established ↔
      (∃ x, t = some x ∧ 350 ≤ x) ∧ (outdoor = .established ∨ canCool = .negated) := by
  simp only [allowance, either, FactStatus.and_eq_established_iff, (published_iff t).1, denied]

/-- 分别保留明确未达天气门槛和气温待核时的差别。 -/
theorem weather_scope_difference (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool ≠
      allowance.expected .sharedWeather t outdoor canCool ↔
      (weather.expected t = .negated ∧ canCool ≠ .established) ∨
      (weather.expected t = .undetermined ∧ canCool = .negated) := by
  simp only [allowance]
  cases weather.expected t <;> cases outdoor <;> cases canCool <;> decide

theorem cooling_boundary (t : Option Int) (best : Int) :
    allowance.expected .separate t .negated (canCoolAtBest.expected best) = .established ↔
      330 ≤ best := by
  rw [separate_iff]
  by_cases h : best < 330 <;> simp [canCoolAtBest, h] <;> omega

/-- 无论气象资料是否齐全，只要露天路径已排除，能力待查就不能拒付或认定应付。 -/
theorem pending_cooling (t : Option Int) :
    allowance.expected .separate t .negated .undetermined = .undetermined := by
  change ((weather.expected t).and .negated).or .undetermined = _
  cases weather.expected t <;> rfl

theorem readings_differ_iff (t : Option Int) (outdoor canCool : FactStatus) :
    allowance.expected .separate t outdoor canCool ≠ allowance.expected .cumulative t outdoor canCool ↔
      (weather.expected t).and outdoor ≠ canCool.not := by
  simp only [allowance]
  cases (weather.expected t).and outdoor <;> cases canCool <;> decide

theorem opposite_results_iff (t : Option Int) (outdoor canCool : FactStatus) :
    let exposed := (weather.expected t).and outdoor
    allowance.expected .separate t outdoor canCool = .established ∧
      allowance.expected .cumulative t outdoor canCool = .negated ↔
      (exposed = .established ∧ canCool = .established) ∨
      (exposed = .negated ∧ canCool = .negated) := by
  simp only [allowance]
  cases (weather.expected t).and outdoor <;> cases canCool <;> decide

/-- 对同一适用对象，累积读法肯定的义务在并列读法下也成立，反向并不总成立。 -/
theorem cumulative_implies_separate (f : WorkFacts)
    (h : (payCandidate .cumulative).holds f) : (payCandidate .separate).holds f := by
  change ((weather.expected f.published).and f.outdoor).and f.canCool.not = .established at h
  change ((weather.expected f.published).and f.outdoor).or f.canCool.not = .established
  exact (either _ _).mpr (.inl ((FactStatus.and_eq_established_iff _ _).mp h).1)

theorem candidate_chain (f : WorkFacts) :
    ((payCandidate .cumulative).holds f → (payCandidate .sharedWeather).holds f) ∧
    ((payCandidate .sharedWeather).holds f → (payCandidate .separate).holds f) := by
  simp only [payCandidate, allowance, either, FactStatus.and_eq_established_iff, denied]
  constructor
  · rintro ⟨⟨hw, ho⟩, _⟩
    exact ⟨hw, .inl ho⟩
  · rintro ⟨hw, ho | hc⟩
    · exact .inl ⟨hw, ho⟩
    · exact .inr hc

theorem all_candidates_unverified (r : Reading) :
    r ∈ readings.expected ∧ (candidateRule.expected r).status = .unverified := by
  cases r <;> decide

theorem supplies_iff (abnormal exceeded natural : FactStatus) (t : Option Int) :
    supplyDue.expected (hotWork.expected abnormal exceeded) t natural = .established ↔
      (abnormal = .established ∧ exceeded = .established) ∨
      ((∃ x, t = some x ∧ 350 ≤ x) ∧ natural = .established) := by
  simp only [supplyDue, weatherWork, hotWork, either, FactStatus.and_eq_established_iff,
    (published_iff t).1]

theorem shortage_iff (q h m : FactStatus) :
    missingSupplies.expected q h m = .established ↔
      q = .negated ∨ h = .negated ∨ m = .negated := by
  cases q <;> cases h <;> cases m <;> decide

/-- 已确定应供给且实物不足时，即使两项替代行为都未发生，仍有独立的供给问题。 -/
theorem supply_breach_iff (hot natural q h m : FactStatus) (t : Option Int) :
    supplyBreach.expected hot t natural q h m = .established ↔
      (hot = .established ∨ ((∃ x, t = some x ∧ 350 ≤ x) ∧ natural = .established)) ∧
      (q = .negated ∨ h = .negated ∨ m = .negated) := by
  simp only [supplyBreach, FactStatus.and_eq_established_iff, shortage_iff, supplyDue, weatherWork,
    either, (published_iff t).1]

theorem unresolved_shortage (hot natural q h m : FactStatus) (t : Option Int)
    (pending : supplyDue.expected hot t natural = .undetermined)
    (short : missingSupplies.expected q h m = .established) :
    supplyBreach.expected hot t natural q h m = .undetermined := by
  simp only [supplyBreach, pending, short, FactStatus.and_established]

theorem prohibitions_substitution (substitution offset : FactStatus) :
    (prohibitions.expected substitution offset).1 = substitution := rfl

theorem prohibitions_offset (substitution offset : FactStatus) :
    (prohibitions.expected substitution offset).2 = offset := rfl

-- 第十一条第二款。只替代、只充抵，以及另一项事实待核。
example : prohibitions.expected .established .negated = (.established, .negated) := by decide
example : prohibitions.expected .negated .established = (.negated, .established) := by decide
example : prohibitions.expected .established .undetermined = (.established, .undetermined) := by decide
example : prohibitions.expected .undetermined .established = (.undetermined, .established) := by decide

example : supplyBreach.expected .established none .negated .established .established .negated =
    .established ∧ prohibitions.expected .negated .negated = (.negated, .negated) := by decide
example : (candidateRule.expected .sharedWeather).status = .unverified ∧
    allowance.expected .sharedWeather (some 349) .negated .negated = .negated ∧
    allowance.expected .sharedWeather none .negated .negated = .undetermined ∧
    allowance.expected .sharedWeather (some 350) .negated .negated = .established := by decide
example : (candidateRule.expected .separate).status = .unverified ∧
    (candidateRule.expected .cumulative).status = .unverified ∧
    allowance.expected .separate (some 350) .established .established = .established ∧
    allowance.expected .cumulative (some 350) .established .established = .negated := by decide
example : allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 330) = .established ∧
    allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 329) = .negated := by decide
example : allowance.expected .separate none .established .established = .undetermined ∧
    allowance.expected .separate none .established .negated = .established := by decide
example : supplyDue.expected .negated (some 350) .established = .established ∧
    postAllowance.expected .negated = .negated ∧
    allowance.expected .separate (some 350) .negated .established = .negated := by decide
example : missingSupplies.expected .established .established .undetermined = .undetermined ∧
    missingSupplies.expected .established .negated .undetermined = .established := by decide

/-- 第十七条第二款。公开候选须使用所选读法的原始事实，适用范围另核。 -/
theorem candidate_expected (r : Reading) (f : WorkFacts) :
    ((candidateRule.expected r).holds f ↔
      allowance.expected r f.published f.outdoor f.canCool = .established) ∧
    ((candidateRule.expected r).applies f ↔ f.covered = .established) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem public_candidate_chain (f : WorkFacts) :
    ((candidateRule.expected .cumulative).holds f →
      (candidateRule.expected .sharedWeather).holds f) ∧
    ((candidateRule.expected .sharedWeather).holds f →
      (candidateRule.expected .separate).holds f) :=
  candidate_chain f

/-- 第十一条第一款。已排除高温作业且确认自然环境作业安排时，缺少气象公告
仍需核查供给义务。即便已知实物有缺，也不能据此直接确认或排除违反。 -/
theorem missing_report (hot natural q h m : FactStatus)
    (excluded : hot = .negated) (assigned : natural = .established) :
    supplyDue.expected hot none natural = .undetermined ∧
    (missingSupplies.expected q h m = .established →
      supplyBreach.expected hot none natural q h m = .undetermined) := by
  subst hot
  subst natural
  exact ⟨rfl, unresolved_shortage .negated .established q h m none rfl⟩

/-!
### 跨模型衔接：第八条第（一）项排班限制与第三、十一、十七条

以下定理把同一劳动者、同一作业期间已核实为同一气象台站当日发布日最高气温预报的
`OutdoorHeat.Forecast`（十分之一摄氏度整数 `t`）与 `published : Option Int`（`some t`）
放在共同输入上对照。两类模型各自的适用前提仍由外部核实：跨模型全称关系只在给定的
温度、露天安排、降温能力及紧急例外事实域内成立，不把任一模型结论替代另一法条的构成要件。
-/

/-- 第八条第（一）项非紧急普通情形下启动排班限制（缩短/限时/停工三档之一），
当且仅当第三条第二款高温天气成立。低于 35℃ 时两者同时否定。 -/
theorem art8_active_iff_art3_weather (t : Int) :
    (OutdoorHeat.rule (.verified t) (some false) = .shortenAndNoOvertime ∨
      OutdoorHeat.rule (.verified t) (some false) = .limited ∨
      OutdoorHeat.rule (.verified t) (some false) = .stop) ↔
      weather.expected (some t) = .established := by
  by_cases h1 : 350 ≤ t <;> by_cases h2 : 370 ≤ t <;> by_cases h3 : 400 ≤ t <;>
    simp [OutdoorHeat.rule, weather, h1, h2, h3] <;> omega

/-- 日最高气温已达 35℃ 以上时，第三条高温天气与第十七条露天津贴路径均已确立，
但第八条紧急例外事实未核（`emergency = none`）时排班规则仍须保持 `pending`。 -/
theorem weather_known_art8_pending_on_unknown_exception (t : Int) (ht : 350 ≤ t)
    (canCool : FactStatus) :
    OutdoorHeat.rule (.verified t) none = .pending ∧
    weather.expected (some t) = .established ∧
    allowance.expected .separate (some t) .established canCool = .established := by
  have hw : weather.expected (some t) = .established := (published_iff (some t)).1.mpr ⟨t, rfl, ht⟩
  refine ⟨(OutdoorHeat.pending_iff _ _).2 (.inl rfl), hw, ?_⟩
  change ((weather.expected (some t)).and .established).or (FactStatus.not canCool) = .established
  rw [hw]
  cases canCool <;> rfl

/-- 非紧急确认（`e = some false`）且预报未核实时，第八条排班规则为 `pending`
（双向等价刻画见 `OutdoorHeat.pending_iff`）；
此时第三条天气模型为待查，而并列读法在已确认不能降温至 33℃ 以下时可凭场所路径
独立确认高温津贴，共用天气前提读法仍保持待查。 -/
theorem unverified_forecast_three_way_fork (outdoor : FactStatus) :
    OutdoorHeat.rule .unverified (some false) = .pending ∧
    weather.expected none = .undetermined ∧
    allowance.expected .separate none outdoor .negated = .established ∧
    allowance.expected .sharedWeather none outdoor .negated = .undetermined := by
  refine ⟨(OutdoorHeat.pending_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl, ?_, ?_⟩
  · change ((weather.expected none).and outdoor).or (FactStatus.not .negated) = .established
    cases outdoor <;> rfl
  · change (weather.expected none).and (outdoor.or (FactStatus.not .negated)) = .undetermined
    cases outdoor <;> rfl

/-- 从文义上看，第八条第（一）项紧急例外仅作用于该项排班调整义务（该例外范围为条文
文义推论，并非有权机关明文解释）：当排班模型对任意预报输入
（包括气象资料缺失）输出 `emergencyException` 时，只要高温自然气象环境作业安排已确认，
第十七条第二款津贴候选（并列或共用天气前提读法）和第十一条供给不足责任判断
仍可各自按其独立要件成立，不被紧急例外清零或拖入未知。 -/
theorem emergency_exception_scoped_to_art8 (t : Int) (ht : 350 ≤ t)
    (canCool : FactStatus) (q h m : FactStatus)
    (short : missingSupplies.expected q h m = .established)
    (f : OutdoorHeat.Forecast) :
    OutdoorHeat.rule f (some true) = .emergencyException ∧
    allowance.expected .separate (some t) .established canCool = .established ∧
    allowance.expected .sharedWeather (some t) .established canCool = .established ∧
    supplyBreach.expected .negated (some t) .established q h m = .established := by
  have hw : weather.expected (some t) = .established := (published_iff (some t)).1.mpr ⟨t, rfl, ht⟩
  have hsep : allowance.expected .separate (some t) .established canCool = .established := by
    change ((weather.expected (some t)).and .established).or (FactStatus.not canCool) = .established
    rw [hw]
    cases canCool <;> rfl
  have hsh : allowance.expected .sharedWeather (some t) .established canCool = .established := by
    change (weather.expected (some t)).and (FactStatus.established.or (FactStatus.not canCool)) = .established
    rw [hw]
    cases canCool <;> rfl
  have hsup : supplyBreach.expected .negated (some t) .established q h m = .established := by
    change (FactStatus.negated.or ((weather.expected (some t)).and .established)).and
      (missingSupplies.expected q h m) = .established
    rw [hw, short]
    rfl
  exact ⟨(OutdoorHeat.exception_iff f (some true)).2 rfl, hsep, hsh, hsup⟩

/-- 公开候选入口在紧急例外场景下同样非空真：适用域（`covered = .established`）与
义务成立（`holds`）可同时满足，且不受第八条排班规则进入 `emergencyException` 影响。 -/
theorem public_candidate_consistent_under_emergency (wf : WorkFacts) (t : Int) (ht : 350 ≤ t)
    (r : Reading) (hr : r = .separate ∨ r = .sharedWeather)
    (hpub : wf.published = some t) (hout : wf.outdoor = .established)
    (hcov : wf.covered = .established) (f : OutdoorHeat.Forecast) :
    (candidateRule.expected r).applies wf ∧
    (candidateRule.expected r).holds wf ∧
    OutdoorHeat.rule f (some true) = .emergencyException := by
  have happ : (candidateRule.expected r).applies wf ↔ wf.covered = .established := Iff.rfl
  refine ⟨happ.2 hcov, ?_, (OutdoorHeat.exception_iff f (some true)).2 rfl⟩
  change allowance.expected r wf.published wf.outdoor wf.canCool = .established
  rw [hpub, hout]
  rcases hr with rfl | rfl
  · exact (emergency_exception_scoped_to_art8 t ht wf.canCool .negated .negated .negated
      (by decide) f).2.1
  · exact (emergency_exception_scoped_to_art8 t ht wf.canCool .negated .negated .negated
      (by decide) f).2.2.1

/-- 同一温度低于 35℃、室内最低可达温度又不能降到严格低于 33℃（`best ≥ 330`，含恰好 33℃）
时：第八条排班限制不启动、第三条高温天气为否定，并列读法却独立确认第十七条第二款津贴，
共用天气前提读法则给出否定。此为对“高温津贴必先属高温天气”朴素跨模型假设的全称反例族。 -/
theorem below_weather_threshold_allowance_divergence (t best : Int) (ht : t < 350)
    (hbest : 330 ≤ best) (outdoor : FactStatus) :
    OutdoorHeat.rule (.verified t) (some false) = .belowThreshold ∧
    weather.expected (some t) = .negated ∧
    allowance.expected .separate (some t) outdoor (canCoolAtBest.expected best) = .established ∧
    allowance.expected .sharedWeather (some t) outdoor (canCoolAtBest.expected best) = .negated := by
  have h1 : ¬ 350 ≤ t := by omega
  have h2 : ¬ best < 330 := by omega
  have hw : weather.expected (some t) = .negated := by simp [weather, h1]
  have hcc : canCoolAtBest.expected best = .negated := by simp [canCoolAtBest, h2]
  refine ⟨(OutdoorHeat.below_iff t).2 ht, hw, ?_, ?_⟩
  · change ((weather.expected (some t)).and outdoor).or
      (FactStatus.not (canCoolAtBest.expected best)) = .established
    rw [hw, hcc]
    rfl
  · change (weather.expected (some t)).and (outdoor.or (FactStatus.not (canCoolAtBest.expected best))) =
      .negated
    rw [hw, hcc]
    rfl

/-- 非露天安排且能够有效降至 33℃ 以下（`outdoor = .negated`、`canCool = .established`）
时，无论公告气温为何（含缺失 `none`），第十七条第二款三种候选读法一致否定高温津贴。 -/
theorem coolable_indoor_allowance_negated_all_readings (t : Option Int) :
    allowance.expected .separate t .negated .established = .negated ∧
    allowance.expected .sharedWeather t .negated .established = .negated ∧
    allowance.expected .cumulative t .negated .established = .negated := by
  refine ⟨?_, ?_, ?_⟩
  · change ((weather.expected t).and .negated).or (FactStatus.not .established) = .negated
    cases weather.expected t <;> rfl
  · change (weather.expected t).and (FactStatus.negated.or (FactStatus.not .established)) = .negated
    cases weather.expected t <;> rfl
  · change ((weather.expected t).and .negated).and (FactStatus.not .established) = .negated
    cases weather.expected t <;> rfl

/-- 第三条第一款高温作业（WBGT 超限与异常条件均成立）与第三条第二款高温天气、
第八条室外排班限制及第十七条第二款高温津贴相互分离：即便预报气温低于 35℃、
未安排室外露天作业且场所可降温至 33℃ 以下，第十七条第一款岗位津贴与第十一条
供给义务仍成立，而第十七条第二款津贴在三种候选读法下全部否定。 -/
theorem hot_work_duties_separate_from_weather_allowance (t : Int) (ht : t < 350)
    (natural : FactStatus) :
    postAllowance.expected (hotWork.expected .established .established) = .established ∧
    supplyDue.expected (hotWork.expected .established .established) (some t) natural =
      .established ∧
    (allowance.expected .separate (some t) .negated .established = .negated ∧
      allowance.expected .sharedWeather (some t) .negated .established = .negated ∧
      allowance.expected .cumulative (some t) .negated .established = .negated) ∧
    OutdoorHeat.rule (.verified t) (some false) = .belowThreshold := by
  refine ⟨rfl, ?_, coolable_indoor_allowance_negated_all_readings (some t),
    (OutdoorHeat.below_iff t).2 ht⟩
  change (FactStatus.established.or ((weather.expected (some t)).and natural)) = .established
  rfl

/-- 第八条第一款第 1 目的 40℃ 室外露天停工义务与室内降温能力及室内劳动者津贴相互独立：
当日最高气温达到 40℃ 时，即使室内最低可达温度低于 33℃（`best < 330`），室外露天
累计作业仍须为零（`meetsItem`），而非露天劳动者的第十七条第二款津贴仍不成立。 -/
theorem stop_outdoor_independent_of_indoor_cooling (t best : Int) (ht : 400 ≤ t)
    (hbest : best < 330) (s : OutdoorHeat.Schedule) :
    OutdoorHeat.rule (.verified t) (some false) = .stop ∧
    (OutdoorHeat.meetsItem t s ↔ s.outdoorSeconds = 0) ∧
    canCoolAtBest.expected best = .established ∧
    (allowance.expected .separate (some t) .negated (canCoolAtBest.expected best) = .negated ∧
      allowance.expected .sharedWeather (some t) .negated (canCoolAtBest.expected best) =
        .negated ∧
      allowance.expected .cumulative (some t) .negated (canCoolAtBest.expected best) = .negated) := by
  have hcc : canCoolAtBest.expected best = .established := by
    simp [canCoolAtBest, hbest]
  refine ⟨(OutdoorHeat.stop_iff t).2 ht, OutdoorHeat.stop_requires_zero t ht s, hcc, ?_⟩
  rw [hcc]
  exact coolable_indoor_allowance_negated_all_readings (some t)

/-- 在第八条缩短工时档或限时档区间（`350 ≤ t < 400`），单位全天只安排恰好 6 小时（21600 秒）
露天作业、已采取轮休缩短措施且不安排加班、满足连续作业与避高温时段要求时，`meetsItem` 成立；
同一事实下（确认安排露天作业）第十七条第二款津贴在并列或共用天气前提读法下依然成立，
说明合规执行第八条排班限制本身并不豁免高温津贴。 -/
theorem art8_compliant_six_hour_schedule_keeps_allowance (t : Int) (ht : 350 ≤ t) (ht4 : t < 400)
    (canCool : FactStatus) (r : Reading) (hr : r = .separate ∨ r = .sharedWeather) :
    OutdoorHeat.meetsItem t (OutdoorHeat.Schedule.mk 21600 True False True True) ∧
    allowance.expected r (some t) .established canCool = .established := by
  have hw : weather.expected (some t) = .established := (published_iff (some t)).1.mpr ⟨t, rfl, ht⟩
  constructor
  · by_cases h37 : 370 ≤ t
    · have heq : OutdoorHeat.rule (.verified t) (some false) = .limited :=
        (OutdoorHeat.limited_iff t).2 ⟨h37, ht4⟩
      simp only [OutdoorHeat.meetsItem, heq]
      exact ⟨by decide, trivial, trivial⟩
    · have h35 : t < 370 := by omega
      have heq : OutdoorHeat.rule (.verified t) (some false) = .shortenAndNoOvertime :=
        (OutdoorHeat.shorten_iff t).2 ⟨ht, h35⟩
      simp only [OutdoorHeat.meetsItem, heq]
      exact ⟨trivial, by simp⟩
  · rcases hr with rfl | rfl
    · change ((weather.expected (some t)).and .established).or (FactStatus.not canCool) = .established
      rw [hw]
      cases canCool <;> rfl
    · change (weather.expected (some t)).and (FactStatus.established.or (FactStatus.not canCool)) =
        .established
      rw [hw]
      cases canCool <;> rfl

/-- 低于第八条第（一）项第 3 目 35℃ 起点时，排班模型 `meetsItem` 对该项不作约束（等价于真），
但“第八条本项不设排班上限”不等于整体合法，也不排除第十七条第二款因场所降温失败产生津贴。
这里同时对照最低可达温度 `best ≥ 330` 下并列读法与共用天气前提读法的分叉结果。 -/
theorem below_threshold_meetsItem_neutral_for_allowance (t best : Int) (ht : t < 350)
    (hbest : 330 ≤ best) (s : OutdoorHeat.Schedule) :
    (OutdoorHeat.meetsItem t s ↔ True) ∧
    OutdoorHeat.rule (.verified t) (some false) = .belowThreshold ∧
    allowance.expected .separate (some t) .established (canCoolAtBest.expected best) = .established ∧
    allowance.expected .sharedWeather (some t) .established (canCoolAtBest.expected best) = .negated := by
  have hbelow : OutdoorHeat.rule (.verified t) (some false) = .belowThreshold :=
    (OutdoorHeat.below_iff t).2 ht
  have hw : weather.expected (some t) = .negated :=
    by simp [weather, show ¬ (350 ≤ t) by omega]
  have h2 : ¬ best < 330 := by omega
  have hcc : canCoolAtBest.expected best = .negated := by simp [canCoolAtBest, h2]
  refine ⟨by simp [OutdoorHeat.meetsItem, hbelow], hbelow, ?_, ?_⟩
  · change ((weather.expected (some t)).and .established).or
      (FactStatus.not (canCoolAtBest.expected best)) = .established
    rw [hcc]
    cases weather.expected t <;> rfl
  · change (weather.expected (some t)).and
      (FactStatus.established.or (FactStatus.not (canCoolAtBest.expected best))) = .negated
    rw [hcc, hw]
    rfl

/-- 第十一条第二款两项禁令均未触发（未以钱物替代饮料、未以饮料充抵津贴），
并不意味第十一条第一款实物供给已足量合规：只要供给义务成立且实物存在缺项，
供给不足责任依然成立，同时高温津贴义务也不因已发津贴或已供饮料而被吞并。
（本命题为基线 `supply_breach_iff`、`separate_iff` 等刻画在具体场景下的组合实例。） -/
theorem prohibitions_flags_do_not_discharge_supply (t : Int) (ht : 350 ≤ t)
    (q h m : FactStatus) (short : missingSupplies.expected q h m = .established) :
    prohibitions.expected .negated .negated = (.negated, .negated) ∧
    supplyBreach.expected .negated (some t) .established q h m = .established ∧
    (candidateRule.expected .separate).holds
      (WorkFacts.mk .established (some t) .established .established) := by
  refine ⟨rfl, (emergency_exception_scoped_to_art8 t ht .established q h m short
    .unverified).2.2.2, ?_⟩
  change allowance.expected .separate (some t) .established .established = .established
  exact (emergency_exception_scoped_to_art8 t ht .established q h m short .unverified).2.1

/-- 并列读法与共用天气前提读法虽在全局不等价，但在“已核实日最高气温达 35℃ 以上且
安排室外露天作业”的共同定义域上，对任意降温能力事实给出完全相同的成立结论。
公开候选的 `holds` 在该定义域上经 `Interpretation.EquivalentOn` 严格等价。 -/
theorem separate_shared_equivalent_on_hot_outdoor :
    Interpretation.EquivalentOn
      (fun wf : WorkFacts => (∃ t, wf.published = some t ∧ 350 ≤ t) ∧ wf.outdoor = .established)
      (candidateRule.expected .separate).holds (candidateRule.expected .sharedWeather).holds := by
  intro wf hwf
  rcases hwf with ⟨⟨t, hpub, ht⟩, hout⟩
  have hw : weather.expected (some t) = .established := (published_iff (some t)).1.mpr ⟨t, rfl, ht⟩
  change allowance.expected .separate wf.published wf.outdoor wf.canCool = .established ↔
    allowance.expected .sharedWeather wf.published wf.outdoor wf.canCool = .established
  rw [hpub, hout]
  change (((weather.expected (some t)).and .established).or (FactStatus.not wf.canCool) = .established) ↔
    ((weather.expected (some t)).and (FactStatus.established.or (FactStatus.not wf.canCool)) = .established)
  rw [hw]
  cases wf.canCool <;> decide

/-- 两个公开候选在全域上不等价（见证同时取 34.9℃、非露天、不能有效降温至 33℃ 以下）；
本定理只否定全域等价，不主张逐一删除单个前提均会失效：在已达 35℃ 以上（不要求露天）的
定义域上两读法仍等价，仅“达 35℃ 以上”前提不能删去。 -/
theorem separate_shared_domain_boundary_witness :
    ¬ ∀ wf : WorkFacts,
      ((candidateRule.expected .separate).holds wf ↔
        (candidateRule.expected .sharedWeather).holds wf) := by
  intro h
  have hw := h (WorkFacts.mk .established (some 349) .negated .negated)
  have hsep : (candidateRule.expected .separate).holds
      (WorkFacts.mk .established (some 349) .negated .negated) := by
    change allowance.expected .separate (some 349) .negated .negated = .established
    decide
  have hsh : ¬ (candidateRule.expected .sharedWeather).holds
      (WorkFacts.mk .established (some 349) .negated .negated) := by
    change ¬ (allowance.expected .sharedWeather (some 349) .negated .negated = .established)
    decide
  exact hsh (hw.mp hsep)

-- 跨模型回归算例：覆盖 34.9、35.0、35.1、36.9、37.0、37.1、39.9、40.0、40.1℃ 联合输出，
-- 以及紧急例外/降温失败组合，不是单独温度边界定理的重复。
example :
    (List.map (fun t => (OutdoorHeat.rule (.verified t) (some false),
        weather.expected (some t))) [349, 350, 351, 369, 370, 371, 399, 400, 401]) =
      [((.belowThreshold : OutdoorHeat.Rule), (.negated : FactStatus)),
       (.shortenAndNoOvertime, .established),
       (.shortenAndNoOvertime, .established), (.shortenAndNoOvertime, .established),
       (.limited, .established), (.limited, .established), (.limited, .established),
       (.stop, .established), (.stop, .established)] := by decide

example :
    OutdoorHeat.rule (.verified 350) (some false) = .shortenAndNoOvertime ∧
    OutdoorHeat.rule (.verified 350) (some true) = .emergencyException ∧
    (candidateRule.expected .sharedWeather).holds
      (WorkFacts.mk .established (some 350) .established .established) := by
  refine ⟨rfl, rfl, ?_⟩
  change allowance.expected .sharedWeather (some 350) .established .established = .established
  decide

example :
    allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 330) = .established ∧
    allowance.expected .separate (some 349) .negated (canCoolAtBest.expected 329) = .negated := by
  decide

end CnLaw.Semantics.HeatBenefits
