import CnLaw.Kernel.Organization

/-!
# 全国 300 部现行法律语义体检与 Z3 发现：刑法与诉讼程序法部门纯 Lean 4.36.0 形式化证明

本模块对 `reports/national_300_semantic_audit/08_criminal.md`（共 12 项，含 6 项高优先级）、
`reports/national_300_semantic_audit/09_procedural.md`（共 23 项，含 4 项高优先级）以及
`results/national_300_z3/z3_findings.json` 诉讼程序法部门尚未证成的 Z3 发现（`241d186f57b0`
《引渡法》第 25 条）中全部可形式化的新发现（覆盖刑法 5 项高优先级 + 5 项常规留存，另 #01《刑法》
第 333 条已交叉链接至 `NationalSweepDiscoveries.lean`；以及程序法全部 4 项高优先级 + 13 项常规留存）
给出纯 Lean 4.36.0 形式化模型、反例见证、全称刻画与修法补丁证明。

全部证明零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零 `set_option maxRecDepth`、
零自定义 `axiom`，仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.CriminalProcedural

/-! # 第一部分：刑法部门（08_criminal.md） -/

/-! ## 1. 刑法第37条之一 × 第76条：职业禁止起算点遗漏缓刑考验期满（刑法高优先级 #02） -/

inductive CriminalExecEndKind where
  | prisonTermServed          -- 刑罚执行完毕
  | paroleGranted             -- 假释
  | probationPeriodCompleted  -- 缓刑考验期满（第76条：原判刑罚不再执行）
  deriving DecidableEq, Repr

/-- 《刑法》第37条之一字面起算点仅列“刑罚执行完毕之日”与“假释之日”，缓刑考验期满返回 `none`。 -/
def criminalArt37_1LiteralStartDay (k : CriminalExecEndKind) (endDay : Nat) : Option Nat :=
  match k with
  | .prisonTermServed         => some endDay
  | .paroleGranted            => some endDay
  | .probationPeriodCompleted => none

/-- 修法补丁：将缓刑考验期满之日同步纳入职业禁止起算点。 -/
def criminalArt37_1PatchedStartDay (_k : CriminalExecEndKind) (endDay : Nat) : Nat :=
  endDay

theorem criminal_art37_1_probation_start_date_empty (d : Nat) :
    criminalArt37_1LiteralStartDay .probationPeriodCompleted d = none ∧
    criminalArt37_1LiteralStartDay .prisonTermServed d = some d ∧
    criminalArt37_1LiteralStartDay .paroleGranted d = some d ∧
    criminalArt37_1PatchedStartDay .probationPeriodCompleted d = d := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. 刑法第69条：有期徒刑吸收拘役在刑期交叉区间致增加犯罪反减刑（刑法高优先级 #03） -/

/-- 《刑法》第69条字面实际执行月数：
- 仅数罪拘役并罚（`imprisonMonths = none`）：最高可达 12 个月（第69条第1款）；
- 数罪中增加一罪判处有期徒刑（`imprisonMonths = some im`，依第45条最低 6 个月）：
  依第69条第2款“数罪中有判处有期徒刑和拘役的，执行有期徒刑”，拘役全部被吸收，仅执行 `im` 个月。 -/
def criminalArt69ExecutedMonths (detentionMonths : Nat) (imprisonMonths : Option Nat) : Nat :=
  match imprisonMonths with
  | none    => detentionMonths
  | some im => im

/-- 精确倒挂反例：两罪拘役并罚 12 个月，另加一罪判 6 个月有期徒刑后，吸收规则使实际服刑骤降至 6 个月（反减刑 6 个月）。 -/
theorem criminal_art69_absorption_inversion_witness :
    criminalArt69ExecutedMonths 12 none = 12 ∧
    criminalArt69ExecutedMonths 12 (some 6) = 6 ∧
    criminalArt69ExecutedMonths 12 (some 6) + 6 = criminalArt69ExecutedMonths 12 none := by
  decide

/-- 全称倒挂区间刻画与修法补丁：
对任意 `6 ≤ im < det ≤ 12`，增加一罪判处 `im` 个月有期徒刑恒严格减少实际服刑月数；
修法设定“执行刑期不得低于原拘役并罚总和（`max det im`）”后全称单调不降。 -/
def criminalArt69PatchedExecutedMonths (detentionMonths : Nat) (imprisonMonths : Option Nat) : Nat :=
  match imprisonMonths with
  | none    => detentionMonths
  | some im => max detentionMonths im

theorem criminal_art69_universal_inversion_and_patch (det im : Nat)
    (_hImMin : 6 ≤ im) (hCross : im < det) (_hDetMax : det ≤ 12) :
    criminalArt69ExecutedMonths det (some im) < criminalArt69ExecutedMonths det none ∧
    criminalArt69PatchedExecutedMonths det none ≤ criminalArt69PatchedExecutedMonths det (some im) := by
  simp only [criminalArt69ExecutedMonths, criminalArt69PatchedExecutedMonths]
  omega

/-! ## 3. 刑法第145、146、147、148条：单纯生产未销售时 50%–200% 销售金额罚金坍缩为零（刑法高优先级 #04 #06，常规 #07 #08） -/

/-- 《刑法》第145、146、147、148条比例罚金合法区间（精确整数乘法，零浮点）：
“销售金额百分之五十以上二倍以下罚金”，即 `sales ≤ 2 * fine ∧ fine ≤ 2 * sales`。 -/
def criminalProductFineValid (sales fine : Nat) : Prop :=
  sales ≤ 2 * fine ∧ fine ≤ 2 * sales

/-- 严格归零冲突定理：单纯生产假农药/不符合标准化妆品/医械/电器并已造成法定危险或严重后果、但尚未销售（`sales = 0`）时，
任何正数罚金 `fine > 0` 均落于法定区间之外，与“并处/单处罚金”强制要求直接冲突。 -/
theorem criminal_art145_to_148_zero_sales_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    ¬ criminalProductFineValid 0 fine := by
  intro h
  unfold criminalProductFineValid at h
  omega

/-- 修法补丁：未销售时以货值金额替补计罚基数（`base = max sales goodsValue`），
只要货值 `goodsValue > 0`，恒存在合法正罚金（例如 `fine = goodsValue`）。 -/
def criminalProductFinePatched (sales goodsValue fine : Nat) : Prop :=
  criminalProductFineValid (max sales goodsValue) fine

theorem criminal_art145_to_148_patched_positive_fine (goodsValue : Nat) (hPos : 0 < goodsValue) :
    ∃ fine : Nat, 0 < fine ∧ criminalProductFinePatched 0 goodsValue fine := by
  refine ⟨goodsValue, hPos, ?_⟩
  unfold criminalProductFinePatched criminalProductFineValid
  omega

/-! ## 4. 刑法第205、206、208条：购买伪造增值税专用发票基础档（5 年）重于伪造/出售/虚开（3 年）且增行为反降刑（刑法高优先级 #05） -/

inductive VatInvoiceOffenseBase where
  | art205_falseIssue          -- 第205条第1款基础档：最高 3 年（36 个月）
  | art206_forgeOrSellForged   -- 第206条第1款基础档：最高 3 年（36 个月）
  | art208_1_buyForgedOnly     -- 第208条第1款基础档：最高 5 年（60 个月）
  | art208_2_buyThenFalseIssue -- 第208条第2款转致第205条基础档：最高 3 年（36 个月）
  | art208_2_buyThenSell       -- 第208条第2款转致第206条基础档：最高 3 年（36 个月）
  deriving DecidableEq, Repr

def vatInvoiceBaseMaxMonths : VatInvoiceOffenseBase → Nat
  | .art205_falseIssue          => 36
  | .art206_forgeOrSellForged   => 36
  | .art208_1_buyForgedOnly     => 60
  | .art208_2_buyThenFalseIssue => 36
  | .art208_2_buyThenSell       => 36

/-- 双重法定刑倒挂定理：
1. 下游单纯购买伪造发票（60 个月）法定最高刑严格重于上游伪造/出售（36 个月）；
2. 购买后进一步虚开或出售转致第205/206条基础档时，法定最高刑反而由 60 个月降至 36 个月（增加犯罪行为反降刑 24 个月）。 -/
theorem criminal_art208_double_sentencing_inversion :
    vatInvoiceBaseMaxMonths .art206_forgeOrSellForged < vatInvoiceBaseMaxMonths .art208_1_buyForgedOnly ∧
    vatInvoiceBaseMaxMonths .art208_2_buyThenFalseIssue < vatInvoiceBaseMaxMonths .art208_1_buyForgedOnly ∧
    vatInvoiceBaseMaxMonths .art208_2_buyThenSell < vatInvoiceBaseMaxMonths .art208_1_buyForgedOnly ∧
    vatInvoiceBaseMaxMonths .art208_2_buyThenFalseIssue + 24 = vatInvoiceBaseMaxMonths .art208_1_buyForgedOnly := by
  decide

/-! ## 5. 刑法第165条第2款 × 第1款：以公司重大损失入罪却按个人非法获利数额量刑致“有罪无档”（刑法常规 #09） -/

/-- 第165条第2款入罪条件：致使公司利益遭受重大损失（`companyLoss ≥ majorLossThr`）；
第1款两档量刑条件：个人获取非法利益数额巨大/特别巨大（`personalGain ≥ hugeGainThr`）。 -/
def criminalArt165Para2Guilty (majorLossThr companyLoss : Nat) : Bool :=
  decide (majorLossThr ≤ companyLoss)

inductive Art165Tier where
  | tier1_upTo3Years
  | tier2_3To7Years
  deriving DecidableEq, Repr

def criminalArt165Para1Tier (hugeGainThr extraHugeThr personalGain : Nat) : Option Art165Tier :=
  if extraHugeThr ≤ personalGain then
    some .tier2_3To7Years
  else if hugeGainThr ≤ personalGain then
    some .tier1_upTo3Years
  else
    none

theorem criminal_art165_para2_guilty_without_para1_tier
    (majorLossThr hugeGainThr extraHugeThr companyLoss : Nat)
    (hLoss : majorLossThr ≤ companyLoss) (hThr1 : 0 < hugeGainThr) (hThr2 : 0 < extraHugeThr) :
    criminalArt165Para2Guilty majorLossThr companyLoss = true ∧
    criminalArt165Para1Tier hugeGainThr extraHugeThr 0 = none := by
  unfold criminalArt165Para2Guilty criminalArt165Para1Tier
  have h1 : ¬ (extraHugeThr ≤ 0) := by omega
  have h2 : ¬ (hugeGainThr ≤ 0) := by omega
  simp [hLoss, h1, h2]

/-! ## 6. 反有组织犯罪法第36条 × 第37条：恶势力首要分子受第36条严格复核却漏于第37条强制通知（刑法常规 #10） -/

inductive OrganizedCrimeOffender where
  | mafiaLeader
  | mafiaMember
  | evilForceRingleader
  deriving DecidableEq, Repr

def aocArt36StrictReview : OrganizedCrimeOffender → Bool
  | .mafiaLeader         => true
  | .evilForceRingleader => true
  | .mafiaMember         => false

def aocArt37MandatoryHearingNotice : OrganizedCrimeOffender → Bool
  | .mafiaLeader         => true
  | .mafiaMember         => true
  | .evilForceRingleader => false

theorem antiOrganizedCrime_art36_art37_evil_force_ringleader_omitted :
    aocArt36StrictReview .evilForceRingleader = true ∧
    aocArt37MandatoryHearingNotice .evilForceRingleader = false := by
  decide

/-! ## 7. 反间谍法第62条第（一）至（三）项：16 状态真值表遗漏“非罪+有违法事实+与案有关+不应没收销毁”财物返还（刑法常规 #12） -/

structure CounterEspionagePropertyState where
  isCrime                  : Bool
  hasIllegalFact           : Bool
  relatedToCase            : Bool
  confiscableOrDestroyable : Bool
  deriving DecidableEq, Repr

inductive PropertyDisposal62 where
  | criminalTransfer      -- 第(一)项：涉嫌犯罪移送
  | confiscateOrDestroy   -- 第(二)项：非罪有违法事实且依法应没收/销毁
  | releaseAndReturn      -- 第(三)项：无违法事实或与案无关解除返还
  deriving DecidableEq, Repr

def counterEspionageArt62Literal (s : CounterEspionagePropertyState) : Option PropertyDisposal62 :=
  if s.isCrime then
    some .criminalTransfer
  else if s.hasIllegalFact && s.confiscableOrDestroyable then
    some .confiscateOrDestroy
  else if !s.hasIllegalFact || !s.relatedToCase then
    some .releaseAndReturn
  else
    none

/-- 修法补丁：第(三)项补足“或者虽有违法事实但不属于依法应当没收、销毁的财物”，全称覆盖全部 16 种布尔组合。 -/
def counterEspionageArt62Patched (s : CounterEspionagePropertyState) : PropertyDisposal62 :=
  if s.isCrime then
    .criminalTransfer
  else if s.hasIllegalFact && s.confiscableOrDestroyable then
    .confiscateOrDestroy
  else
    .releaseAndReturn

theorem counterEspionage_art62_non_confiscable_related_property_gap :
    (counterEspionageArt62Literal ⟨false, true, true, false⟩ = none) ∧
    (∀ s : CounterEspionagePropertyState,
      counterEspionageArt62Literal s = none ↔ s = ⟨false, true, true, false⟩) := by
  constructor
  · rfl
  · intro ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ========================================================================== -/
/-! # 第二部分：诉讼与非诉讼程序法部门（09_procedural.md）                         -/
/-! ========================================================================== -/

/-! ## 8. 海事诉讼特别程序法第86条：首句与次句“或/或”德摩根逻辑直接抵触（程序法高优先级 #01） -/

/-- 第86条首句授权资格：“国家授权或者其他具有专业资格”（`stateAuth ∨ profQual`）；
次句字面排除条件：“非经国家授权或者未取得专业资格”（`¬stateAuth ∨ ¬profQual`）。 -/
def maritimeArt86Permitted (stateAuth profQual : Bool) : Bool :=
  stateAuth || profQual

def maritimeArt86LiteralExcluded (stateAuth profQual : Bool) : Bool :=
  !stateAuth || !profQual

/-- 修法补丁：次句将“或者”改为“且”（`¬stateAuth ∧ ¬profQual`），与首句构成严格布尔互补。 -/
def maritimeArt86PatchedExcluded (stateAuth profQual : Bool) : Bool :=
  !stateAuth && !profQual

/-- 德摩根矛盾定理：
1. 仅具国家授权 `(true, false)` 与仅具专业资格 `(false, true)` 两类主体同时被首句允许、被次句排除；
2. 修订次句为合取后，对全部布尔组合恒满足 `excluded = !permitted`。 -/
theorem maritimeProcedure_art86_de_morgan_contradiction_and_patch :
    (maritimeArt86Permitted true false = true ∧ maritimeArt86LiteralExcluded true false = true) ∧
    (maritimeArt86Permitted false true = true ∧ maritimeArt86LiteralExcluded false true = true) ∧
    (∀ a b : Bool, maritimeArt86PatchedExcluded a b = !maritimeArt86Permitted a b) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro a b
  cases a <;> cases b <;> rfl

/-! ## 9. 刑事诉讼法第96条 × 第80、94条：法院决定逮捕释放或变更时通知对象空集（程序法高优先级 #02） -/

inductive ArrestOrigin where
  | procuratorateApproved   -- 检察院批准逮捕
  | procuratorateDecided    -- 检察院决定逮捕
  | courtDecided            -- 法院决定逮捕（第80、94条）
  deriving DecidableEq, Repr

inductive NoticeTargetOrgan where
  | approvingProcuratorate
  | decidingProcuratorate
  | decidingCourt
  deriving DecidableEq, Repr

/-- 第96条字面仅通知“原批准的人民检察院”。 -/
def cplArt96LiteralNoticeTarget : ArrestOrigin → Option NoticeTargetOrgan
  | .procuratorateApproved => some .approvingProcuratorate
  | .procuratorateDecided  => none
  | .courtDecided          => none

def cplArt96PatchedNoticeTarget : ArrestOrigin → NoticeTargetOrgan
  | .procuratorateApproved => .approvingProcuratorate
  | .procuratorateDecided  => .decidingProcuratorate
  | .courtDecided          => .decidingCourt

theorem cpl_art96_court_decided_arrest_notice_empty :
    cplArt96LiteralNoticeTarget .courtDecided = none ∧
    cplArt96LiteralNoticeTarget .procuratorateApproved = some .approvingProcuratorate ∧
    cplArt96PatchedNoticeTarget .courtDecided = .decidingCourt := by
  decide

/-! ## 10. 仲裁法第67条 × 第78、82、89条：临时仲裁无仲裁机构致裁决书盖章要件客观不能（程序法高优先级 #03） -/

inductive ArbitrationMode where
  | institutional (institutionName : String)
  | adHoc  -- 第82条临时仲裁：不设第89条所称仲裁机构
  deriving DecidableEq, Repr

def arbitrationInstitution : ArbitrationMode → Option String
  | .institutional name => some name
  | .adHoc              => none

/-- 第67条（经第78条准用于涉外章）强制要求“加盖仲裁机构印章”。 -/
def arbitrationArt67LiteralSealFeasible (m : ArbitrationMode) : Bool :=
  (arbitrationInstitution m).isSome

def arbitrationArt67PatchedFormFeasible (_m : ArbitrationMode) : Bool :=
  true

theorem arbitration_art67_art82_adhoc_seal_impossible :
    arbitrationArt67LiteralSealFeasible .adHoc = false ∧
    (∀ name : String, arbitrationArt67LiteralSealFeasible (.institutional name) = true) ∧
    (∀ m : ArbitrationMode, arbitrationArt67PatchedFormFeasible m = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl

/-! ## 11. 引渡法第25条 × 第26条：7 日报请复核与 10 日意见期倒挂（程序法高优先级 #04，兼覆 Z3 `241d186f57b0`） -/

/-- 第25条第1款：高院自作出裁定之日起 7 日内报请最高法复核（`submitDay ≤ 7`）；
第25条第2款：被请求引渡人及其律师自宣读裁定之日起 10 日内提出意见（`objectionDay ≤ 10`）；
第25–26条未要求最高法等待 10 日期满（仅要求复核日在报请日之后：`submitDay ≤ spcRulingDay`）。 -/
def extraditionArt25LiteralPrematureRuling (submitDay spcRulingDay objectionDay : Nat) : Prop :=
  submitDay ≤ 7 ∧ submitDay ≤ spcRulingDay ∧ objectionDay ≤ 10 ∧ spcRulingDay < objectionDay

/-- 精确见证与第 8–10 日全窗口冲突定理：
1. 1 月 1 日报请、1 月 2 日核准、1 月 10 日提意见完全满足第25条字面程序，却使意见权落空；
2. 对被请求引渡人在第 8、9、10 日（共 3 日报请期满后窗口）提出的任何合法意见，
   均存在合规的 7 日内报请与第 7 日即核准情形使其意见权落空。 -/
theorem extradition_art25_premature_approval_witness_and_window (objectionDay : Nat)
    (hLo : 8 ≤ objectionDay) (hHi : objectionDay ≤ 10) :
    extraditionArt25LiteralPrematureRuling 1 2 10 ∧
    extraditionArt25LiteralPrematureRuling 7 7 objectionDay := by
  unfold extraditionArt25LiteralPrematureRuling
  omega

/-- 修法补丁：明定最高法须待 10 日意见期届满后（`10 < spcRulingDay`）方可作出核准裁定，
全称保证一切合法期限内的意见均先于核准裁定到达。 -/
theorem extradition_art25_patched_waits_for_objection_period
    (spcRulingDay objectionDay : Nat) (hWait : 10 < spcRulingDay) (hObj : objectionDay ≤ 10) :
    objectionDay < spcRulingDay := by
  omega

/-! ## 12. 仲裁法第47、51条：书面仲裁无开庭时回避申请期限锚点为空（程序法常规 #05） -/

/-- 第51条允许开庭审理（至少存在首次开庭日）或协议不开庭书面审理（`hearings = []`）；
第47条回避申请期限仅锚定“首次开庭前”（`head?`）与“最后一次开庭终结前”（`getLast?`）。 -/
inductive ArbitrationHearingMode where
  | oral (firstDay : Nat) (laterDays : List Nat)
  | writtenOnly
  deriving DecidableEq, Repr

def arbitrationHearingSchedule : ArbitrationHearingMode → List Nat
  | .oral d ds   => d :: ds
  | .writtenOnly => []

def arbitrationArt47RecusalAnchors (m : ArbitrationHearingMode) : Option Nat × Option Nat :=
  let hs := arbitrationHearingSchedule m
  (hs.head?, hs.getLast?)

theorem arbitration_art47_art51_written_proceedings_no_recusal_anchor (firstDay : Nat) :
    arbitrationArt47RecusalAnchors .writtenOnly = (none, none) ∧
    (arbitrationArt47RecusalAnchors (.oral firstDay [])).1 = some firstDay ∧
    (arbitrationArt47RecusalAnchors (.oral firstDay [])).2 = some firstDay := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 13. 刑事诉讼法第172、175条：自行补充侦查无“移送检察院”动作致起诉期限重算失配（程序法常规 #06） -/

inductive SuppInvestMode where
  | returnedToPolice
  | procuratorateSelf
  deriving DecidableEq, Repr

/-- 第175条第3款字面仅在“补充侦查完毕移送人民检察院后”重新计算审查起诉期限。 -/
def cplArt175LiteralRestartsClock : SuppInvestMode → Bool
  | .returnedToPolice  => true
  | .procuratorateSelf => false

/-- 算例：第 25 日决定自行补充侦查 30 日，完毕时已累计 55 日 > 第172条 30 日期限，却未触发字面重算条件。 -/
theorem cpl_art172_art175_self_supp_invest_clock_clash :
    cplArt175LiteralRestartsClock .procuratorateSelf = false ∧
    cplArt175LiteralRestartsClock .returnedToPolice = true ∧
    (25 + 30 : Nat) > 30 := by
  decide

/-! ## 14. 刑事诉讼法第156、160条：身份不明且事实未清时侦查羁押 2 个月上限永不触发（程序法常规 #07） -/

/-- 第160条将身份不明者侦查羁押起算点推迟至“查清身份之日”；当身份未查清且事实未清时，
无论实际已羁押多少日 `elapsedDays`，第156条计入羁押天数恒为 0，永远不触发 60 日上限。 -/
def cplArt156CountedDays (identityKnown : Bool) (elapsedDays : Nat) : Nat :=
  if identityKnown then elapsedDays else 0

theorem cpl_art156_art160_unidentified_detention_cap_never_fires (elapsedDays : Nat) :
    cplArt156CountedDays false elapsedDays ≤ 60 := by
  simp [cplArt156CountedDays]

/-! ## 15. 引渡法第18、28、29、31条：正式请求到达后外交部因补正逾期终止案件时强制措施解除触发全假（程序法常规 #08） -/

structure ExtraditionCustodyState where
  formalRequestReceived : Bool
  supplementOverdue     : Bool
  mfaTerminated         : Bool
  courtDenyRuling       : Bool
  stateCouncilDeny      : Bool
  deriving DecidableEq, Repr

def extraditionArt31Release (s : ExtraditionCustodyState) : Bool := !s.formalRequestReceived
def extraditionArt28Release (s : ExtraditionCustodyState) : Bool := s.courtDenyRuling
def extraditionArt29Release (s : ExtraditionCustodyState) : Bool := s.stateCouncilDeny

def extraditionAnyStatutoryRelease (s : ExtraditionCustodyState) : Bool :=
  extraditionArt31Release s || extraditionArt28Release s || extraditionArt29Release s

def extraditionPatchedRelease (s : ExtraditionCustodyState) : Bool :=
  extraditionAnyStatutoryRelease s || s.mfaTerminated

theorem extradition_art18_termination_no_statutory_release_trigger :
    (∃ s : ExtraditionCustodyState, s.mfaTerminated = true ∧ extraditionAnyStatutoryRelease s = false) ∧
    (∀ s : ExtraditionCustodyState, s.mfaTerminated = true → extraditionPatchedRelease s = true) := by
  constructor
  · exact ⟨⟨true, true, true, false, false⟩, rfl, rfl⟩
  · intro s hs
    simp [extraditionPatchedRelease, hs]

/-! ## 16. 刑事诉讼法第193条：近亲属免于强制到庭却仍落入无除外但书之训诫/10 日拘留制裁（程序法常规 #09） -/

inductive WitnessRelation where
  | ordinary
  | spouseParentChild
  deriving DecidableEq, Repr

def cplArt193MayCompelAppearance : WitnessRelation → Bool
  | .ordinary          => true
  | .spouseParentChild => false

def cplArt193LiteralMayDetain10Days (_ : WitnessRelation) : Bool := true

theorem cpl_art193_close_relative_exempt_yet_detainable :
    cplArt193MayCompelAppearance .spouseParentChild = false ∧
    cplArt193LiteralMayDetain10Days .spouseParentChild = true := by
  decide

/-! ## 17. 刑事诉讼法第265、268条：监狱管理机关/公安机关批准的暂予监外执行缺少收监决定主体（程序法常规 #10） -/

inductive TempReleaseApprover where
  | court
  | provincialPrisonAdmin
  | municipalPublicSecurity
  deriving DecidableEq, Repr

def cplArt268LiteralRevocationDecider : TempReleaseApprover → Option String
  | .court                   => some "人民法院"
  | .provincialPrisonAdmin   => none
  | .municipalPublicSecurity => none

theorem cpl_art268_non_court_approver_missing_revocation_organ :
    cplArt268LiteralRevocationDecider .provincialPrisonAdmin = none ∧
    cplArt268LiteralRevocationDecider .municipalPublicSecurity = none ∧
    (cplArt268LiteralRevocationDecider .court).isSome = true := by
  decide

/-! ## 18. 农村土地承包经营纠纷调解仲裁法第24、25、31条：5 个工作日开庭通知与 10 日答辩期冲突（程序法常规 #11） -/

/-- 以星期一为第 0 日的精确日历工作日判定（`d % 7 < 5` 为周一至周五工作日，`5`/`6` 为周末）。 -/
def isWorkday (day : Nat) : Bool := decide (day % 7 < 5)

/-- 计算严格介于 `startDay` 之后至 `endDay` 之前（不含两端，即整日区间 `(startDay, endDay)`）的工作日数。 -/
def workdaysBetween (startDay endDay : Nat) : Nat :=
  let rec go (d fuel acc : Nat) : Nat :=
    match fuel with
    | 0     => acc
    | k + 1 => go (d + 1) k (if isWorkday d then acc + 1 else acc)
  go (startDay + 1) (endDay - startDay - 1) 0

/-- 精确日历反例：第 0 日（周一）向被申请人送达申请书并通知第 8 日（下周二）开庭；
中间共有 5 个完整工作日（第 1、2、3、4、7 日），满足第31条“开庭 5 个工作日前通知”，
但第 8 日严格早于第25条 10 日答辩期届满（第 10 日），压缩被申请人 2 日法定答辩期。 -/
theorem ruralLandArb_art25_art31_hearing_cuts_defense_period :
    workdaysBetween 0 8 = 5 ∧
    5 ≤ workdaysBetween 0 8 ∧
    (8 : Nat) < 10 := by
  decide

/-- 修法补丁：明定开庭日期不得早于送达后 10 日答辩期届满（`serviceDay + 10 ≤ hearingDay`），
全称保证完整 10 日答辩权不受开庭通知压缩。 -/
theorem ruralLandArb_patched_preserves_defense_period (serviceDay hearingDay : Nat)
    (h : serviceDay + 10 ≤ hearingDay) :
    ∀ d : Nat, d < serviceDay + 10 → d < hearingDay := by
  intro d hd
  omega

/-! ## 19. 农村土地承包经营纠纷调解仲裁法第34、35条：申请人缺席且存在反请求时既不得终止亦无明文缺席裁决（程序法常规 #14） -/

structure LandArbAttendance where
  claimantAbsent   : Bool
  respondentAbsent : Bool
  hasCounterclaim  : Bool
  deriving DecidableEq, Repr

/-- 第34条：有反请求时不得终止仲裁；第35条第2款：字面仅对原“被申请人”缺席授权缺席裁决。 -/
def landArbArt34CanTerminate (a : LandArbAttendance) : Bool :=
  a.claimantAbsent && !a.hasCounterclaim

def landArbArt35LiteralCanDefaultAward (a : LandArbAttendance) : Bool :=
  a.respondentAbsent

def landArbArt35PatchedCanDefaultAward (a : LandArbAttendance) : Bool :=
  a.respondentAbsent || (a.claimantAbsent && a.hasCounterclaim)

theorem ruralLandArb_art34_art35_claimant_default_with_counterclaim_deadlock :
    (∃ a : LandArbAttendance,
      a.claimantAbsent = true ∧ landArbArt34CanTerminate a = false ∧ landArbArt35LiteralCanDefaultAward a = false) ∧
    (∀ a : LandArbAttendance,
      a.claimantAbsent = true → landArbArt34CanTerminate a = true ∨ landArbArt35PatchedCanDefaultAward a = true) := by
  constructor
  · exact ⟨⟨true, false, true⟩, rfl, rfl, rfl⟩
  · intro ⟨c, r, h⟩ hc
    cases c <;> cases r <;> cases h <;> simp_all [landArbArt34CanTerminate, landArbArt35PatchedCanDefaultAward]

/-! ## 20. 刑事诉讼法第236条第3款 × 第227、237条：再发回禁止条款漏列自诉人单独上诉（程序法常规 #15） -/

inductive CriminalAppealInitiator where
  | defendant
  | procuratorate
  | privateProsecutor
  deriving DecidableEq, Repr

def cplArt227AppealAllowed (_ : CriminalAppealInitiator) : Bool := true

def cplArt236Para3SecondRemandBarred : CriminalAppealInitiator → Bool
  | .defendant         => true
  | .procuratorate     => true
  | .privateProsecutor => false

theorem cpl_art236_para3_omits_private_prosecutor_appeal :
    cplArt227AppealAllowed .privateProsecutor = true ∧
    cplArt236Para3SecondRemandBarred .privateProsecutor = false := by
  decide

/-! ## 21. 民事诉讼法第200条：无近亲属或唯一近亲属即申请人时法定代理人候选集为空（程序法常规 #17） -/

/-- 第200条法定代理人池：公民近亲属列表中排除申请人本人（`relatives.filter (· != applicant)`）。 -/
def civilProcArt200EligibleAgents {Person : Type} [DecidableEq Person]
    (relatives : List Person) (applicant : Person) : List Person :=
  relatives.filter (fun p => decide (p ≠ applicant))

/-- 全称空集定理：对任意人物类型与申请人 `a`，当公民无近亲属（`[]`）或唯一近亲属即申请人（`[a]`）时，
法定近亲属代理人候选池严格为空，既无法直接代理，亦无法在“其中一人”中指定。 -/
theorem civilProc_art200_empty_representative_pool {Person : Type} [DecidableEq Person] (a : Person) :
    civilProcArt200EligibleAgents ([] : List Person) a = [] ∧
    civilProcArt200EligibleAgents [a] a = [] := by
  unfold civilProcArt200EligibleAgents
  simp

/-! ## 22. 刑事诉讼法第40条 × 第51条：自诉案件辩护律师阅卷权字面倒挂于非律师辩护人（程序法常规 #19） -/

inductive CriminalCaseTrack where
  | publicProsecution
  | privateProsecution
  deriving DecidableEq, Repr

inductive DefenderKind where
  | lawyer
  | nonLawyer
  deriving DecidableEq, Repr

/-- 第40条第1句（审查起诉之日起律师阅卷）仅在公诉案件存在审查起诉环节；
第2句（经法院/检察院许可阅卷）字面仅写“其他辩护人”（非律师）。 -/
def cplArt40LiteralFileAccess (t : CriminalCaseTrack) (d : DefenderKind) : Bool :=
  match t, d with
  | .publicProsecution,  .lawyer    => true
  | _,                   .nonLawyer => true
  | .privateProsecution, .lawyer    => false

theorem cpl_art40_art51_private_prosecution_lawyer_access_inversion :
    cplArt40LiteralFileAccess .privateProsecution .lawyer = false ∧
    cplArt40LiteralFileAccess .privateProsecution .nonLawyer = true ∧
    cplArt40LiteralFileAccess .publicProsecution .lawyer = true := by
  decide

/-! ## 23. 民事诉讼法第37、38、39条：四级法院体系下最高人民法院无上级可报请指定或批准（程序法常规 #21） -/

inductive CourtLevel where
  | basic
  | intermediate
  | high
  | supreme
  deriving DecidableEq, Repr

def superiorCourt : CourtLevel → Option CourtLevel
  | .basic        => some .intermediate
  | .intermediate => some .high
  | .high         => some .supreme
  | .supreme      => none

theorem civilProc_art37_to_39_supreme_court_has_no_superior :
    superiorCourt .supreme = none ∧
    (superiorCourt .basic).isSome = true ∧
    (superiorCourt .intermediate).isSome = true ∧
    (superiorCourt .high).isSome = true := by
  decide

/-! ## 24. 海事诉讼特别程序法第108条：“基金设立期间”利息口径致担保数额重复计息或接受时无终点（程序法常规 #23） -/

/-- 第108条第1款：基金数额 = 责任限额 `limit` + 事故日至设立日利息 `preInterest`。 -/
def maritimeFundAmount (limit preInterest : Nat) : Nat :=
  limit + preInterest

/-- 读法 A（“基金设立期间”指事故日至设立日）：担保数额 = 基金数额 + 同一段利息 = `limit + 2 * preInterest`。 -/
def maritimeGuaranteeReadingA (limit preInterest : Nat) : Nat :=
  maritimeFundAmount limit preInterest + preInterest

/-- 读法 B（“基金设立期间”指设立后不确定期间）：担保数额 = 基金数额 + 设立后利息 `postInterest`。 -/
def maritimeGuaranteeReadingB (limit preInterest postInterest : Nat) : Nat :=
  maritimeFundAmount limit preInterest + postInterest

/-- 严格代数证明：
1. 读法 A 对任意正的设立前利息 `preInterest > 0` 必然导致双重计息（算例：限额 100 万、利息 5 万时基金 105 万而担保 110 万）；
2. 读法 B 下，不同未知设立后利息 `post1 ≠ post2` 给出不同担保数额，在接受担保设立基金时点无法唯一确定。 -/
theorem maritimeProcedure_art108_guarantee_double_interest_or_indeterminate
    (limit preInterest post1 post2 : Nat) (hPre : 0 < preInterest) (hDiff : post1 ≠ post2) :
    maritimeFundAmount 1_000_000 50_000 = 1_050_000 ∧
    maritimeGuaranteeReadingA 1_000_000 50_000 = 1_100_000 ∧
    maritimeFundAmount limit preInterest < maritimeGuaranteeReadingA limit preInterest ∧
    maritimeGuaranteeReadingB limit preInterest post1 ≠ maritimeGuaranteeReadingB limit preInterest post2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [maritimeFundAmount, maritimeGuaranteeReadingA]
    omega
  · simp only [maritimeFundAmount, maritimeGuaranteeReadingB]
    omega

/-! ## 7.5 《反电信网络诈骗法》第18条和第25条的支付结算监测范围

仅比较第25条第二款第四项及第18条第一、三款。第15条另有客户尽调义务，
第43条处罚违反第25条第二款的行为。此处不推定机构持牌、违法或受罚。
身份允许兼具。第25条的常设注意义务与对某次涉诈活动的处置分开判断，
不能要求先确认涉诈才开始监测。第18条第三款的措施选择仍取决于风险情况。 -/

open CnLaw.Organization

/-- 四个名称是可同时适用的身份词项。 -/
inductive TelecomRole where
  | telecomOperator
  | internetServiceProvider
  | bankingInstitution
  | nonBankPaymentInstitution
  deriving DecidableEq, Repr

def TelecomRole.text : TelecomRole → String
  | .telecomOperator => "电信业务经营者"
  | .internetServiceProvider => "互联网服务提供者"
  | .bankingInstitution => "银行业金融机构"
  | .nonBankPaymentInstitution => "非银行支付机构"

def art25Roles : List TelecomRole := [.telecomOperator, .internetServiceProvider]
def art18Roles : List TelecomRole := [.bankingInstitution, .nonBankPaymentInstitution]

/-- 仅就支付结算业务逐案核对。第18条第三款的异常风险由监测识别，独立于涉诈用途。 -/
structure PaymentMonitoringFacts where
  holds : TelecomRole → FactStatus
  paymentService : FactStatus
  fraudSupport : FactStatus
  abnormalAccountOrSuspiciousTransaction : FactStatus

/-- 判断某主体是否具有至少一种明列身份。缺乏其他身份信息时，不从已知身份反推。 -/
def listedRole (roles : List TelecomRole) (f : PaymentMonitoringFacts) : FactStatus :=
  FactStatus.any (roles.map f.holds)

/-- 第25条第二款第四项的常设监测范围，只核该机构涉及的支付结算业务。 -/
def art25PaymentMonitoring (f : PaymentMonitoringFacts) : FactStatus :=
  (listedRole art25Roles f).and f.paymentService

/-- 对利用该业务实施涉诈支持、帮助活动的个案处置。 -/
def art25PaymentResponse (f : PaymentMonitoringFacts) : FactStatus :=
  (art25PaymentMonitoring f).and f.fraudSupport

/-- 第18条第一款要求两类金融机构建立监测机制，账户也在范围内。 -/
def art18Monitoring (f : PaymentMonitoringFacts) : FactStatus :=
  listedRole art18Roles f

/-- 第18条第三款要求对识别出的异常账户和可疑交易采取必要防范措施。 -/
def art18RiskResponse (f : PaymentMonitoringFacts) : FactStatus :=
  (art18Monitoring f).and f.abnormalAccountOrSuspiciousTransaction

/-- 两个金融身份名称未在第25条第二款中明列。这里比较词项，不排斥身份重叠。 -/
theorem antiTelecomFraud_art25_named_roles :
    TelecomRole.bankingInstitution ∉ art25Roles ∧
    TelecomRole.nonBankPaymentInstitution ∉ art25Roles ∧
    TelecomRole.bankingInstitution ∈ art18Roles ∧
    TelecomRole.nonBankPaymentInstitution ∈ art18Roles := by decide

theorem art25_payment_monitoring_exact (f : PaymentMonitoringFacts) :
    art25PaymentMonitoring f =
      ((f.holds .telecomOperator).or (f.holds .internetServiceProvider)).and f.paymentService := by
  simp [art25PaymentMonitoring, listedRole, art25Roles, FactStatus.any, FactStatus.or_negated]

theorem art25_payment_response_iff (f : PaymentMonitoringFacts) :
    (art25PaymentResponse f = .established ↔
      ((f.holds .telecomOperator = .established ∨ f.holds .internetServiceProvider = .established) ∧
        f.paymentService = .established) ∧ f.fraudSupport = .established) ∧
    (art25PaymentResponse f = .negated ↔
      ((f.holds .telecomOperator = .negated ∧ f.holds .internetServiceProvider = .negated) ∨
        f.paymentService = .negated) ∨ f.fraudSupport = .negated) := by
  simp only [art25PaymentResponse, art25_payment_monitoring_exact, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_self]

theorem art18_monitoring_exact (f : PaymentMonitoringFacts) :
    art18Monitoring f = (f.holds .bankingInstitution).or (f.holds .nonBankPaymentInstitution) := by
  simp [art18Monitoring, listedRole, art18Roles, FactStatus.any, FactStatus.or_negated]

theorem art18_risk_response_iff (f : PaymentMonitoringFacts) :
    (art18RiskResponse f = .established ↔
      (f.holds .bankingInstitution = .established ∨ f.holds .nonBankPaymentInstitution = .established) ∧
      f.abnormalAccountOrSuspiciousTransaction = .established) ∧
    (art18RiskResponse f = .negated ↔
      (f.holds .bankingInstitution = .negated ∧ f.holds .nonBankPaymentInstitution = .negated) ∨
      f.abnormalAccountOrSuspiciousTransaction = .negated) := by
  simp only [art18RiskResponse, art18_monitoring_exact, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_self]

/-- 两个纯金融身份分别受第18条约束。只有明确排除另两种身份时，才按此例排除第25条。 -/
theorem art18_financial_only (r : TelecomRole) (hr : r ∈ art18Roles) :
    let f : PaymentMonitoringFacts :=
      ⟨fun s => FactStatus.ofBool (s == r), .established, .negated, .established⟩
    art25PaymentMonitoring f = .negated ∧ art18Monitoring f = .established ∧
    art18RiskResponse f = .established := by
  cases r <;> first | decide | contradiction

/-- 合成的兼具身份反例，与现实资质认定无关。 -/
theorem art25_and_art18_can_overlap :
    let f : PaymentMonitoringFacts :=
      ⟨fun r => if r == .internetServiceProvider || r == .nonBankPaymentInstitution then
        .established else .negated, .established, .established, .negated⟩
    art25PaymentResponse f = .established ∧ art18Monitoring f = .established ∧
    art18RiskResponse f = .negated := by decide

theorem payment_monitoring_pending_facts :
    let f : PaymentMonitoringFacts :=
      ⟨fun r => if r == .internetServiceProvider then .established else .undetermined,
       .established, .undetermined, .undetermined⟩
    art25PaymentMonitoring f = .established ∧ art25PaymentResponse f = .undetermined ∧
    art25PaymentResponse { f with paymentService := .undetermined, fraudSupport := .established } =
      .undetermined ∧
    art25PaymentResponse { f with paymentService := .negated } = .negated ∧
    art18Monitoring f = .undetermined ∧
    art18RiskResponse { f with holds := fun _ => .established } = .undetermined := by decide

end CnLaw.Findings.NationalAudit.CriminalProcedural
