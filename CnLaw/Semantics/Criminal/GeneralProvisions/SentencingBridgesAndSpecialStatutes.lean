import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》量刑衔接与反有组织犯罪、反电信网络诈骗、反间谍特别法桥接

版本与覆盖范围：
1. **《中华人民共和国刑法》**（`cn_08_001`，版别 `"2024-03-01"`）：第37条、第37条之一、第42条、第45条、
   第69条、第72条、第76条、第133条之一（兼引第313条第1款作为违反职业禁止情节严重之转致罚则）；
   - **职业禁止与缓刑考验期满起算衔接（Issue #448 第2项）**：刻画第37条之一第1款三至五年（36至60个月）
     职业禁止前提、第3款特别法优先及第2款违反决定双层责任；结合第72条缓刑宣告条件与第76条“缓刑考验期满，
     原判的刑罚就不再执行”，证明字面起算锚点（“自刑罚执行完毕之日或者假释之日起”）在缓刑考验期满结案时返回 `none`，
     并证成字面读法与缓刑考验期满起算、缓刑判决生效起算两类目的论补正读法之间的严格语义分歧；
   - **危险驾驶罪四项入罪情形与有期徒刑吸收拘役刑期交叉倒挂（第133条之一 × Issue #448 第3项）**：完整建模第133条之一
     第1款四项危险驾驶情形、第2款机动车所有人与管理人仅对第（三）（四）项负直接责任的主体边界、第3款较重罪名竞合规则，
     以及第42条拘役（1至6个月）、第45条有期徒刑（6至180个月）与第69条第1款并罚上限（拘役最高12个月，有期徒刑分段封顶
     240/300个月）。证明当数罪拘役并罚决定执行 `D ∈ [7, 12]` 个月（如两项危险驾驶或拘役罪并罚执行12个月）而另增加一罪
     判处 `F ∈ [6, D - 1]` 个月有期徒刑（如6个月）时，第69条第2款字面吸收规则使实际执行自由刑由 `D` 反降至 `F`，
     并证明保底修法补丁 `max F D` 在消除倒挂的同时于 `D ≤ F` 常规区间与字面规则完全一致；
2. **《中华人民共和国反有组织犯罪法》**（`cn_08_003`，版别 `"2021-12-24"`，2022-05-01 施行）：第2条、第36条、第37条
   **减刑假释复核与开庭通知主体不对称（Issue #448 第10项）**：证明第36条将“黑社会性质组织的组织者、领导者”与
   “恶势力组织的首要分子”并列纳入省级监狱管理机关复核程序，而第37条强制三方通知听取意见义务字面仅写
   “黑社会性质组织犯罪罪犯”（依第2条第2款与恶势力组织互斥），证成双向主体差集与候选解释分歧；
3. **《中华人民共和国反电信网络诈骗法》**（`cn_08_004`，版别 `"2022-12-01"`）：第6条第5款、第15条、第18条、第25条第2款、
   第43条 **支付结算监测义务主体错位与第18条防真空兜底（Issue #448 第11项）**：证明第15、18条已对银行业金融机构与
   非银行支付机构设定尽职调查与异常账户可疑交易监测义务（不存在全面监管真空），但在第6条第5款四类主体并列体系下，
   第25条第2款第（四）项“提供支付结算服务”及第43条双罚阶梯能否适用于提供互联网支付的非银行支付机构，在字面互斥读法
   与广义“互联网服务提供者”功能读法之间构成严格语义分歧；
4. **《中华人民共和国反间谍法》**（`cn_08_002`，版别 `"2023-07-01"`）第62条、第63条 ×
   **《中华人民共和国行政强制法》**（`cn_04_057`，版别 `"2012-01-01"`）第28条 **非罪且非应没收销毁涉案财物解除返还衔接
   （Issue #448 第12项）**：在 `(suspectedCrime, hasUnlawfulFact, caseRelated, confiscableOrDestructible)` 四维状态空间上，
   证明 `(false, true, true, false)` 唯一落入第62条第1款第（一）至（三）项本法明文处置空白，并证成本法封闭读法与引入
   《行政强制法》第28条一般法解除退还兜底读法之间的严格语义分歧。

模型边界：每次仅针对同一行为人或同一笔涉案财物的已核定或三值待核事实（`.established` / `.negated` / `.undetermined`）
计算法定要件、期间/金额区间与候选解释结论；具体追诉标准、社区矫正日常考核及个案裁量幅度由外部规范与证据另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证等价式，供各条要件化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定确证等价式，供除外要件化简"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、《刑法》第37条、第37条之一 × 第72条、第76条：职业禁止与缓刑考验期满起算缺口（#448 第2项） -/

/-- 第37条之一第1款明列的两类职业关联犯罪前提。 -/
@[legal_model, legal_non_action] inductive OccupationalCrimeNexus where
  | usedOccupationalConvenience
  | breachedSpecificOccupationalDuty
  deriving DecidableEq, Repr

@[legal_model] def occupationalCrimeNexuses : LegalModel (List OccupationalCrimeNexus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 37 1) "1"
        "因利用职业便利实施犯罪，或者实施违背职业要求的特定义务的犯罪被判处刑罚的，人民法院可以根据犯罪情况和预防再犯罪的需要，禁止其自刑罚执行完毕之日或者假释之日起从事相关职业，期限为三年至五年。"
     methods := [.literal]
     conclusion := "利用职业便利实施犯罪与实施违背职业要求的特定义务的犯罪择一构成职业禁止的行为关联前提。"
     scopeNote := "仅列第37条之一第1款两类职业关联事由，具体职业范围与便利/义务关系由个案另核。" },
   [.usedOccupationalConvenience, .breachedSpecificOccupationalDuty]⟩

@[legal_model] def occupationalCrimeNexusTerms :
    LegalModel.EnumerationMapping occupationalCrimeNexuses :=
  { entries := [
      ("利用职业便利实施犯罪", [.usedOccupationalConvenience]),
      ("实施违背职业要求的特定义务的犯罪", [.breachedSpecificOccupationalDuty])] }

/-- 主刑执行或缓刑结案的三类终局形态：刑罚执行完毕、假释、缓刑考验期满原判刑罚不再执行（第76条）。 -/
@[legal_model, legal_non_action] inductive SentenceExecutionAnchorKind where
  | penaltyExecutedInFull
  | paroleGranted
  | probationCompletedNoExecution
  deriving DecidableEq, Repr

@[legal_model] def sentenceExecutionAnchorKinds : LegalModel (List SentenceExecutionAnchorKind) :=
  ⟨{ source := occupationalCrimeNexuses.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 76 "1"
          "对宣告缓刑的犯罪分子，在缓刑考验期限内，依法实行社区矫正，如果没有本法第七十七条规定的情形，缓刑考验期满，原判的刑罚就不再执行，并公开予以宣告。",
        .relatedProvision, "第76条规定缓刑考验期满原判的刑罚就不再执行。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第37条之一明示刑罚执行完毕与假释两类起算终局；第76条另规定缓刑考验期满原判刑罚不再执行这一独立结案形态。"
     scopeNote := "仅区分三类结案锚点形态，撤销缓刑收监执行后归入刑罚执行完毕或假释。" },
   [.penaltyExecutedInFull, .paroleGranted, .probationCompletedNoExecution]⟩

@[legal_model] def sentenceExecutionAnchorTerms :
    LegalModel.EnumerationMapping sentenceExecutionAnchorKinds :=
  { entries := [
      ("刑罚执行完毕", [.penaltyExecutedInFull]),
      ("假释", [.paroleGranted]),
      ("原判的刑罚就不再执行", [.probationCompletedNoExecution])] }

/-- 第72条第1款应当宣告缓刑的三类特殊主体。 -/
@[legal_model, legal_non_action] inductive ProbationMandatoryGroup where
  | minorUnder18
  | pregnantWoman
  | seniorAtLeast75
  deriving DecidableEq, Repr

@[legal_model] def probationMandatoryGroups : LegalModel (List ProbationMandatoryGroup) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1"
        "对于被判处拘役、三年以下有期徒刑的犯罪分子，同时符合下列条件的，可以宣告缓刑，对其中不满十八周岁的人、怀孕的妇女和已满七十五周岁的人，应当宣告缓刑："
     methods := [.literal]
     conclusion := "符合四项实质条件且属于不满十八周岁的人、怀孕的妇女或已满七十五周岁的人之一的，应当宣告缓刑。"
     scopeNote := "年龄与怀孕状态按审判时法定标准核定。" },
   [.minorUnder18, .pregnantWoman, .seniorAtLeast75]⟩

@[legal_model] def probationMandatoryGroupTerms :
    LegalModel.EnumerationMapping probationMandatoryGroups :=
  { entries := [
      ("不满十八周岁的人", [.minorUnder18]),
      ("怀孕的妇女", [.pregnantWoman]),
      ("已满七十五周岁的人", [.seniorAtLeast75])] }

/-- 第37条之一第1款职业禁止法定整月期限校验：“三年至五年”对应闭区间 `[36, 60]` 个月。 -/
@[legal_model] def art37_1DurationMonthsValid (months : Nat) : Bool :=
  decide (36 ≤ months ∧ months ≤ 60)

/-- 第72条第1款缓刑适用刑种与刑期门槛：拘役（`isDetention = true`，1至6个月）或三年以下有期徒刑（`isDetention = false`，6至36个月）。 -/
@[legal_model] def art72CustodyTermEligible (isDetention : Bool) (months : Nat) : Bool :=
  if isDetention then decide (1 ≤ months ∧ months ≤ 6)
  else decide (6 ≤ months ∧ months ≤ 36)

/-- 第72条与第76条缓刑宣告及考验期满事实记录。 -/
@[legal_model] structure ProbationFacts where
  isDetention : Bool
  custodyMonths : Option Nat
  minorCircumstances : FactStatus
  repentanceShown : FactStatus
  noReoffendingRisk : FactStatus
  noMajorAdverseCommunityImpact : FactStatus
  mandatoryGroup : ProbationMandatoryGroup → FactStatus
  communityCorrectionCompleted : FactStatus
  hasArt77RevocationGround : FactStatus

/-- 第37条、第37条之一职业禁止适用、起算与违反决定事实记录。 -/
@[legal_model] structure OccupationalBanFacts where
  nexus : OccupationalCrimeNexus → FactStatus
  exemptedUnderArt37 : FactStatus
  sentencedToCriminalPenalty : FactStatus
  preventionNeed : FactStatus
  otherLawOrAdminRegOverrides : FactStatus
  proposedBanMonths : Option Nat
  anchorOutcome : Option SentenceExecutionAnchorKind
  executionOrParoleDay : Option Nat
  probationEffectiveDay : Option Nat
  probationExpiryDay : Option Nat
  violatedCourtBanDecision : FactStatus
  violationCircumstancesSerious : FactStatus

/-- 第37条免予刑事处罚与第37条之一“被判处刑罚”前提的互斥核验：
同时记载免予刑事处罚与被判处刑罚为自相矛盾记录，返回 `.undetermined`。 -/
@[legal_model] def art37ExemptionBlocksPenalty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 37 "1"
        "对于犯罪情节轻微不需要判处刑罚的，可以免予刑事处罚，但是可以根据案件的不同情况，予以训诫或者责令具结悔过、赔礼道歉、赔偿损失，或者由主管部门予以行政处罚或者行政处分。"
     supporting := [
       ⟨occupationalCrimeNexuses.reading.source, .relatedProvision,
        "第37条之一第1款以被判处刑罚为适用前提，免予刑事处罚者不满足该前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依第37条免予刑事处罚的，不满足第37条之一被判处刑罚的前提；仅在非免予刑事处罚且确被判处刑罚时前提成立。"
     scopeNote := "训诫、责令具结悔过或主管部门行政处罚不等于刑罚；矛盾记录保持未决。"
     externalFacts := ["是否依第37条免予刑事处罚、是否被判处刑罚。"] },
   fun exempted sentenced =>
     if exempted = .established ∧ sentenced = .established then .undetermined
     else exempted.not.and sentenced⟩

/-- 第72条第1款缓刑裁量宣告与应当宣告双轨判定：返回 `(可以宣告缓刑, 应当宣告缓刑)`。 -/
@[legal_model] def art72ProbationMode :
    LegalModel (ProbationFacts → FactStatus × FactStatus) :=
  ⟨{ source := probationMandatoryGroups.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1.1" "（一）犯罪情节较轻；",
        .relatedProvision, "缓刑实质要件一。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1.2" "（二）有悔罪表现；",
        .relatedProvision, "缓刑实质要件二。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1.3" "（三）没有再犯罪的危险；",
        .relatedProvision, "缓刑实质要件三。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "1.4" "（四）宣告缓刑对所居住社区没有重大不良影响。",
        .relatedProvision, "缓刑实质要件四。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "2"
          "宣告缓刑，可以根据犯罪情况，同时禁止犯罪分子在缓刑考验期限内从事特定活动，进入特定区域、场所，接触特定的人。",
        .relatedProvision, "缓刑考验期内禁止令仅覆盖考验期限内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "3"
          "被宣告缓刑的犯罪分子，如果被判处附加刑，附加刑仍须执行。",
        .relatedProvision, "附加刑仍须执行（职业禁止非刑法第34条附加刑）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "拘役或三年以下有期徒刑且四项实质条件全部具备时可以宣告缓刑；兼属三类特殊主体之一时应当宣告缓刑。"
     scopeNote := "累犯及犯罪集团首要分子不适用缓刑之排除规则另依第74条核定。"
     externalFacts := ["原判刑种与整月刑期、四项缓刑实质条件及三类特殊主体身份。"] },
   fun p =>
     let termOk : FactStatus :=
       match p.custodyMonths with
       | none => .undetermined
       | some m => FactStatus.ofBool (art72CustodyTermEligible p.isDetention m)
     let base := FactStatus.all [
       termOk, p.minorCircumstances, p.repentanceShown,
       p.noReoffendingRisk, p.noMajorAdverseCommunityImpact]
     let mandatory := (p.mandatoryGroup .minorUnder18).or
       ((p.mandatoryGroup .pregnantWoman).or (p.mandatoryGroup .seniorAtLeast75))
     (base, base.and mandatory)⟩

/-- 第76条缓刑考验期满“原判的刑罚就不再执行”成立判定。 -/
@[legal_model] def art76OriginalPenaltyNonExecution :
    LegalModel (ProbationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 76 "1"
        "对宣告缓刑的犯罪分子，在缓刑考验期限内，依法实行社区矫正，如果没有本法第七十七条规定的情形，缓刑考验期满，原判的刑罚就不再执行，并公开予以宣告。"
     supporting := [
       ⟨probationMandatoryGroups.reading.source, .relatedProvision, "第72条宣告缓刑前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "满足宣告缓刑条件、依法完成考验期内社区矫正且无第77条撤销事由时，原判刑罚不再执行。"
     scopeNote := "原判刑罚不再执行意味着既不发生主刑执行完毕之日，亦不发生假释之日。"
     externalFacts := ["缓刑宣告适格性、社区矫正期满完成状态及是否存在第77条撤销缓刑事由。"] },
   fun p =>
     FactStatus.all [
       (art72ProbationMode.expected p).1,
       p.communityCorrectionCompleted,
       p.hasArt77RevocationGround.not]⟩

/-- 第37条之一第1款与第3款：人民法院宣告三至五年职业禁止的适格性核验（含第3款其他法律、行政法规优先适用排除）。 -/
@[legal_model] def art37_1OrderApplicable :
    LegalModel (OccupationalBanFacts → FactStatus) :=
  ⟨{ source := occupationalCrimeNexuses.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 37 1) "3"
          "其他法律、行政法规对其从事相关职业另有禁止或者限制性规定的，从其规定。",
        .relatedProvision, "第3款特别法优先条款：其他法律、行政法规另有禁止或限制规定的从其规定。"⟩,
       ⟨art37ExemptionBlocksPenalty.reading.source, .relatedProvision,
        "第37条免予刑事处罚者不满足被判处刑罚前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无其他法律或行政法规特别规定、具备任一职业关联犯罪事由、确被判处刑罚、有预防再犯罪需要且拟定期限在36至60个月内时，第37条之一第1款职业禁止适格。"
     scopeNote := "其他法律、行政法规另有规定的依第3款从其规定（如终身禁业等行政前置或终身罚），不由本条第1款单独框定。"
     externalFacts := ["职业便利或违背特定义务事实、是否被判处刑罚、预防再犯罪需要、其他法律行政法规特别规定及拟定整月期限。"] },
   fun f =>
     let nexusOk := (f.nexus .usedOccupationalConvenience).or
       (f.nexus .breachedSpecificOccupationalDuty)
     let penaltyOk := art37ExemptionBlocksPenalty.expected
       f.exemptedUnderArt37 f.sentencedToCriminalPenalty
     let durOk : FactStatus :=
       match f.proposedBanMonths with
       | none => .undetermined
       | some m => FactStatus.ofBool (art37_1DurationMonthsValid m)
     FactStatus.all [
       f.otherLawOrAdminRegOverrides.not,
       nexusOk, penaltyOk, f.preventionNeed, durOk]⟩

/-- 第37条之一第2款违反职业禁止决定的双层责任：返回 `(公安机关依法处罚触发, 第313条拒不执行判决裁定罪触发)`。 -/
@[legal_model] def art37_1ViolationSanction :
    LegalModel (OccupationalBanFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 37 1) "2"
        "被禁止从事相关职业的人违反人民法院依照前款规定作出的决定的，由公安机关依法给予处罚；情节严重的，依照本法第三百一十三条的规定定罪处罚。"
     supporting := [
       ⟨occupationalCrimeNexuses.reading.source, .relatedProvision, "前款规定的人民法院职业禁止决定。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "1"
          "对人民法院的判决、裁定有能力执行而拒不执行，情节严重的，处三年以下有期徒刑、拘役或者罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "情节严重转致第313条拒不执行判决、裁定罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "违反依第1款作出的职业禁止决定即触发公安机关处罚；情节严重的进一步触发第313条刑事追责。"
     scopeNote := "具体治安或行政处罚幅度与第313条有能力执行要件另核。"
     externalFacts := ["前款职业禁止决定适格性、违反决定事实及是否达情节严重。"] },
   fun f =>
     let breached := (art37_1OrderApplicable.expected f).and f.violatedCourtBanDecision
     (breached, breached.and f.violationCircumstancesSerious)⟩

/-- 第37条之一第1款字面起算窗口：仅在“刑罚执行完毕”或“假释”时返回 `some (起算日, 禁止月数)`；
缓刑考验期满（`.probationCompletedNoExecution`）字面落空返回 `none`。 -/
@[legal_model] def art37_1LiteralStartWindow :
    LegalModel (OccupationalBanFacts → Option (Nat × Nat)) :=
  ⟨{ source := occupationalCrimeNexuses.reading.source
     supporting := [
       ⟨art76OriginalPenaltyNonExecution.reading.source, .relatedProvision,
        "第76条缓刑考验期满原判的刑罚就不再执行，字面既无刑罚执行完毕之日亦无假释之日。"⟩]
     methods := [.literal]
     conclusion := "严格按第37条之一第1款字面，仅刑罚执行完毕与假释具有法定起算日；缓刑考验期满原判刑罚不再执行时无法得出起算日。"
     scopeNote := "返回 (起算日标号, 法定禁止整月数)；不在本函数内将自然年折算为固定365日。" },
   fun f =>
     if art37_1OrderApplicable.expected f = .established then
       match f.anchorOutcome, f.executionOrParoleDay, f.proposedBanMonths with
       | some .penaltyExecutedInFull, some d, some m => some (d, m)
       | some .paroleGranted,         some d, some m => some (d, m)
       | _,                           _,      _      => none
     else none⟩

/-- 缓刑起算目的论补正窗口（`fromProbationEffective = false` 按缓刑考验期满之日起算；
`fromProbationEffective = true` 按缓刑判决确定生效之日起算）：
对刑罚执行完毕与假释保持与字面规则一致，对缓刑考验期满结案补齐确定起算点。 -/
@[legal_model] def art37_1ProbationBridgedWindow :
    LegalModel (Bool → OccupationalBanFacts → Option (Nat × Nat)) :=
  ⟨{ source := art76OriginalPenaltyNonExecution.reading.source
     supporting := [
       ⟨occupationalCrimeNexuses.reading.source, .relatedProvision,
        "第37条之一第1款三至五年职业禁止期限与预防再犯罪目的。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "2"
          "宣告缓刑，可以根据犯罪情况，同时禁止犯罪分子在缓刑考验期限内从事特定活动，进入特定区域、场所，接触特定的人。",
        .relatedProvision, "考验期内可由第72条第2款禁止令规制，考验期满后衔接职业禁止或自判决确定起算。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "将缓刑结案纳入职业禁止起算锚点（考验期满起算或缓刑生效起算），消除缓刑犯宣告职业禁止后的起算日空集。"
     scopeNote := "实务与学理存在考验期满起算与判决生效起算两种补正路径，以布尔参数显式区分并保留待复核。" },
   fun fromProbationEffective f =>
     if art37_1OrderApplicable.expected f = .established then
       match f.anchorOutcome, f.proposedBanMonths with
       | some .penaltyExecutedInFull, some m =>
         f.executionOrParoleDay.map (fun d => (d, m))
       | some .paroleGranted, some m =>
         f.executionOrParoleDay.map (fun d => (d, m))
       | some .probationCompletedNoExecution, some m =>
         let anchor := if fromProbationEffective then f.probationEffectiveDay else f.probationExpiryDay
         anchor.map (fun d => (d, m))
       | _, _ => none
     else none⟩

/-- 第37条之一缓刑犯职业禁止可否确定起算窗口的三类候选解释：
`none` 为字面锚点读法，`some false` 为缓刑考验期满起算补正读法，`some true` 为缓刑生效起算补正读法。 -/
@[legal_model] def art37_1StartAnchorCandidate :
    LegalModel (Option Bool → Interpretation.Candidate OccupationalBanFacts) :=
  ⟨{ source := occupationalCrimeNexuses.reading.source
     supporting := [
       ⟨art76OriginalPenaltyNonExecution.reading.source, .relatedProvision,
        "第76条缓刑考验期满原判刑罚不再执行之终局状态。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "在满足第37条之一职业禁止实体要件且缓刑考验期满结案的已查明案件上，字面读法与两类缓刑起算补正读法就起算窗口是否存在给出相反结论。"
     scopeNote := "三类候选均标为 .unverified，供法学专家结合最高法相关审理实务与立法原意复核。" },
   fun mode => {
     id := match mode with
       | none       => "art37_1.start_anchor.literal_exec_or_parole_only"
       | some false => "art37_1.start_anchor.purposive_probation_expiry"
       | some true  => "art37_1.start_anchor.purposive_probation_effective"
     provisionId := "cn_08_001#art37_1.1"
     methods := match mode with
       | none       => [.literal]
       | some false => [.systematic, .purposive]
       | some true  => [.purposive]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国刑法第三十七条之一第一款、第七十六条"
       effectiveDate := some 20240301
       scopeNote := "被判处缓刑并宣告职业禁止者的禁止期限起算日衔接" }
     status := .unverified
     applies := fun f =>
       art37_1OrderApplicable.expected f ≠ .undetermined ∧
       f.anchorOutcome.isSome = true ∧
       f.executionOrParoleDay.isSome = true ∧
       f.probationEffectiveDay.isSome = true ∧
       f.probationExpiryDay.isSome = true
     holds := fun f =>
       match mode with
       | none       => (art37_1LiteralStartWindow.expected f).isSome = true
       | some false => (art37_1ProbationBridgedWindow.expected false f).isSome = true
       | some true  => (art37_1ProbationBridgedWindow.expected true f).isSome = true }⟩

/-- 第37条免予刑事处罚阻断第37条之一“被判处刑罚”要件及矛盾记录未决定理。 -/
theorem art37ExemptionBlocksPenalty_iff (exempted sentenced : FactStatus) :
    (art37ExemptionBlocksPenalty.expected exempted sentenced = .established ↔
      exempted = .negated ∧ sentenced = .established) ∧
    art37ExemptionBlocksPenalty.expected .established .established = .undetermined ∧
    art37ExemptionBlocksPenalty.expected .established .negated = .negated := by
  refine ⟨?_, rfl, rfl⟩
  cases exempted <;> cases sentenced <;> decide

/-- 第72条缓刑裁量/应当宣告与第76条考验期满“原判的刑罚就不再执行”充要刻画及刑期边界定理。 -/
theorem art72_art76_probation_non_execution_iff (p : ProbationFacts) :
    (art72CustodyTermEligible true 0 = false ∧
     art72CustodyTermEligible true 1 = true ∧
     art72CustodyTermEligible true 6 = true ∧
     art72CustodyTermEligible true 7 = false ∧
     art72CustodyTermEligible false 5 = false ∧
     art72CustodyTermEligible false 6 = true ∧
     art72CustodyTermEligible false 36 = true ∧
     art72CustodyTermEligible false 37 = false) ∧
    ((art72ProbationMode.expected p).2 = .established ↔
      (art72ProbationMode.expected p).1 = .established ∧
      (p.mandatoryGroup .minorUnder18 = .established ∨
       p.mandatoryGroup .pregnantWoman = .established ∨
       p.mandatoryGroup .seniorAtLeast75 = .established)) ∧
    (art76OriginalPenaltyNonExecution.expected p = .established ↔
      (∃ m, p.custodyMonths = some m ∧ art72CustodyTermEligible p.isDetention m = true) ∧
      p.minorCircumstances = .established ∧
      p.repentanceShown = .established ∧
      p.noReoffendingRisk = .established ∧
      p.noMajorAdverseCommunityImpact = .established ∧
      p.communityCorrectionCompleted = .established ∧
      p.hasArt77RevocationGround = .negated) := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [art72ProbationMode, FactStatus.and_eq_established_iff, either]
  · cases hM : p.custodyMonths with
    | none =>
      simp [art76OriginalPenaltyNonExecution, art72ProbationMode, hM,
        FactStatus.all, FactStatus.and_eq_established_iff]
    | some m =>
      cases hElig : art72CustodyTermEligible p.isDetention m <;>
        simp [art72ProbationMode, art76OriginalPenaltyNonExecution, hM, hElig,
          FactStatus.ofBool, FactStatus.all, FactStatus.and_eq_established_iff,
          negative, and_assoc]

/-- 第37条之一职业禁止适格性（含36–60个月闭区间边界与第3款特别法优先排除）及第2款违反决定双层责任刻画定理。 -/
theorem art37_1Order_and_violation_iff (f : OccupationalBanFacts) :
    (art37_1DurationMonthsValid 35 = false ∧
     art37_1DurationMonthsValid 36 = true ∧
     art37_1DurationMonthsValid 60 = true ∧
     art37_1DurationMonthsValid 61 = false) ∧
    (art37_1OrderApplicable.expected f = .established ↔
      f.otherLawOrAdminRegOverrides = .negated ∧
      (f.nexus .usedOccupationalConvenience = .established ∨
       f.nexus .breachedSpecificOccupationalDuty = .established) ∧
      f.exemptedUnderArt37 = .negated ∧
      f.sentencedToCriminalPenalty = .established ∧
      f.preventionNeed = .established ∧
      ∃ m, f.proposedBanMonths = some m ∧ 36 ≤ m ∧ m ≤ 60) ∧
    ((art37_1ViolationSanction.expected f).1 = .established ↔
      art37_1OrderApplicable.expected f = .established ∧
      f.violatedCourtBanDecision = .established) ∧
    ((art37_1ViolationSanction.expected f).2 = .established ↔
      art37_1OrderApplicable.expected f = .established ∧
      f.violatedCourtBanDecision = .established ∧
      f.violationCircumstancesSerious = .established) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · cases hDur : f.proposedBanMonths with
    | none =>
      simp [art37_1OrderApplicable, hDur, FactStatus.all, FactStatus.and_eq_established_iff]
    | some m =>
      by_cases hRange : 36 ≤ m ∧ m ≤ 60
      · have hValid : art37_1DurationMonthsValid m = true := decide_eq_true hRange
        simp [art37_1OrderApplicable, hDur, hValid, hRange, FactStatus.ofBool,
          FactStatus.all, FactStatus.and_eq_established_iff, either, negative,
          (art37ExemptionBlocksPenalty_iff f.exemptedUnderArt37 f.sentencedToCriminalPenalty).1,
          and_assoc]
      · have hInvalid : art37_1DurationMonthsValid m = false := decide_eq_false hRange
        simp [art37_1OrderApplicable, hDur, hInvalid, hRange, FactStatus.ofBool,
          FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [art37_1ViolationSanction, FactStatus.and_eq_established_iff]
  · simp [art37_1ViolationSanction, FactStatus.and_eq_established_iff, and_assoc]

/-- 反隐藏冲突核心定理（#448 第2项）：
当犯罪分子满足第37条之一第1款全部实体与期限条件，同时满足第72、76条缓刑考验期满“原判的刑罚就不再执行”
（`anchorOutcome = some .probationCompletedNoExecution`）时：
1. 字面起算窗口 `art37_1LiteralStartWindow` 返回 `none`（起算日空集）；
2. 缓刑考验期满起算读法返回 `some (dExp, m)`，缓刑判决生效起算读法返回 `some (dEff, m)`；
3. 在刑罚执行完毕与假释两类常规情形下，补正读法与字面读法完全一致。 -/
theorem art37_1_probation_completion_start_date_gap
    (f : OccupationalBanFacts) (p : ProbationFacts)
    (dExec dEff dExp banMonths : Nat)
    (hProbDone : art76OriginalPenaltyNonExecution.expected p = .established)
    (hApplicable : art37_1OrderApplicable.expected f = .established)
    (hMonths : f.proposedBanMonths = some banMonths)
    (hOutcome : f.anchorOutcome = some .probationCompletedNoExecution)
    (hEff : f.probationEffectiveDay = some dEff)
    (hExp : f.probationExpiryDay = some dExp) :
    art76OriginalPenaltyNonExecution.expected p = .established ∧
    art37_1LiteralStartWindow.expected f = none ∧
    art37_1ProbationBridgedWindow.expected false f = some (dExp, banMonths) ∧
    art37_1ProbationBridgedWindow.expected true f = some (dEff, banMonths) ∧
    (∀ b : Bool,
      art37_1ProbationBridgedWindow.expected b
        { f with anchorOutcome := some .penaltyExecutedInFull, executionOrParoleDay := some dExec } =
      art37_1LiteralStartWindow.expected
        { f with anchorOutcome := some .penaltyExecutedInFull, executionOrParoleDay := some dExec } ∧
      art37_1ProbationBridgedWindow.expected b
        { f with anchorOutcome := some .paroleGranted, executionOrParoleDay := some dExec } =
      art37_1LiteralStartWindow.expected
        { f with anchorOutcome := some .paroleGranted, executionOrParoleDay := some dExec }) := by
  refine ⟨hProbDone, ?_, ?_, ?_, ?_⟩
  · simp [art37_1LiteralStartWindow, hApplicable, hOutcome]
  · simp [art37_1ProbationBridgedWindow, hApplicable, hOutcome, hMonths, hExp]
  · simp [art37_1ProbationBridgedWindow, hApplicable, hOutcome, hMonths, hEff]
  · intro b
    constructor
    · simp [art37_1ProbationBridgedWindow, art37_1LiteralStartWindow, hMonths]
    · simp [art37_1ProbationBridgedWindow, art37_1LiteralStartWindow, hMonths]

/-- 第37条之一职业禁止起算锚点候选解释元数据校验与 `Interpretation.DisagreeOn` 分歧定理（#448 第2项）。 -/
theorem art37_1_start_anchor_candidates_disagree :
    (art37_1StartAnchorCandidate.expected none).status = .unverified ∧
    (art37_1StartAnchorCandidate.expected none).methods = [.literal] ∧
    (art37_1StartAnchorCandidate.expected (some false)).methods = [.systematic, .purposive] ∧
    (art37_1StartAnchorCandidate.expected (some true)).methods = [.purposive] ∧
    (art37_1StartAnchorCandidate.expected none).basis.activeOn 20240300 = false ∧
    (art37_1StartAnchorCandidate.expected none).basis.activeOn 20240301 = true ∧
    (∀ mode : Option Bool, ∀ f : OccupationalBanFacts,
      (art37_1StartAnchorCandidate.expected mode).applies f ↔
        art37_1OrderApplicable.expected f ≠ .undetermined ∧
        f.anchorOutcome.isSome = true ∧
        f.executionOrParoleDay.isSome = true ∧
        f.probationEffectiveDay.isSome = true ∧
        f.probationExpiryDay.isSome = true) ∧
    Interpretation.DisagreeOn
      (art37_1StartAnchorCandidate.expected none).applies
      (art37_1StartAnchorCandidate.expected none).holds
      (art37_1StartAnchorCandidate.expected (some false)).holds ∧
    Interpretation.DisagreeOn
      (art37_1StartAnchorCandidate.expected none).applies
      (art37_1StartAnchorCandidate.expected none).holds
      (art37_1StartAnchorCandidate.expected (some true)).holds := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, ?_, ?_, ?_⟩
  · intro mode f
    rfl
  · let witness : OccupationalBanFacts := {
      nexus := fun | .usedOccupationalConvenience => .established
                   | .breachedSpecificOccupationalDuty => .negated
      exemptedUnderArt37 := .negated
      sentencedToCriminalPenalty := .established
      preventionNeed := .established
      otherLawOrAdminRegOverrides := .negated
      proposedBanMonths := some 36
      anchorOutcome := some .probationCompletedNoExecution
      executionOrParoleDay := some 0
      probationEffectiveDay := some 20240401
      probationExpiryDay := some 20260401
      violatedCourtBanDecision := .negated
      violationCircumstancesSerious := .negated }
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide
  · let witness : OccupationalBanFacts := {
      nexus := fun | .usedOccupationalConvenience => .negated
                   | .breachedSpecificOccupationalDuty => .established
      exemptedUnderArt37 := .negated
      sentencedToCriminalPenalty := .established
      preventionNeed := .established
      otherLawOrAdminRegOverrides := .negated
      proposedBanMonths := some 60
      anchorOutcome := some .probationCompletedNoExecution
      executionOrParoleDay := some 0
      probationEffectiveDay := some 20240401
      probationExpiryDay := some 20260401
      violatedCourtBanDecision := .negated
      violationCircumstancesSerious := .negated }
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide
    · dsimp only [witness, art37_1StartAnchorCandidate]; decide

/-! ## 二、《刑法》第133条之一危险驾驶罪 × 第42、45、69条有期徒刑吸收拘役倒挂（#448 第3项） -/

/-- 第133条之一第1款第（一）至（四）项明列的四类危险驾驶情形。 -/
@[legal_model, legal_non_action] inductive DangerousDrivingProng where
  | chaseRacingEgregious
  | drunkDriving
  | schoolBusOrPassengerSevereOverloadOrSpeeding
  | hazmatTransportEndangeringPublicSafety
  deriving DecidableEq, Repr

@[legal_model] def dangerousDrivingProngs : LegalModel (List DangerousDrivingProng) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1"
        "在道路上驾驶机动车，有下列情形之一的，处拘役，并处罚金："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1.1"
          "（一）追逐竞驶，情节恶劣的；",
        .relatedProvision, "第1项追逐竞驶型危险驾驶。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1.2"
          "（二）醉酒驾驶机动车的；",
        .relatedProvision, "第2项醉酒驾驶型危险驾驶。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1.3"
          "（三）从事校车业务或者旅客运输，严重超过额定乘员载客，或者严重超过规定时速行驶的；",
        .relatedProvision, "第3项校车或旅客运输严重超员超速型危险驾驶。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "1.4"
          "（四）违反危险化学品安全管理规定运输危险化学品，危及公共安全的。",
        .relatedProvision, "第4项违规运输危险化学品危及公共安全型危险驾驶。"⟩]
     methods := [.literal]
     conclusion := "在道路上驾驶机动车符合四项法定情形之一的，构成危险驾驶罪，法定主刑为拘役并处罚金。"
     scopeNote := "血液酒精含量阈值、严重超员超速具体量化比例及危化品安全管理规定由配套规范与鉴定意见另核。" },
   [.chaseRacingEgregious, .drunkDriving,
    .schoolBusOrPassengerSevereOverloadOrSpeeding,
    .hazmatTransportEndangeringPublicSafety]⟩

@[legal_model] def dangerousDrivingProngTerms :
    LegalModel.EnumerationMapping dangerousDrivingProngs :=
  { entries := [
      ("追逐竞驶，情节恶劣", [.chaseRacingEgregious]),
      ("醉酒驾驶机动车", [.drunkDriving]),
      ("从事校车业务或者旅客运输，严重超过额定乘员载客，或者严重超过规定时速行驶",
       [.schoolBusOrPassengerSevereOverloadOrSpeeding]),
      ("违反危险化学品安全管理规定运输危险化学品，危及公共安全",
       [.hazmatTransportEndangeringPublicSafety])] }

/-- 第133条之一第1款与第2款区分的两类责任主体：道路驾驶人与对第（三）（四）项负有直接责任的机动车所有人、管理人。 -/
@[legal_model, legal_non_action] inductive DangerousDrivingActorRole where
  | vehicleDriverOnRoad
  | directlyResponsibleOwnerOrManager
  deriving DecidableEq, Repr

@[legal_model] def dangerousDrivingActorRoles : LegalModel (List DangerousDrivingActorRole) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "2"
        "机动车所有人、管理人对前款第三项、第四项行为负有直接责任的，依照前款的规定处罚。"
     supporting := [
       ⟨dangerousDrivingProngs.reading.source, .relatedProvision, "第1款在道路上驾驶机动车的直接驾驶人。"⟩]
     methods := [.literal, .systematic]
     conclusion := "除道路驾驶人外，机动车所有人、管理人仅在对第1款第（三）项或第（四）项行为负有直接责任时依第1款处罚。"
     scopeNote := "对第（一）（二）项行为的共同犯罪认定另依刑法总则共犯规定判断，不直接适用第2款特殊主体规定。" },
   [.vehicleDriverOnRoad, .directlyResponsibleOwnerOrManager]⟩

@[legal_model] def dangerousDrivingActorRoleTerms :
    LegalModel.EnumerationMapping dangerousDrivingActorRoles :=
  { entries := [
      ("在道路上驾驶机动车", [.vehicleDriverOnRoad]),
      ("机动车所有人、管理人", [.directlyResponsibleOwnerOrManager])] }

/-- 第133条之一案件事实记录。 -/
@[legal_model] structure Art133_1Facts where
  actorRole : Option DangerousDrivingActorRole
  drivingOnRoad : FactStatus
  prong : DangerousDrivingProng → FactStatus
  directlyResponsibleForItem3Or4 : FactStatus
  constitutesOtherCrime : FactStatus
  otherCrimeHeavierPenalty : FactStatus

/-- 第133条之一第1款、第2款危险驾驶罪入罪判定。 -/
@[legal_model] def art133_1Conviction : LegalModel (Art133_1Facts → FactStatus) :=
  ⟨{ source := dangerousDrivingProngs.reading.source
     supporting := dangerousDrivingProngs.reading.supporting ++ [
       ⟨dangerousDrivingActorRoles.reading.source, .relatedProvision,
        "第2款机动车所有人、管理人对第3、4项负直接责任之入罪路径。"⟩]
     methods := [.literal, .systematic]
     conclusion := "驾驶人在道路上实施四项情形之一，或所有人、管理人对道路上第（三）（四）项行为负有直接责任时，成立本条犯罪要件。"
     scopeNote := "主体身份未查明时返回未决。"
     externalFacts := ["行为人系驾驶人或所有人/管理人、道路驾驶事实、四项危险驾驶情形及直接责任。"] },
   fun f =>
     match f.actorRole with
     | none => .undetermined
     | some .vehicleDriverOnRoad =>
       let anyProng :=
         (f.prong .chaseRacingEgregious).or
           ((f.prong .drunkDriving).or
             ((f.prong .schoolBusOrPassengerSevereOverloadOrSpeeding).or
               (f.prong .hazmatTransportEndangeringPublicSafety)))
       f.drivingOnRoad.and anyProng
     | some .directlyResponsibleOwnerOrManager =>
       let item3Or4 :=
         (f.prong .schoolBusOrPassengerSevereOverloadOrSpeeding).or
           (f.prong .hazmatTransportEndangeringPublicSafety)
       FactStatus.all [f.drivingOnRoad, f.directlyResponsibleForItem3Or4, item3Or4]⟩

/-- 第133条之一第3款竞合处断走向：
`some false` 表示按第133条之一第1款（处拘役1–6个月并处罚金）定罪处罚；
`some true` 表示同时构成其他犯罪且其他犯罪处罚较重，依照处罚较重的规定定罪处罚；
`none` 表示不构成本条行为或竞合轻重事实尚未查明。 -/
@[legal_model] def art133_1Disposition : LegalModel (Art133_1Facts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 133 1) "3"
        "有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     supporting := [
       ⟨dangerousDrivingProngs.reading.source, .relatedProvision, "第1款处拘役并处罚金。"⟩,
       ⟨dangerousDrivingActorRoles.reading.source, .relatedProvision, "第2款所有人、管理人直接责任。"⟩]
     methods := [.literal, .systematic]
     conclusion := "满足前两款要件且不同时构成更重犯罪时按本条处拘役并处罚金；同时构成处罚较重的其他犯罪（如交通肇事罪或以危险方法危害公共安全罪）时从一重处断。"
     scopeNote := "仅在竞合成立与轻重比较均已查明时返回确定处断分支。" },
   fun f =>
     if art133_1Conviction.expected f = .established then
       match f.constitutesOtherCrime with
       | .negated => some false
       | .established =>
         match f.otherCrimeHeavierPenalty with
         | .established => some true
         | .negated => some false
         | .undetermined => none
       | .undetermined => none
     else none⟩

/-- 第42条单罪拘役整月期限合法区间：“一个月以上六个月以下”对应闭区间 `[1, 6]` 个月。 -/
@[legal_model] def singleDetentionValid : LegalModel (Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 42 "1"
        "拘役的期限，为一个月以上六个月以下。"
     methods := [.literal]
     conclusion := "单罪判处拘役（含危险驾驶罪单罪量刑）的整月合法幅度为1至6个月（含本数）。"
     scopeNote := "以整月为单位刻画法定上下限。" },
   fun months => decide (1 ≤ months ∧ months ≤ 6)⟩

/-- 第45条单罪有期徒刑整月期限合法区间：“为六个月以上十五年以下”对应闭区间 `[6, 180]` 个月。 -/
@[legal_model] def singleFixedTermValid : LegalModel (Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
        "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。"
     methods := [.literal]
     conclusion := "除死缓减刑与数罪并罚外，单罪有期徒刑整月合法幅度为6至180个月（含本数），最低起点与拘役最高上限在6个月处相接。"
     scopeNote := "第50条与第69条突破15年上限的情形分别依各该条核定。" },
   fun months => decide (6 ≤ months ∧ months ≤ 180)⟩

/-- 第69条第1款有期徒刑数罪并罚分段封顶月数：总和刑期不满35年（420个月）的最高不超过20年（240个月），
35年以上的最高不超过25年（300个月）。 -/
@[legal_model] def art69FixedTermCap (sumMonths : Nat) : Nat :=
  if sumMonths < 420 then 240 else 300

/-- 第69条第1款多罪拘役并罚合法决定区间：`[数刑中最高刑期, min 总和刑期 12]`（拘役最高不能超过一年即12个月）。 -/
@[legal_model] def art69DetentionBand : LegalModel (List Nat → Option (Nat × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 69 "1"
        "判决宣告以前一人犯数罪的，除判处死刑和无期徒刑的以外，应当在总和刑期以下、数刑中最高刑期以上，酌情决定执行的刑期，但是管制最高不能超过三年，拘役最高不能超过一年，有期徒刑总和刑期不满三十五年的，最高不能超过二十年，总和刑期在三十五年以上的，最高不能超过二十五年。"
     supporting := [
       ⟨singleDetentionValid.reading.source, .relatedProvision, "第42条单罪拘役期限1至6个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "数项合法单罪拘役并罚的决定刑期下限为各单罪最高刑期，上限为总和刑期与12个月之较小值；两项6个月拘役并罚最高可达12个月。"
     scopeNote := "输入列表为空或含超出1至6个月的单罪拘役时返回 none。" },
   fun ds =>
     if !ds.isEmpty && ds.all singleDetentionValid.expected then
       some (ds.foldr Nat.max 0, Nat.min ds.sum 12)
     else none⟩

/-- 第69条第1款多罪有期徒刑并罚决定刑期合法性判定（含35年/420个月分段封顶20年/25年）。 -/
@[legal_model] def art69FixedTermDecisionValid : LegalModel (List Nat → Nat → Bool) :=
  ⟨{ source := art69DetentionBand.reading.source
     supporting := [
       ⟨singleFixedTermValid.reading.source, .relatedProvision, "第45条单罪有期徒刑期限6至180个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "数项合法单罪有期徒刑并罚决定刑期须不低于数刑最高刑期，且不超过总和刑期与240/300个月分段上限。"
     scopeNote := "仅核有期徒刑同种刑并罚区间；不同刑种吸收与并科见第69条第2款。" },
   fun fs decided =>
     !fs.isEmpty &&
     fs.all singleFixedTermValid.expected &&
     decide (fs.foldr Nat.max 0 ≤ decided ∧ decided ≤ Nat.min fs.sum (art69FixedTermCap fs.sum))⟩

/-- 第69条第1款、第2款数罪主刑组合状态：
分别记录经第1款同种并罚后的拘役月数（`[1, 12]`）、有期徒刑月数（`[6, 300]`）与管制月数（`[3, 36]`）。 -/
@[legal_model] structure Art69CustodyMix where
  combinedDetentionMonths : Option Nat
  combinedFixedTermMonths : Option Nat
  combinedControlMonths : Option Nat

/-- 数罪组合中各主刑分量的第69条第1款边界合法性校验（且至少包含一项主刑）。 -/
@[legal_model] def art69CustodyMixValid (m : Art69CustodyMix) : Bool :=
  let detOk := match m.combinedDetentionMonths with
    | none => true
    | some d => decide (1 ≤ d ∧ d ≤ 12)
  let fixOk := match m.combinedFixedTermMonths with
    | none => true
    | some f => decide (6 ≤ f ∧ f ≤ 300)
  let ctlOk := match m.combinedControlMonths with
    | none => true
    | some c => decide (3 ≤ c ∧ c ≤ 36)
  let nonEmpty := m.combinedDetentionMonths.isSome ||
    m.combinedFixedTermMonths.isSome ||
    m.combinedControlMonths.isSome
  detOk && fixOk && ctlOk && nonEmpty

/-- 第69条第2款字面吸收与并科执行月数：返回 `some (实际执行监禁/拘役月数, 刑满后仍须执行管制月数)`。
字面规则：“数罪中有判处有期徒刑和拘役的，执行有期徒刑”，不校验有期徒刑月数是否短于并罚后的拘役月数；
而管制则“有期徒刑、拘役执行完毕后，管制仍须执行”。 -/
@[legal_model] def art69LiteralExecutedMonths :
    LegalModel (Art69CustodyMix → Option (Nat × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 69 "2"
        "数罪中有判处有期徒刑和拘役的，执行有期徒刑。数罪中有判处有期徒刑和管制，或者拘役和管制的，有期徒刑、拘役执行完毕后，管制仍须执行。"
     supporting := [
       ⟨art69DetentionBand.reading.source, .relatedProvision, "第1款拘役数罪并罚最高可达12个月。"⟩,
       ⟨singleFixedTermValid.reading.source, .relatedProvision, "第45条有期徒刑最低可为6个月。"⟩]
     methods := [.literal]
     conclusion := "只要数罪中存在有期徒刑，字面即仅执行有期徒刑月数（拘役被全部吸收）；管制月数在监禁或拘役执行完毕后继续执行。"
     scopeNote := "当并罚拘役为7至12个月而有期徒刑为6至D-1个月时，字面吸收导致实际监禁月数下降。" },
   fun m =>
     if art69CustodyMixValid m then
       let custody :=
         match m.combinedFixedTermMonths, m.combinedDetentionMonths with
         | some f, _      => f
         | none,   some d => d
         | none,   none   => 0
       some (custody, m.combinedControlMonths.getD 0)
     else none⟩

/-- 保底吸收修法/限制解释模型：有期徒刑吸收拘役时，实际执行自由刑月数不得低于原本应执行的并罚拘役月数（`max F D`）。 -/
@[legal_model] def art69FloorPatchedMonths :
    LegalModel (Art69CustodyMix → Option (Nat × Nat)) :=
  ⟨{ source := art69DetentionBand.reading.source
     supporting := [
       ⟨art69LiteralExecutedMonths.reading.source, .relatedProvision,
        "第2款有期徒刑吸收拘役规则与第1款最高刑期以上原则之体系协调。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "以 max(有期徒刑月数, 并罚拘役月数) 作为执行下限，使增加有期徒刑新罪永不缩短原定执行自由刑期，并在有期徒刑不短于拘役时与字面规则完全重合。"
     scopeNote := "作为消除刑期交叉区间量刑倒挂的体系/修法对照模型。" },
   fun m =>
     if art69CustodyMixValid m then
       let custody :=
         match m.combinedFixedTermMonths, m.combinedDetentionMonths with
         | some f, some d => Nat.max f d
         | some f, none   => f
         | none,   some d => d
         | none,   none   => 0
       some (custody, m.combinedControlMonths.getD 0)
     else none⟩

/-- 第69条第2款有期徒刑与拘役交叉区间实际执行自由刑月数的两类候选读法（`false` 为字面无条件下限吸收，`true` 为保底吸收补正）。 -/
@[legal_model] def art69AbsorptionCandidate :
    LegalModel (Bool → Interpretation.Candidate (Art69CustodyMix × Nat)) :=
  ⟨{ source := art69LiteralExecutedMonths.reading.source
     supporting := [
       ⟨art69DetentionBand.reading.source, .relatedProvision, "第1款拘役并罚上限12个月及数刑中最高刑期以上原则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在拘役并罚7至12个月且另犯有期徒刑6至D-1个月的交叉区间案件上，字面吸收读法与保底补正读法对实际应执行自由刑月数给出相反判断。"
     scopeNote := "输入二元组为 (数罪主刑组合, 拟核验执行自由刑月数)。" },
   fun floorPatched => {
     id := if floorPatched then "art69.para2.floor_preserving_absorption"
           else "art69.para2.literal_unconditional_absorption"
     provisionId := "cn_08_001#art69.2"
     methods := if floorPatched then [.systematic, .purposive] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国刑法第六十九条第一款、第二款"
       effectiveDate := some 20240301
       scopeNote := "有期徒刑与拘役并罚在刑期交叉区间（拘役7–12个月、有期徒刑6–11个月）的执行月数" }
     status := .unverified
     applies := fun p =>
       art69CustodyMixValid p.1 = true ∧
       p.1.combinedDetentionMonths.isSome = true ∧
       p.1.combinedFixedTermMonths.isSome = true
     holds := fun p =>
       if floorPatched then
         (art69FloorPatchedMonths.expected p.1).map Prod.fst = some p.2
       else
         (art69LiteralExecutedMonths.expected p.1).map Prod.fst = some p.2 }⟩

/-- 第133条之一危险驾驶罪四项入罪情形、第2款所有人/管理人仅限第（三）（四）项主体边界及第3款较重罪名竞合刻画定理。 -/
theorem art133_1Conviction_and_competition_iff (f : Art133_1Facts) :
    (art133_1Conviction.expected
      { f with
        actorRole := some .vehicleDriverOnRoad } = .established ↔
      f.drivingOnRoad = .established ∧
      (f.prong .chaseRacingEgregious = .established ∨
       f.prong .drunkDriving = .established ∨
       f.prong .schoolBusOrPassengerSevereOverloadOrSpeeding = .established ∨
       f.prong .hazmatTransportEndangeringPublicSafety = .established)) ∧
    (art133_1Conviction.expected
      { f with
        actorRole := some .directlyResponsibleOwnerOrManager } = .established ↔
      f.drivingOnRoad = .established ∧
      f.directlyResponsibleForItem3Or4 = .established ∧
      (f.prong .schoolBusOrPassengerSevereOverloadOrSpeeding = .established ∨
       f.prong .hazmatTransportEndangeringPublicSafety = .established)) ∧
    art133_1Conviction.expected
      { actorRole := some .directlyResponsibleOwnerOrManager
        drivingOnRoad := .established
        prong := fun
          | .chaseRacingEgregious => .established
          | .drunkDriving => .established
          | .schoolBusOrPassengerSevereOverloadOrSpeeding => .negated
          | .hazmatTransportEndangeringPublicSafety => .negated
        directlyResponsibleForItem3Or4 := .established
        constitutesOtherCrime := .negated
        otherCrimeHeavierPenalty := .negated } = .negated ∧
    (art133_1Disposition.expected f = some false ↔
      art133_1Conviction.expected f = .established ∧
      (f.constitutesOtherCrime = .negated ∨
       (f.constitutesOtherCrime = .established ∧ f.otherCrimeHeavierPenalty = .negated))) ∧
    (art133_1Disposition.expected f = some true ↔
      art133_1Conviction.expected f = .established ∧
      f.constitutesOtherCrime = .established ∧
      f.otherCrimeHeavierPenalty = .established) := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · simp [art133_1Conviction, FactStatus.and_eq_established_iff, either]
  · simp [art133_1Conviction, FactStatus.all, FactStatus.and_eq_established_iff, either]
  · by_cases hConv : art133_1Conviction.expected f = .established
    · cases hOther : f.constitutesOtherCrime <;>
        cases hHeavy : f.otherCrimeHeavierPenalty <;>
        simp [art133_1Disposition, hConv, hOther, hHeavy]
    · simp [art133_1Disposition, hConv]
  · by_cases hConv : art133_1Conviction.expected f = .established
    · cases hOther : f.constitutesOtherCrime <;>
        cases hHeavy : f.otherCrimeHeavierPenalty <;>
        simp [art133_1Disposition, hConv, hOther, hHeavy]
    · simp [art133_1Disposition, hConv]

/-- 第42条单罪拘役（1–6个月）、第45条单罪有期徒刑（6–180个月）与第69条第1款并罚封顶（拘役12个月、有期徒刑420个月分段240/300个月）边界定理。 -/
theorem art42_art45_art69_bounds_edges :
    singleDetentionValid.expected 0 = false ∧
    singleDetentionValid.expected 1 = true ∧
    singleDetentionValid.expected 6 = true ∧
    singleDetentionValid.expected 7 = false ∧
    singleFixedTermValid.expected 5 = false ∧
    singleFixedTermValid.expected 6 = true ∧
    singleFixedTermValid.expected 180 = true ∧
    singleFixedTermValid.expected 181 = false ∧
    art69FixedTermCap 419 = 240 ∧
    art69FixedTermCap 420 = 300 ∧
    art69DetentionBand.expected [] = none ∧
    art69DetentionBand.expected [0, 3] = none ∧
    art69DetentionBand.expected [7] = none ∧
    art69DetentionBand.expected [6, 6] = some (6, 12) ∧
    art69DetentionBand.expected [6, 6, 4] = some (6, 12) ∧
    art69DetentionBand.expected [3, 4] = some (4, 7) ∧
    art69FixedTermDecisionValid.expected [] 0 = false ∧
    art69FixedTermDecisionValid.expected [5, 60] 60 = false ∧
    art69FixedTermDecisionValid.expected [181, 60] 200 = false ∧
    art69FixedTermDecisionValid.expected [120, 60] 119 = false ∧
    art69FixedTermDecisionValid.expected [120, 60] 120 = true ∧
    art69FixedTermDecisionValid.expected [120, 60] 180 = true ∧
    art69FixedTermDecisionValid.expected [120, 60] 181 = false ∧
    art69FixedTermDecisionValid.expected [180, 180, 59] 240 = true ∧
    art69FixedTermDecisionValid.expected [180, 180, 59] 241 = false ∧
    art69FixedTermDecisionValid.expected [180, 180, 60] 300 = true ∧
    art69FixedTermDecisionValid.expected [180, 180, 60] 301 = false := by
  decide

/-- 第69条第1款、第2款主刑组合合法性与字面执行（含管制不吸收并科执行）充要刻画定理。 -/
theorem art69LiteralExecutedMonths_iff (m : Art69CustodyMix) :
    (art69CustodyMixValid ⟨some 0, none, none⟩ = false ∧
     art69CustodyMixValid ⟨some 1, none, none⟩ = true ∧
     art69CustodyMixValid ⟨some 12, none, none⟩ = true ∧
     art69CustodyMixValid ⟨some 13, none, none⟩ = false ∧
     art69CustodyMixValid ⟨none, some 5, none⟩ = false ∧
     art69CustodyMixValid ⟨none, some 6, none⟩ = true ∧
     art69CustodyMixValid ⟨none, some 300, none⟩ = true ∧
     art69CustodyMixValid ⟨none, some 301, none⟩ = false ∧
     art69CustodyMixValid ⟨none, none, some 2⟩ = false ∧
     art69CustodyMixValid ⟨none, none, some 37⟩ = false ∧
     art69CustodyMixValid ⟨none, none, none⟩ = false ∧
     art69LiteralExecutedMonths.expected ⟨some 10, none, some 24⟩ = some (10, 24) ∧
     art69LiteralExecutedMonths.expected ⟨none, none, some 3⟩ = some (0, 3) ∧
     art69LiteralExecutedMonths.expected ⟨none, none, some 36⟩ = some (0, 36)) ∧
    ((art69LiteralExecutedMonths.expected m).isSome = true ↔ art69CustodyMixValid m = true) := by
  refine ⟨by decide, ?_⟩
  cases h : art69CustodyMixValid m <;> simp [art69LiteralExecutedMonths, h]

/-- 反隐藏冲突核心定理（#448 第3项）：
1. 具体算例：两罪各判拘役6个月（如危险驾驶罪与其他拘役罪），依第69条第1款合法并罚决定拘役12个月时实际执行12个月；
   若同一判决另增加一罪判处有期徒刑6个月，依第69条第2款字面吸收规则，实际执行自由刑反而由12个月骤降至6个月（增加犯罪反减刑6个月）；
2. 全称充要刻画：对任意合法并罚拘役 `D ∈ [1, 12]` 与合法并罚有期徒刑 `F ∈ [6, 300]`，增加该有期徒刑罪名在字面规则下严格缩短
   实际执行自由刑月数，**当且仅当** `F < D`（即全部 `7 ≤ D ≤ 12` 且 `6 ≤ F ≤ D - 1` 的刑期交叉区间）。 -/
theorem art69_fixed_absorbs_detention_inversion (det fixed : Nat)
    (hDetLo : 1 ≤ det) (hDetHi : det ≤ 12)
    (hFixLo : 6 ≤ fixed) (hFixHi : fixed ≤ 300) :
    art69DetentionBand.expected [6, 6] = some (6, 12) ∧
    art69LiteralExecutedMonths.expected ⟨some 12, none, none⟩ = some (12, 0) ∧
    art69LiteralExecutedMonths.expected ⟨some 12, some 6, none⟩ = some (6, 0) ∧
    (∃ cExecBefore cExecAfter : Nat,
      art69LiteralExecutedMonths.expected ⟨some det, none, none⟩ = some (cExecBefore, 0) ∧
      art69LiteralExecutedMonths.expected ⟨some det, some fixed, none⟩ = some (cExecAfter, 0) ∧
      (cExecAfter < cExecBefore ↔ fixed < det)) := by
  have hValidOnly : art69CustodyMixValid ⟨some det, none, none⟩ = true := by
    simp [art69CustodyMixValid, hDetLo, hDetHi]
  have hValidBoth : art69CustodyMixValid ⟨some det, some fixed, none⟩ = true := by
    simp [art69CustodyMixValid, hDetLo, hDetHi, hFixLo, hFixHi]
  refine ⟨by decide, by decide, by decide, det, fixed, ?_, ?_, Iff.rfl⟩
  · simp [art69LiteralExecutedMonths, hValidOnly]
  · simp [art69LiteralExecutedMonths, hValidBoth]

/-- 保底吸收补丁单调性与常规区间一致性定理（#448 第3项）：
对任意合法拘役 `D ∈ [1, 12]`、有期徒刑 `F ∈ [6, 300]` 及可选管制 `ctl`：
1. 保底模型 `art69FloorPatchedMonths` 下增加有期徒刑罪名后的执行自由刑 `max F D` 恒不低于原拘役 `D`（彻底消除增加犯罪反减刑）；
2. 当且仅当 `D ≤ F` 时，保底模型与字面规则 `art69LiteralExecutedMonths` 输出完全一致。 -/
theorem art69_floor_patch_monotone_and_agrees_iff (det fixed : Nat) (ctl : Option Nat)
    (hValid : art69CustodyMixValid ⟨some det, some fixed, ctl⟩ = true) :
    let detOnly : Art69CustodyMix := ⟨some det, none, ctl⟩
    let combined : Art69CustodyMix := ⟨some det, some fixed, ctl⟩
    art69FloorPatchedMonths.expected detOnly = some (det, ctl.getD 0) ∧
    art69FloorPatchedMonths.expected combined = some (Nat.max fixed det, ctl.getD 0) ∧
    det ≤ Nat.max fixed det ∧
    (art69FloorPatchedMonths.expected combined = art69LiteralExecutedMonths.expected combined ↔
      det ≤ fixed) := by
  have hDetOnlyValid : art69CustodyMixValid ⟨some det, none, ctl⟩ = true := by
    unfold art69CustodyMixValid at hValid ⊢
    cases ctl <;> simp_all
  refine ⟨?_, ?_, Nat.le_max_right fixed det, ?_⟩
  · simp [art69FloorPatchedMonths, hDetOnlyValid]
  · simp [art69FloorPatchedMonths, hValid]
  · simp only [art69FloorPatchedMonths, art69LiteralExecutedMonths, hValid, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq, and_true, Nat.max_def]
    split <;> omega

/-- 第69条第2款有期徒刑吸收拘役候选解释元数据校验与 `Interpretation.DisagreeOn` 分歧定理（#448 第3项）。 -/
theorem art69_absorption_candidates_disagree :
    (art69AbsorptionCandidate.expected false).status = .unverified ∧
    (art69AbsorptionCandidate.expected false).methods = [.literal] ∧
    (art69AbsorptionCandidate.expected true).methods = [.systematic, .purposive] ∧
    (art69AbsorptionCandidate.expected false).basis.activeOn 20240300 = false ∧
    (art69AbsorptionCandidate.expected false).basis.activeOn 20240301 = true ∧
    (art69AbsorptionCandidate.expected false).holds (⟨some 12, some 6, none⟩, 6) ∧
    (∀ b : Bool, ∀ p : Art69CustodyMix × Nat,
      (art69AbsorptionCandidate.expected b).applies p ↔
        art69CustodyMixValid p.1 = true ∧
        p.1.combinedDetentionMonths.isSome = true ∧
        p.1.combinedFixedTermMonths.isSome = true) ∧
    Interpretation.DisagreeOn
      (art69AbsorptionCandidate.expected false).applies
      (art69AbsorptionCandidate.expected false).holds
      (art69AbsorptionCandidate.expected true).holds := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [art69AbsorptionCandidate]; decide
  · intro b p
    rfl
  · let witness : Art69CustodyMix × Nat := (⟨some 12, some 6, none⟩, 12)
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · dsimp only [witness, art69AbsorptionCandidate]; decide
    · dsimp only [witness, art69AbsorptionCandidate]; decide
    · dsimp only [witness, art69AbsorptionCandidate]; decide

/-! ## 三、《反有组织犯罪法》第2条、第36条、第37条：减刑假释复核与开庭通知主体不对称（#448 第10项） -/

/-- 《反有组织犯罪法》第2条、第36条、第37条涉及的四类有组织犯罪罪犯角色。 -/
@[legal_model, legal_non_action] inductive AocOffenderCategory where
  | mafiaOrganizerOrLeader
  | otherMafiaCrimeOffender
  | evilForceRingleader
  | otherEvilForceOffender
  deriving DecidableEq, Repr

@[legal_model] def aocOffenderCategories : LegalModel (List AocOffenderCategory) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 36 "1"
        "对被判处十年以上有期徒刑、无期徒刑、死刑缓期二年执行的黑社会性质组织的组织者、领导者或者恶势力组织的首要分子减刑的，执行机关应当依法提出减刑建议，报经省、自治区、直辖市监狱管理机关复核后，提请人民法院裁定。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "1"
          "本法所称有组织犯罪，是指《中华人民共和国刑法》第二百九十四条规定的组织、领导、参加黑社会性质组织犯罪，以及黑社会性质组织、恶势力组织实施的犯罪。",
        .relatedProvision, "第2条第1款区分黑社会性质组织犯罪与恶势力组织实施的犯罪。"⟩,
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "2"
          "本法所称恶势力组织，是指经常纠集在一起，以暴力、威胁或者其他手段，在一定区域或者行业领域内多次实施违法犯罪活动，为非作恶，欺压群众，扰乱社会秩序、经济秩序，造成较为恶劣的社会影响，但尚未形成黑社会性质组织的犯罪组织。",
        .relatedProvision, "第2条第2款明定恶势力组织系尚未形成黑社会性质组织的犯罪组织。"⟩,
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 37 "1"
          "人民法院审理黑社会性质组织犯罪罪犯的减刑、假释案件，应当通知人民检察院、执行机关参加审理，并通知被报请减刑、假释的罪犯参加，听取其意见。",
        .relatedProvision, "第37条强制通知对象仅写黑社会性质组织犯罪罪犯。"⟩]
     methods := [.literal, .systematic]
     conclusion := "综合第2条、第36条、第37条，有组织犯罪罪犯按黑社会性质组织与恶势力组织、首脑/组织领导者与一般罪犯划分为四类。"
     scopeNote := "恶势力组织依第2条第2款尚未形成黑社会性质组织，两类组织属性在法定概念上互斥。" },
   [.mafiaOrganizerOrLeader, .otherMafiaCrimeOffender,
    .evilForceRingleader, .otherEvilForceOffender]⟩

@[legal_model] def aocOffenderCategoryTerms :
    LegalModel.EnumerationMapping aocOffenderCategories :=
  { entries := [
      ("黑社会性质组织的组织者、领导者", [.mafiaOrganizerOrLeader]),
      ("参加黑社会性质组织犯罪", [.otherMafiaCrimeOffender]),
      ("恶势力组织的首要分子", [.evilForceRingleader]),
      ("恶势力组织实施的犯罪", [.otherEvilForceOffender])] }

/-- 第36条第1款减刑省级复核触发的三类重刑幅度。 -/
@[legal_model, legal_non_action] inductive AocHeavySentenceKind where
  | fixedTermAtLeastTenYears
  | lifeImprisonment
  | deathWithTwoYearReprieve
  deriving DecidableEq, Repr

@[legal_model] def aocHeavySentenceKinds : LegalModel (List AocHeavySentenceKind) :=
  ⟨{ source := aocOffenderCategories.reading.source
     methods := [.literal]
     conclusion := "第36条第1款减刑特殊复核要求原判刑罚为十年以上有期徒刑、无期徒刑或死刑缓期二年执行。"
     scopeNote := "十年以上有期徒刑含本数（即120个月及以上）。" },
   [.fixedTermAtLeastTenYears, .lifeImprisonment, .deathWithTwoYearReprieve]⟩

@[legal_model] def aocHeavySentenceKindTerms :
    LegalModel.EnumerationMapping aocHeavySentenceKinds :=
  { entries := [
      ("十年以上有期徒刑", [.fixedTermAtLeastTenYears]),
      ("无期徒刑", [.lifeImprisonment]),
      ("死刑缓期二年执行", [.deathWithTwoYearReprieve])] }

/-- 第36条、第37条涵盖的两类刑罚变更案件：减刑与假释。 -/
@[legal_model, legal_non_action] inductive LenienceCaseKind where
  | commutation
  | parole
  deriving DecidableEq, Repr

@[legal_model] def lenienceCaseKinds : LegalModel (List LenienceCaseKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 37 "1"
        "人民法院审理黑社会性质组织犯罪罪犯的减刑、假释案件，应当通知人民检察院、执行机关参加审理，并通知被报请减刑、假释的罪犯参加，听取其意见。"
     methods := [.literal]
     conclusion := "减刑与假释两类刑罚执行变更案件分别核定复核与审理通知程序。"
     scopeNote := "仅表征案件程序类别，实体减刑假释间隔期依刑法第78–81条另核。" },
   [.commutation, .parole]⟩

@[legal_model] def lenienceCaseKindTerms :
    LegalModel.EnumerationMapping lenienceCaseKinds :=
  { entries := [
      ("减刑", [.commutation]),
      ("假释", [.parole])] }

/-- 按原判整月有期徒刑或无期/死缓状态归类第36条第1款重刑档位（无期与死缓互斥；有期徒刑以 `120` 个月为“十年以上”下界）。 -/
@[legal_model] def classifyAocHeavySentence
    (fixedTermMonths : Option Nat) (isLife isDeathReprieve : Bool) : Option AocHeavySentenceKind :=
  if isDeathReprieve then
    if isLife || fixedTermMonths.isSome then none else some .deathWithTwoYearReprieve
  else if isLife then
    if fixedTermMonths.isSome then none else some .lifeImprisonment
  else
    match fixedTermMonths with
    | some m => if 120 ≤ m then some .fixedTermAtLeastTenYears else none
    | none => none

/-- 《反有组织犯罪法》第2、36、37条减刑假释案件事实记录。 -/
@[legal_model] structure AocLenienceFacts where
  offenderCategory : Option AocOffenderCategory
  caseKind : Option LenienceCaseKind
  hasFormedMafiaOrganization : FactStatus
  fixedTermMonths : Option Nat
  isLifeImprisonment : Bool
  isDeathWithTwoYearReprieve : Bool
  executingOrganProposed : FactStatus
  provincialPrisonAdminReviewed : FactStatus
  submittedToCourtForRuling : FactStatus
  procuratorateNotified : FactStatus
  executingOrganNotifiedToAttend : FactStatus
  offenderNotifiedAndHeard : FactStatus

/-- 第2条第1款、第2款组织属性一致性核验：
黑社会性质组织罪犯须满足 `hasFormedMafiaOrganization = .established`，
恶势力组织罪犯依第2条第2款“尚未形成黑社会性质组织”须满足 `hasFormedMafiaOrganization = .negated`；
角色与组织形成状态矛盾时返回 `.undetermined`（防止将恶势力直接混同为已形成黑社会性质组织）。 -/
@[legal_model] def aocArt2GroupConsistency : LegalModel (AocLenienceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "2"
        "本法所称恶势力组织，是指经常纠集在一起，以暴力、威胁或者其他手段，在一定区域或者行业领域内多次实施违法犯罪活动，为非作恶，欺压群众，扰乱社会秩序、经济秩序，造成较为恶劣的社会影响，但尚未形成黑社会性质组织的犯罪组织。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 2 "1"
          "本法所称有组织犯罪，是指《中华人民共和国刑法》第二百九十四条规定的组织、领导、参加黑社会性质组织犯罪，以及黑社会性质组织、恶势力组织实施的犯罪。",
        .relatedProvision, "第1款有组织犯罪总括定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "恶势力组织以尚未形成黑社会性质组织为法定界分要件；同一组织角色与黑社会性质形成状态相反时记录不一致，保持未决。"
     scopeNote := "仅核罪犯类别与第2条组织层级界分的一致性。"
     externalFacts := ["罪犯所属组织角色及是否已形成黑社会性质组织。"] },
   fun f =>
     match f.offenderCategory with
     | none => .undetermined
     | some .mafiaOrganizerOrLeader | some .otherMafiaCrimeOffender =>
       if f.hasFormedMafiaOrganization = .negated then .undetermined
       else f.hasFormedMafiaOrganization
     | some .evilForceRingleader | some .otherEvilForceOffender =>
       if f.hasFormedMafiaOrganization = .established then .undetermined
       else f.hasFormedMafiaOrganization.not⟩

/-- 第36条第1款、第2款省级监狱管理机关特殊复核程序判定：返回 `(是否触发省级复核程序, 触发且三步程序合规)`。 -/
@[legal_model] def aocArt36ProvincialReview :
    LegalModel (AocLenienceFacts → FactStatus × FactStatus) :=
  ⟨{ source := aocOffenderCategories.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 36 "2"
          "对黑社会性质组织的组织者、领导者或者恶势力组织的首要分子假释的，适用前款规定的程序。",
        .relatedProvision, "第2款假释案件无10年刑期门槛地准用第1款省级复核程序。"⟩,
       ⟨aocArt2GroupConsistency.reading.source, .relatedProvision, "第2条第2款两类组织定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "黑社会性质组织的组织者、领导者与恶势力组织的首要分子在假释时、或在被判处十年以上有期徒刑/无期/死缓而减刑时，均须经省级监狱管理机关复核后提请法院裁定。"
     scopeNote := "一般参加人员及判处不满十年有期徒刑者的减刑不触发本条特殊复核。"
     externalFacts := ["罪犯组织角色、减刑或假释类别、原判刑期档位及执行机关报请与省级复核记录。"] },
   fun f =>
     let consistent := aocArt2GroupConsistency.expected f
     let roleTrig : FactStatus :=
       match f.offenderCategory with
       | none => .undetermined
       | some .mafiaOrganizerOrLeader | some .evilForceRingleader => .established
       | some .otherMafiaCrimeOffender | some .otherEvilForceOffender => .negated
     let kindAndSentenceTrig : FactStatus :=
       match f.caseKind with
       | none => .undetermined
       | some .parole => .established
       | some .commutation =>
         FactStatus.ofBool
           (classifyAocHeavySentence f.fixedTermMonths
             f.isLifeImprisonment f.isDeathWithTwoYearReprieve).isSome
     let trig := FactStatus.all [consistent, roleTrig, kindAndSentenceTrig]
     let complied := FactStatus.all [
       trig, f.executingOrganProposed,
       f.provincialPrisonAdminReviewed, f.submittedToCourtForRuling]
     (trig, complied)⟩

/-- 第37条字面强制通知与听取意见义务判定：返回 `(是否触发第37条强制三方通知义务, 触发且三方通知听取意见全部履行)`。
严格依第37条字面“黑社会性质组织犯罪罪犯”（结合第2条第2款恶势力尚未形成黑社会性质组织），恶势力组织首要分子及一般成员返回 `.negated`。 -/
@[legal_model] def aocArt37LiteralHearingNotice :
    LegalModel (AocLenienceFacts → FactStatus × FactStatus) :=
  ⟨{ source := lenienceCaseKinds.reading.source
     supporting := [
       ⟨aocArt2GroupConsistency.reading.source, .relatedProvision,
        "第2条第2款明定恶势力组织尚未形成黑社会性质组织。"⟩,
       ⟨aocOffenderCategories.reading.source, .relatedProvision,
        "第36条将恶势力组织的首要分子与黑社会性质组织的组织者、领导者并列，与本条主语形成对比。"⟩]
     methods := [.literal, .systematic]
     conclusion := "字面仅在审理黑社会性质组织犯罪罪犯（含组织领导者及一般罪犯）的减刑、假释案件时触发通知检察院、执行机关及罪犯本人参加审理并听取意见的强制义务。"
     scopeNote := "恶势力组织的首要分子虽受第36条同等省级严格复核，字面却不在第37条黑社会性质组织犯罪罪犯范围内。"
     externalFacts := ["罪犯是否属黑社会性质组织犯罪罪犯、案件系减刑或假释、三方通知及听取意见履行状态。"] },
   fun f =>
     let consistent := aocArt2GroupConsistency.expected f
     let caseKnown : FactStatus :=
       match f.caseKind with
       | none => .undetermined
       | some _ => .established
     let mafiaOffender : FactStatus :=
       match f.offenderCategory with
       | none => .undetermined
       | some .mafiaOrganizerOrLeader | some .otherMafiaCrimeOffender => .established
       | some .evilForceRingleader | some .otherEvilForceOffender => .negated
     let trig := FactStatus.all [consistent, caseKnown, mafiaOffender]
     let complied := FactStatus.all [
       trig, f.procuratorateNotified,
       f.executingOrganNotifiedToAttend, f.offenderNotifiedAndHeard]
     (trig, complied)⟩

/-- 复核—审理保障体系对齐读法下的第37条通知触发：凡属黑社会性质组织犯罪罪犯，**或**已受第36条省级特殊复核程序规制的恶势力组织首要分子，均触发三方通知听取意见义务。 -/
@[legal_model] def aocArt37ReviewAlignedTrigger (f : AocLenienceFacts) : FactStatus :=
  (aocArt37LiteralHearingNotice.expected f).1.or (aocArt36ProvincialReview.expected f).1

/-- 第37条强制通知审理适用主体范围的两类候选解释（`false` 为字面仅限黑社会性质组织犯罪罪犯，`true` 为涵盖第36条复核对象的体系对齐读法）。 -/
@[legal_model] def aocArt37HearingCandidate :
    LegalModel (Bool → Interpretation.Candidate AocLenienceFacts) :=
  ⟨{ source := lenienceCaseKinds.reading.source
     supporting := [
       ⟨aocOffenderCategories.reading.source, .relatedProvision, "第36条第1款并列规定恶势力组织的首要分子。"⟩,
       ⟨.inEdition ⟨"cn_08_003", "2021-12-24"⟩ 36 "2"
          "对黑社会性质组织的组织者、领导者或者恶势力组织的首要分子假释的，适用前款规定的程序。",
        .relatedProvision, "第36条第2款假释特殊复核程序。"⟩,
       ⟨aocArt2GroupConsistency.reading.source, .relatedProvision, "第2条第2款两类组织界分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对受第36条省级复核的恶势力组织首要分子减刑假释案件，字面读法不触发第37条强制通知义务，而复核—审理体系对齐读法触发该义务。"
     scopeNote := "两候选解释均标为 .unverified，供结合立法说明、减刑假释司法解释及审判实务复核。" },
   fun reviewAligned => {
     id := if reviewAligned then "aoc.art37.review_aligned_hearing_notice"
           else "aoc.art37.literal_mafia_only_hearing_notice"
     provisionId := "cn_08_003#art37.1"
     methods := if reviewAligned then [.systematic, .purposive] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国反有组织犯罪法第三十六条、第三十七条"
       effectiveDate := some 20220501
       scopeNote := "恶势力组织首要分子减刑、假释审理参与及通知保障衔接" }
     status := .unverified
     applies := fun f =>
       aocArt2GroupConsistency.expected f = .established ∧
       f.caseKind.isSome = true ∧
       f.offenderCategory.isSome = true
     holds := fun f =>
       if reviewAligned then aocArt37ReviewAlignedTrigger f = .established
       else (aocArt37LiteralHearingNotice.expected f).1 = .established }⟩

/-- 《反有组织犯罪法》第36条省级复核触发与履行充要刻画及10年（120个月）刑期边界定理。 -/
theorem aocArt36ProvincialReview_iff (f : AocLenienceFacts) :
    (classifyAocHeavySentence (some 119) false false = none ∧
     classifyAocHeavySentence (some 120) false false = some .fixedTermAtLeastTenYears ∧
     classifyAocHeavySentence none true false = some .lifeImprisonment ∧
     classifyAocHeavySentence none false true = some .deathWithTwoYearReprieve ∧
     classifyAocHeavySentence (some 120) true false = none ∧
     classifyAocHeavySentence none true true = none ∧
     classifyAocHeavySentence (some 120) false true = none) ∧
    ((aocArt36ProvincialReview.expected f).1 = .established ↔
      aocArt2GroupConsistency.expected f = .established ∧
      (f.offenderCategory = some .mafiaOrganizerOrLeader ∨
       f.offenderCategory = some .evilForceRingleader) ∧
      (f.caseKind = some .parole ∨
       (f.caseKind = some .commutation ∧
        (classifyAocHeavySentence f.fixedTermMonths
          f.isLifeImprisonment f.isDeathWithTwoYearReprieve).isSome = true))) ∧
    ((aocArt36ProvincialReview.expected f).2 = .established ↔
      (aocArt36ProvincialReview.expected f).1 = .established ∧
      f.executingOrganProposed = .established ∧
      f.provincialPrisonAdminReviewed = .established ∧
      f.submittedToCourtForRuling = .established) := by
  refine ⟨by decide, ?_, ?_⟩
  · cases hCat : f.offenderCategory with
    | none =>
      simp [aocArt36ProvincialReview, aocArt2GroupConsistency, hCat,
        FactStatus.all, FactStatus.and_eq_established_iff]
    | some cat =>
      cases hKind : f.caseKind with
      | none =>
        simp [aocArt36ProvincialReview, hKind, FactStatus.all, FactStatus.and_eq_established_iff]
      | some kind =>
        cases cat <;> cases kind <;>
          cases hH : (classifyAocHeavySentence f.fixedTermMonths
            f.isLifeImprisonment f.isDeathWithTwoYearReprieve).isSome <;>
          simp [aocArt36ProvincialReview, hCat, hKind, hH, FactStatus.ofBool,
            FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [aocArt36ProvincialReview, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

/-- 《反有组织犯罪法》第37条字面强制通知审理与听取意见充要刻画及第2条组织属性矛盾未决定理。 -/
theorem aocArt37LiteralHearingNotice_iff (f : AocLenienceFacts) :
    (aocArt2GroupConsistency.expected
      { f with offenderCategory := some .evilForceRingleader
               hasFormedMafiaOrganization := .established } = .undetermined ∧
     aocArt2GroupConsistency.expected
      { f with offenderCategory := some .mafiaOrganizerOrLeader
               hasFormedMafiaOrganization := .negated } = .undetermined) ∧
    ((aocArt37LiteralHearingNotice.expected f).1 = .established ↔
      f.hasFormedMafiaOrganization = .established ∧
      f.caseKind.isSome = true ∧
      (f.offenderCategory = some .mafiaOrganizerOrLeader ∨
       f.offenderCategory = some .otherMafiaCrimeOffender)) ∧
    ((aocArt37LiteralHearingNotice.expected f).2 = .established ↔
      (aocArt37LiteralHearingNotice.expected f).1 = .established ∧
      f.procuratorateNotified = .established ∧
      f.executingOrganNotifiedToAttend = .established ∧
      f.offenderNotifiedAndHeard = .established) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · cases hCat : f.offenderCategory with
    | none =>
      simp [aocArt37LiteralHearingNotice, aocArt2GroupConsistency, hCat,
        FactStatus.all, FactStatus.and_eq_established_iff]
    | some cat =>
      cases hKind : f.caseKind with
      | none =>
        simp [aocArt37LiteralHearingNotice, hKind, FactStatus.all, FactStatus.and_eq_established_iff]
      | some kind =>
        cases cat <;> cases hM : f.hasFormedMafiaOrganization <;>
          simp [aocArt37LiteralHearingNotice, aocArt2GroupConsistency, hCat, hKind, hM,
            FactStatus.all, FactStatus.and_eq_established_iff]
  · simp [aocArt37LiteralHearingNotice, FactStatus.all, FactStatus.and_eq_established_iff, and_assoc]

/-- 反隐藏冲突核心定理（#448 第10项）：第36条与第37条双向主体不对称定理：
1. 被判处12年（144个月）有期徒刑的恶势力组织首要分子报请减刑（或假释）：第36条省级复核强制触发（`.established`），
   但第37条字面三方审理通知义务为 `.negated`（出现受同等严格复核却无第37条明文审理参与保障的缺口）；
2. 反之，黑社会性质组织一般参加罪犯报请减刑或假释：不触发第36条省级复核（`.negated`），却触发第37条强制审理通知（`.established`）。 -/
theorem aoc_art36_art37_bidirectional_subject_asymmetry (base : AocLenienceFacts) :
    let evilLeader12y : AocLenienceFacts :=
      { base with
        offenderCategory := some .evilForceRingleader
        caseKind := some .commutation
        hasFormedMafiaOrganization := .negated
        fixedTermMonths := some 144
        isLifeImprisonment := false
        isDeathWithTwoYearReprieve := false }
    let mafiaMember8y : AocLenienceFacts :=
      { base with
        offenderCategory := some .otherMafiaCrimeOffender
        caseKind := some .commutation
        hasFormedMafiaOrganization := .established
        fixedTermMonths := some 96
        isLifeImprisonment := false
        isDeathWithTwoYearReprieve := false }
    (aocArt36ProvincialReview.expected evilLeader12y).1 = .established ∧
    (aocArt37LiteralHearingNotice.expected evilLeader12y).1 = .negated ∧
    aocArt37ReviewAlignedTrigger evilLeader12y = .established ∧
    (aocArt36ProvincialReview.expected mafiaMember8y).1 = .negated ∧
    (aocArt37LiteralHearingNotice.expected mafiaMember8y).1 = .established := by
  simp [aocArt36ProvincialReview, aocArt37LiteralHearingNotice, aocArt37ReviewAlignedTrigger,
    aocArt2GroupConsistency, classifyAocHeavySentence, FactStatus.all, FactStatus.and,
    FactStatus.or, FactStatus.not, FactStatus.ofBool]

/-- 《反有组织犯罪法》第37条候选解释元数据校验（2022-05-01施行边界）与 `Interpretation.DisagreeOn` 分歧定理（#448 第10项）。 -/
theorem aoc_art37_candidates_disagree :
    (aocArt37HearingCandidate.expected false).status = .unverified ∧
    (aocArt37HearingCandidate.expected false).methods = [.literal] ∧
    (aocArt37HearingCandidate.expected true).methods = [.systematic, .purposive] ∧
    (aocArt37HearingCandidate.expected false).basis.activeOn 20220500 = false ∧
    (aocArt37HearingCandidate.expected false).basis.activeOn 20220501 = true ∧
    (∀ b : Bool, ∀ f : AocLenienceFacts,
      (aocArt37HearingCandidate.expected b).applies f ↔
        aocArt2GroupConsistency.expected f = .established ∧
        f.caseKind.isSome = true ∧
        f.offenderCategory.isSome = true) ∧
    Interpretation.DisagreeOn
      (aocArt37HearingCandidate.expected false).applies
      (aocArt37HearingCandidate.expected false).holds
      (aocArt37HearingCandidate.expected true).holds := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_, ?_⟩
  · intro b f
    rfl
  · let witness : AocLenienceFacts := {
      offenderCategory := some .evilForceRingleader
      caseKind := some .commutation
      hasFormedMafiaOrganization := .negated
      fixedTermMonths := some 144
      isLifeImprisonment := false
      isDeathWithTwoYearReprieve := false
      executingOrganProposed := .established
      provincialPrisonAdminReviewed := .established
      submittedToCourtForRuling := .established
      procuratorateNotified := .negated
      executingOrganNotifiedToAttend := .negated
      offenderNotifiedAndHeard := .negated }
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · dsimp only [witness, aocArt37HearingCandidate]; decide
    · dsimp only [witness, aocArt37HearingCandidate]; decide
    · dsimp only [witness, aocArt37HearingCandidate]; decide

/-! ## 四、《反电信网络诈骗法》第6、15、18、25、43条：支付结算监测义务主体错位与防真空边界（#448 第11项） -/

/-- 第6条第5款并列规定的四类反电信网络诈骗风险防控义务主体。 -/
@[legal_model, legal_non_action] inductive AntiFraudOperatorClass where
  | telecomBusinessOperator
  | bankingFinancialInstitution
  | nonBankPaymentInstitution
  | internetServiceProvider
  deriving DecidableEq, Repr

@[legal_model] def antiFraudOperatorClasses : LegalModel (List AntiFraudOperatorClass) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 6 "5"
        "电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者承担风险防控责任，建立反电信网络诈骗内部控制机制和安全责任制度，加强新业务涉诈风险安全评估。"
     methods := [.literal]
     conclusion := "总则第6条第5款将电信业务经营者、银行业金融机构、非银行支付机构、互联网服务提供者作为四类并列风险防控主体。"
     scopeNote := "后续第二章（电信治理）、第三章（金融治理）、第四章（互联网治理）分别按该主体分类配置具体义务与第39–43条罚则。" },
   [.telecomBusinessOperator, .bankingFinancialInstitution,
    .nonBankPaymentInstitution, .internetServiceProvider]⟩

@[legal_model] def antiFraudOperatorClassTerms :
    LegalModel.EnumerationMapping antiFraudOperatorClasses :=
  { entries := [
      ("电信业务经营者", [.telecomBusinessOperator]),
      ("银行业金融机构", [.bankingFinancialInstitution]),
      ("非银行支付机构", [.nonBankPaymentInstitution]),
      ("互联网服务提供者", [.internetServiceProvider])] }

/-- 第25条第2款第（一）至（四）项明列的四类涉诈支持、帮助监测业务。 -/
@[legal_model, legal_non_action] inductive Art25p2MonitoredService where
  | networkResourceService
  | networkPromotionService
  | appWebsiteTechMaintenanceService
  | paymentSettlementService
  deriving DecidableEq, Repr

@[legal_model] def art25p2MonitoredServices : LegalModel (List Art25p2MonitoredService) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2"
        "电信业务经营者、互联网服务提供者应当依照国家有关规定，履行合理注意义务，对利用下列业务从事涉诈支持、帮助活动进行监测识别和处置："
     supporting := [
       ⟨.inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2.1"
          "（一）提供互联网接入、服务器托管、网络存储、通讯传输、线路出租、域名解析等网络资源服务；",
        .relatedProvision, "第1项网络资源服务。"⟩,
       ⟨.inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2.2"
          "（二）提供信息发布或者搜索、广告推广、引流推广等网络推广服务；",
        .relatedProvision, "第2项网络推广服务。"⟩,
       ⟨.inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2.3"
          "（三）提供应用程序、网站等网络技术、产品的制作、维护服务；",
        .relatedProvision, "第3项应用程序与网站技术制作维护服务。"⟩,
       ⟨.inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2.4"
          "（四）提供支付结算服务。",
        .relatedProvision, "第4项提供支付结算服务。"⟩]
     methods := [.literal]
     conclusion := "第25条第2款将网络资源、网络推广、应用网站制作维护与提供支付结算四类业务列为监测识别和处置对象，但主语仅列电信业务经营者与互联网服务提供者。"
     scopeNote := "第（四）项支付结算服务与第三章第15、18条金融治理主体的衔接构成核心解释议题。" },
   [.networkResourceService, .networkPromotionService,
    .appWebsiteTechMaintenanceService, .paymentSettlementService]⟩

@[legal_model] def art25p2MonitoredServiceTerms :
    LegalModel.EnumerationMapping art25p2MonitoredServices :=
  { entries := [
      ("网络资源服务", [.networkResourceService]),
      ("网络推广服务", [.networkPromotionService]),
      ("制作、维护服务", [.appWebsiteTechMaintenanceService]),
      ("提供支付结算服务", [.paymentSettlementService])] }

/-- 《反电信网络诈骗法》第15、18、25、43条支付结算监测与处罚核验事实记录（罚款金额单位为整数“分”，1元=100分）。 -/
@[legal_model] structure PaymentMonitoringFacts where
  operatorClass : Option AntiFraudOperatorClass
  deliversPaymentViaInternet : FactStatus
  providesService : Art25p2MonitoredService → FactStatus
  performedCustomerDueDiligence : FactStatus
  establishedArt18AnomalyMonitoring : FactStatus
  tookArt18PreventiveMeasures : FactStatus
  performedArt25ReasonableCareDisposal : FactStatus
  violationSerious : FactStatus
  entityFineFen : Nat
  individualFineFen : Option Nat

/-- 第15条第1款银行业金融机构、非银行支付机构提供支付结算服务的客户尽职调查义务：返回 `(义务触发, 触发且履行)`。 -/
@[legal_model] def art15PaymentDueDiligence :
    LegalModel (PaymentMonitoringFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 15 "1"
        "银行业金融机构、非银行支付机构为客户开立银行账户、支付账户及提供支付结算服务，和与客户业务关系存续期间，应当建立客户尽职调查制度，依法识别受益所有人，采取相应风险管理措施，防范银行账户、支付账户等被用于电信网络诈骗活动。"
     supporting := [
       ⟨antiFraudOperatorClasses.reading.source, .relatedProvision, "第6条第5款四类主体分类。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第15条明确将提供支付结算服务的法定主体界定为银行业金融机构与非银行支付机构，并课以客户尽职调查义务。"
     scopeNote := "电信业务经营者与一般互联网服务提供者非本条义务主体。"
     externalFacts := ["机构主体类别、是否提供支付结算服务及客户尽职调查履行情况。"] },
   fun f =>
     let finSubj : FactStatus :=
       match f.operatorClass with
       | none => .undetermined
       | some .bankingFinancialInstitution | some .nonBankPaymentInstitution => .established
       | some .telecomBusinessOperator | some .internetServiceProvider => .negated
     let trig := finSubj.and (f.providesService .paymentSettlementService)
     (trig, trig.and f.performedCustomerDueDiligence)⟩

/-- 第18条第1款、第3款银行业金融机构、非银行支付机构支付结算监测与异常账户防范义务：返回 `(监测义务触发, 触发且监测防范全部履行)`。 -/
@[legal_model] def art18PaymentAnomalyMonitoring :
    LegalModel (PaymentMonitoringFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 18 "1"
        "银行业金融机构、非银行支付机构应当对银行账户、支付账户及支付结算服务加强监测，建立完善符合电信网络诈骗活动特征的异常账户和可疑交易监测机制。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_004", "2022-12-01"⟩ 18 "3"
          "对监测识别的异常账户和可疑交易，银行业金融机构、非银行支付机构应当根据风险情况，采取核实交易情况、重新核验身份、延迟支付结算、限制或者中止有关业务等必要的防范措施。",
        .relatedProvision, "第3款异常账户与可疑交易必要防范措施。"⟩,
       ⟨art15PaymentDueDiligence.reading.source, .relatedProvision, "第15条支付结算服务主体对应。"⟩]
     methods := [.literal, .systematic]
     conclusion := "银行业金融机构与非银行支付机构对支付结算服务负有第18条异常账户和可疑交易监测及防范义务，故第25条第2款主体错位并不导致支付结算完全无监管真空。"
     scopeNote := "违反第15、18条的行政责任适用第40条金融监管罚则，区别于第43条针对第25条第2款的罚则。"
     externalFacts := ["金融机构或非银行支付机构身份、支付结算业务提供、异常监测机制与风险防范措施履行情况。"] },
   fun f =>
     let trig := (art15PaymentDueDiligence.expected f).1
     (trig, FactStatus.all [trig, f.establishedArt18AnomalyMonitoring, f.tookArt18PreventiveMeasures])⟩

/-- 第25条第2款字面主体互斥读法（按第6条第5款四类主体互不交叉）：
仅电信业务经营者与互联网服务提供者为适格义务主体；返回 `(第25条第2款义务触发, 触发且未履行合理注意监测处置构成违反应按第43条追责)`。 -/
@[legal_model] def art25p2LiteralDutyAndBreach :
    LegalModel (PaymentMonitoringFacts → FactStatus × FactStatus) :=
  ⟨{ source := art25p2MonitoredServices.reading.source
     supporting := art25p2MonitoredServices.reading.supporting ++ [
       ⟨antiFraudOperatorClasses.reading.source, .relatedProvision,
        "第6条第5款将非银行支付机构、银行业金融机构与电信业务经营者、互联网服务提供者四类并列。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按第6条第5款四类主体并列体系的字面读法，第25条第2款义务仅约束电信业务经营者与互联网服务提供者，银行业金融机构与非银行支付机构不构成违反第25条第2款之主体。"
     scopeNote := "在此读法下，实际持牌提供支付结算的银行业金融机构与非银行支付机构均不落入第25条第2款第（四）项义务主体。"
     externalFacts := ["四分类主体身份、四项业务提供情况及合理注意监测处置履行状态。"] },
   fun f =>
     let subj : FactStatus :=
       match f.operatorClass with
       | none => .undetermined
       | some .telecomBusinessOperator | some .internetServiceProvider => .established
       | some .bankingFinancialInstitution | some .nonBankPaymentInstitution => .negated
     let anySvc :=
       (f.providesService .networkResourceService).or
         ((f.providesService .networkPromotionService).or
           ((f.providesService .appWebsiteTechMaintenanceService).or
             (f.providesService .paymentSettlementService)))
     let trig := subj.and anySvc
     (trig, trig.and f.performedArt25ReasonableCareDisposal.not)⟩

/-- 第25条第2款第（四）项广义“互联网服务提供者”功能解释读法下的违法构成：
除电信业务经营者与一般互联网服务提供者外，通过互联网提供支付结算服务的非银行支付机构（`deliversPaymentViaInternet = .established`）
在提供第（四）项支付结算服务未履行合理注意监测处置时，亦视为违反第25条第2款。 -/
@[legal_model] def art25p2BroadPaymentBreach :
    LegalModel (PaymentMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 25 "2.4"
        "（四）提供支付结算服务。"
     supporting := [
       ⟨art25p2MonitoredServices.reading.source, .relatedProvision, "第25条第2款互联网服务提供者监测识别处置义务统领句。"⟩,
       ⟨antiFraudOperatorClasses.reading.source, .relatedProvision, "第6条第5款未对互联网服务提供者作排他性闭合定义。"⟩]
     methods := [.purposive, .systematic]
     conclusion := "为避免第25条第2款第（四）项沦为空置条文，广义功能读法将通过互联网提供支付结算服务的非银行支付机构纳入第（四）项互联网服务提供者范畴。"
     scopeNote := "此读法会使互联网非银行支付机构同时面临第40条（违反第18条）与第43条（违反第25条第2款）罚则竞合，待有权解释明确。"
     externalFacts := ["非银行支付机构是否通过互联网提供支付结算服务及是否未履行合理注意处置。"] },
   fun f =>
     match f.operatorClass with
     | some .nonBankPaymentInstitution =>
       FactStatus.all [
         f.deliversPaymentViaInternet,
         f.providesService .paymentSettlementService,
         f.performedArt25ReasonableCareDisposal.not]
     | _ => (art25p2LiteralDutyAndBreach.expected f).2⟩

/-- 第43条违反第25条第2款的双罚阶梯合法性核验（以分计值）：
- 情节较轻（`violationSerious = .negated`）：机构罚款5万元至50万元（`[5_000_000, 50_000_000]` 分），不并处个人罚款（`individualFineFen = none`）；
- 情节严重（`violationSerious = .established`）：机构罚款50万元至500万元（`[50_000_000, 500_000_000]` 分），并对其直接负责的主管人员和其他直接责任人员处1万元至20万元罚款（`[1_000_000, 20_000_000]` 分）。 -/
@[legal_model] def art43PenaltyBandValid :
    LegalModel (Bool → PaymentMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-12-01"⟩ 43 "1"
        "违反本法第二十五条第二款规定，由有关主管部门责令改正，情节较轻的，给予警告、通报批评，或者处五万元以上五十万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款，并可以由有关主管部门责令暂停相关业务、停业整顿、关闭网站或者应用程序，对其直接负责的主管人员和其他直接责任人员，处一万元以上二十万元以下罚款。"
     supporting := [
       ⟨art25p2MonitoredServices.reading.source, .relatedProvision, "所援引的第25条第2款前置义务。"⟩,
       ⟨art25p2BroadPaymentBreach.reading.source, .relatedProvision, "第25条第2款第（四）项支付结算服务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第43条以违反第25条第2款为前置条件，按情节较轻（5万–50万元单罚）与情节严重（50万–500万元机构罚及1万–20万元责任人员双罚）分级裁罚。"
     scopeNote := "情节较轻时单独选处警告、通报批评而不处机构罚款的情形不在罚款数额校验分支内；本函数核验罚款数额落入对应法定闭区间。"
     externalFacts := ["第25条第2款违反状态、情节较轻或严重认定、机构罚款分数与责任人员罚款分数。"] },
   fun broadIsp f =>
     let breach := if broadIsp then art25p2BroadPaymentBreach.expected f
                   else (art25p2LiteralDutyAndBreach.expected f).2
     let bandOk : FactStatus :=
       match f.violationSerious with
       | .undetermined => .undetermined
       | .negated =>
         FactStatus.ofBool
           (decide (5_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 50_000_000) &&
            f.individualFineFen.isNone)
       | .established =>
         let entOk := decide (50_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 500_000_000)
         let indOk := match f.individualFineFen with
           | none => false
           | some pf => decide (1_000_000 ≤ pf ∧ pf ≤ 20_000_000)
         FactStatus.ofBool (entOk && indOk)
     breach.and bandOk⟩

/-- 第25条第2款第（四）项及第43条对互联网非银行支付机构可适用性的两类候选解释：
`false` 为第6条第5款四类主体严格互斥的字面读法，`true` 为涵盖互联网支付机构的广义“互联网服务提供者”读法。 -/
@[legal_model] def art25p2Item4SubjectCandidate :
    LegalModel (Bool → Interpretation.Candidate PaymentMonitoringFacts) :=
  ⟨{ source := art25p2BroadPaymentBreach.reading.source
     supporting := [
       ⟨art25p2MonitoredServices.reading.source, .relatedProvision, "第25条第2款主语限定。"⟩,
       ⟨antiFraudOperatorClasses.reading.source, .relatedProvision, "第6条第5款四类主体并列。"⟩,
       ⟨art18PaymentAnomalyMonitoring.reading.source, .relatedProvision, "第18条支付机构专门监测义务。"⟩,
       ⟨art43PenaltyBandValid.reading.source, .relatedProvision, "第43条对应行政罚则。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "对通过互联网提供支付结算服务且未履行第25条第2款监测处置的非银行支付机构，字面四分类读法与广义互联网服务提供者读法对第25条第2款及第43条是否适用得出相反结论。"
     scopeNote := "两候选解释均标为 .unverified，供结合网信、电信与人民银行联合执法口径复核。" },
   fun broadIsp => {
     id := if broadIsp then "atf.art25p2_item4.broad_internet_payment_provider"
           else "atf.art25p2_item4.literal_four_class_disjoint"
     provisionId := "cn_08_004#art25.2.4"
     methods := if broadIsp then [.systematic, .purposive] else [.literal, .systematic]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国反电信网络诈骗法第六条第五款、第二十五条第二款第四项、第四十三条"
       effectiveDate := some 20221201
       scopeNote := "第25条第2款第（四）项提供支付结算服务监测义务主体与非银行支付机构衔接" }
     status := .unverified
     applies := fun f =>
       f.operatorClass.isSome = true ∧
       f.deliversPaymentViaInternet ≠ .undetermined ∧
       (∀ s, f.providesService s ≠ .undetermined) ∧
       f.performedArt25ReasonableCareDisposal ≠ .undetermined ∧
       f.violationSerious ≠ .undetermined
     holds := fun f =>
       art43PenaltyBandValid.expected broadIsp f = .established }⟩

/-- 第15条、第18条防真空定理与第25条第2款字面主体错位并存证明（#448 第11项）：
对提供支付结算服务的银行业金融机构与非银行支付机构：
1. 第15条客户尽职调查义务与第18条异常账户可疑交易监测义务均确定触发（`.established`），证明法律对支付结算并非毫无监测规定；
2. 但在第25条第2款字面主体限定下，两类持牌支付结算机构的触发与违法状态恒为 `.negated`。 -/
theorem art15_art18_prevent_vacuum_while_art25p2_literal_excludes_payment_orgs
    (f : PaymentMonitoringFacts)
    (hPay : f.providesService .paymentSettlementService = .established) :
    let bank := { f with operatorClass := some .bankingFinancialInstitution }
    let nonBank := { f with operatorClass := some .nonBankPaymentInstitution }
    (art15PaymentDueDiligence.expected bank).1 = .established ∧
    (art18PaymentAnomalyMonitoring.expected bank).1 = .established ∧
    (art25p2LiteralDutyAndBreach.expected bank).1 = .negated ∧
    (art25p2LiteralDutyAndBreach.expected bank).2 = .negated ∧
    (art15PaymentDueDiligence.expected nonBank).1 = .established ∧
    (art18PaymentAnomalyMonitoring.expected nonBank).1 = .established ∧
    (art25p2LiteralDutyAndBreach.expected nonBank).1 = .negated ∧
    (art25p2LiteralDutyAndBreach.expected nonBank).2 = .negated := by
  simp [art15PaymentDueDiligence, art18PaymentAnomalyMonitoring,
    art25p2LiteralDutyAndBreach, hPay, FactStatus.and]

/-- 第15条客户尽职调查与第18条异常账户监测及必要防范措施履行充要刻画定理。 -/
theorem art15_art18_fulfillment_iff (f : PaymentMonitoringFacts) :
    ((art15PaymentDueDiligence.expected f).2 = .established ↔
      (f.operatorClass = some .bankingFinancialInstitution ∨
       f.operatorClass = some .nonBankPaymentInstitution) ∧
      f.providesService .paymentSettlementService = .established ∧
      f.performedCustomerDueDiligence = .established) ∧
    ((art18PaymentAnomalyMonitoring.expected f).2 = .established ↔
      (f.operatorClass = some .bankingFinancialInstitution ∨
       f.operatorClass = some .nonBankPaymentInstitution) ∧
      f.providesService .paymentSettlementService = .established ∧
      f.establishedArt18AnomalyMonitoring = .established ∧
      f.tookArt18PreventiveMeasures = .established) := by
  constructor
  · cases hOp : f.operatorClass with
    | none =>
      simp [art15PaymentDueDiligence, hOp, FactStatus.and_eq_established_iff]
    | some op =>
      cases op <;>
        simp [art15PaymentDueDiligence, hOp, FactStatus.and_eq_established_iff]
  · cases hOp : f.operatorClass with
    | none =>
      simp [art18PaymentAnomalyMonitoring, art15PaymentDueDiligence, hOp,
        FactStatus.all, FactStatus.and_eq_established_iff]
    | some op =>
      cases op <;>
        simp [art18PaymentAnomalyMonitoring, art15PaymentDueDiligence, hOp,
          FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第25条第2款字面违法构成与广义互联网支付机构违法构成的充要刻画定理。 -/
theorem art25p2_literal_and_broad_breach_iff (f : PaymentMonitoringFacts) :
    ((art25p2LiteralDutyAndBreach.expected f).2 = .established ↔
      (f.operatorClass = some .telecomBusinessOperator ∨
       f.operatorClass = some .internetServiceProvider) ∧
      (f.providesService .networkResourceService = .established ∨
       f.providesService .networkPromotionService = .established ∨
       f.providesService .appWebsiteTechMaintenanceService = .established ∨
       f.providesService .paymentSettlementService = .established) ∧
      f.performedArt25ReasonableCareDisposal = .negated) ∧
    (art25p2BroadPaymentBreach.expected
      { f with operatorClass := some .nonBankPaymentInstitution } = .established ↔
      f.deliversPaymentViaInternet = .established ∧
      f.providesService .paymentSettlementService = .established ∧
      f.performedArt25ReasonableCareDisposal = .negated) := by
  constructor
  · cases hOp : f.operatorClass with
    | none =>
      simp [art25p2LiteralDutyAndBreach, hOp, FactStatus.and_eq_established_iff]
    | some op =>
      cases op <;>
        simp [art25p2LiteralDutyAndBreach, hOp, FactStatus.and_eq_established_iff,
          either, negative]
  · simp [art25p2BroadPaymentBreach, FactStatus.all, FactStatus.and_eq_established_iff, negative]

/-- 第43条双罚阶梯充要刻画与1分钱临界边界定理（5万/50万/500万机构罚款与1万/20万个人罚款全边界）。 -/
theorem art43PenaltyBandValid_iff_and_fen_edges (broadIsp : Bool) (f : PaymentMonitoringFacts) :
    (let baseIsp : PaymentMonitoringFacts := {
       operatorClass := some .internetServiceProvider
       deliversPaymentViaInternet := .established
       providesService := fun | .networkResourceService => .established | _ => .negated
       performedCustomerDueDiligence := .negated
       establishedArt18AnomalyMonitoring := .negated
       tookArt18PreventiveMeasures := .negated
       performedArt25ReasonableCareDisposal := .negated
       violationSerious := .negated
       entityFineFen := 5_000_000
       individualFineFen := none }
     art43PenaltyBandValid.expected false { baseIsp with entityFineFen := 4_999_999 } = .negated ∧
     art43PenaltyBandValid.expected false { baseIsp with entityFineFen := 5_000_000 } = .established ∧
     art43PenaltyBandValid.expected false { baseIsp with entityFineFen := 50_000_000 } = .established ∧
     art43PenaltyBandValid.expected false { baseIsp with entityFineFen := 50_000_001 } = .negated ∧
     art43PenaltyBandValid.expected false { baseIsp with individualFineFen := some 1_000_000 } = .negated ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 49_999_999,
                      individualFineFen := some 1_000_000 } = .negated ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 50_000_000,
                      individualFineFen := some 1_000_000 } = .established ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 500_000_000,
                      individualFineFen := some 20_000_000 } = .established ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 500_000_001,
                      individualFineFen := some 1_000_000 } = .negated ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 50_000_000,
                      individualFineFen := some 999_999 } = .negated ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 50_000_000,
                      individualFineFen := some 20_000_001 } = .negated ∧
     art43PenaltyBandValid.expected false
       { baseIsp with violationSerious := .established, entityFineFen := 50_000_000,
                      individualFineFen := none } = .negated) ∧
    (art43PenaltyBandValid.expected broadIsp f = .established ↔
      (if broadIsp then art25p2BroadPaymentBreach.expected f
       else (art25p2LiteralDutyAndBreach.expected f).2) = .established ∧
      ((f.violationSerious = .negated ∧
        5_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 50_000_000 ∧
        f.individualFineFen = none) ∨
       (f.violationSerious = .established ∧
        50_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 500_000_000 ∧
        ∃ pf, f.individualFineFen = some pf ∧ 1_000_000 ≤ pf ∧ pf ≤ 20_000_000))) := by
  refine ⟨by decide, ?_⟩
  simp only [art43PenaltyBandValid, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  cases hSer : f.violationSerious with
  | undetermined => simp
  | negated =>
    cases hInd : f.individualFineFen with
    | none =>
      by_cases hEnt : 5_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 50_000_000
      · simp [hEnt, FactStatus.ofBool]
      · simp [hEnt, FactStatus.ofBool]
    | some pf =>
      simp [FactStatus.ofBool]
  | established =>
    cases hInd : f.individualFineFen with
    | none =>
      simp [FactStatus.ofBool]
    | some pf =>
      by_cases hEnt : 50_000_000 ≤ f.entityFineFen ∧ f.entityFineFen ≤ 500_000_000
      · by_cases hPf : 1_000_000 ≤ pf ∧ pf ≤ 20_000_000
        · simp [hEnt, hPf, FactStatus.ofBool]
        · simp [hEnt, hPf, FactStatus.ofBool]
      · simp [hEnt, FactStatus.ofBool]
        omega

/-- 《反电信网络诈骗法》第25条第2款第（四）项与第43条候选解释元数据校验（2022-12-01施行边界）及 `Interpretation.DisagreeOn` 分歧定理（#448 第11项）。 -/
theorem art25p2_item4_candidates_disagree :
    (art25p2Item4SubjectCandidate.expected false).status = .unverified ∧
    (art25p2Item4SubjectCandidate.expected false).methods = [.literal, .systematic] ∧
    (art25p2Item4SubjectCandidate.expected true).methods = [.systematic, .purposive] ∧
    (art25p2Item4SubjectCandidate.expected false).basis.activeOn 20221200 = false ∧
    (art25p2Item4SubjectCandidate.expected false).basis.activeOn 20221201 = true ∧
    (∀ b : Bool, ∀ f : PaymentMonitoringFacts,
      (art25p2Item4SubjectCandidate.expected b).applies f ↔
        f.operatorClass.isSome = true ∧
        f.deliversPaymentViaInternet ≠ .undetermined ∧
        (∀ s, f.providesService s ≠ .undetermined) ∧
        f.performedArt25ReasonableCareDisposal ≠ .undetermined ∧
        f.violationSerious ≠ .undetermined) ∧
    Interpretation.DisagreeOn
      (art25p2Item4SubjectCandidate.expected false).applies
      (art25p2Item4SubjectCandidate.expected false).holds
      (art25p2Item4SubjectCandidate.expected true).holds := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_, ?_⟩
  · intro b f
    rfl
  · let witness : PaymentMonitoringFacts := {
      operatorClass := some .nonBankPaymentInstitution
      deliversPaymentViaInternet := .established
      providesService := fun | .paymentSettlementService => .established | _ => .negated
      performedCustomerDueDiligence := .negated
      establishedArt18AnomalyMonitoring := .negated
      tookArt18PreventiveMeasures := .negated
      performedArt25ReasonableCareDisposal := .negated
      violationSerious := .established
      entityFineFen := 100_000_000
      individualFineFen := some 5_000_000 }
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · dsimp only [witness, art25p2Item4SubjectCandidate]
      refine ⟨by decide, by decide, ?_, by decide, by decide⟩
      intro s
      cases s <;> decide
    · dsimp only [witness, art25p2Item4SubjectCandidate]; decide
    · dsimp only [witness, art25p2Item4SubjectCandidate]; decide

/-! ## 五、《反间谍法》第62、63条 × 《行政强制法》第28条：非罪非没收涉案财物解除返还缺口（#448 第12项） -/

/-- 《反间谍法》第63条第1款第（一）至（三）项明列的三类应当追缴、没收或采取措施消除隐患的涉案财物。 -/
@[legal_model, legal_non_action] inductive Art63TaintedPropertyKind where
  | illegalProceedsOrEspionageOwnTool
  | unlawfulStateSecretMaterial
  | unlawfulDedicatedEspionageEquipment
  deriving DecidableEq, Repr

@[legal_model] def art63TaintedPropertyKinds : LegalModel (List Art63TaintedPropertyKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_002", "2023-07-01"⟩ 63 "1"
        "涉案财物符合下列情形之一的，应当依法予以追缴、没收，或者采取措施消除隐患："
     supporting := [
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 63 "1.1"
          "（一）违法所得的财物及其孳息、收益，供实施间谍行为所用的本人财物；",
        .relatedProvision, "第1项违法所得及供实施间谍行为所用的本人财物。"⟩,
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 63 "1.2"
          "（二）非法获取、持有的属于国家秘密的文件、数据、资料、物品；",
        .relatedProvision, "第2项非法获取持有的国家秘密载体。"⟩,
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 63 "1.3"
          "（三）非法生产、销售、持有、使用的专用间谍器材。",
        .relatedProvision, "第3项非法专用间谍器材。"⟩]
     methods := [.literal]
     conclusion := "第63条限定三类应予追缴、没收或消除隐患的特定涉案财物；非间谍行为的一般阻碍执行任务所用自用财物（如堵路私家车）不在此列。"
     scopeNote := "第1项本人财物须以供实施间谍行为所用为要件。" },
   [.illegalProceedsOrEspionageOwnTool, .unlawfulStateSecretMaterial,
    .unlawfulDedicatedEspionageEquipment]⟩

@[legal_model] def art63TaintedPropertyTerms :
    LegalModel.EnumerationMapping art63TaintedPropertyKinds :=
  { entries := [
      ("违法所得的财物及其孳息、收益，供实施间谍行为所用的本人财物",
       [.illegalProceedsOrEspionageOwnTool]),
      ("非法获取、持有的属于国家秘密的文件、数据、资料、物品",
       [.unlawfulStateSecretMaterial]),
      ("非法生产、销售、持有、使用的专用间谍器材",
       [.unlawfulDedicatedEspionageEquipment])] }

/-- 《反间谍法》第62条第1款第（一）至（三）项明列的三类查封、扣押、冻结财物处置结果。 -/
@[legal_model, legal_non_action] inductive Art62DisposalAction where
  | handleUnderCriminalProcedure
  | confiscateOrDestroy
  | unsealReturnAndCompensateIfDamaged
  deriving DecidableEq, Repr

@[legal_model] def art62DisposalActions : LegalModel (List Art62DisposalAction) :=
  ⟨{ source := .inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1"
        "国家安全机关对依照本法查封、扣押、冻结的财物，应当妥善保管，并按照下列情形分别处理："
     supporting := [
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1.1"
          "（一）涉嫌犯罪的，依照《中华人民共和国刑事诉讼法》等有关法律的规定处理；",
        .relatedProvision, "第1项涉嫌犯罪移送刑诉法处理。"⟩,
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1.2"
          "（二）尚不构成犯罪，有违法事实的，对依法应当没收的予以没收，依法应当销毁的予以销毁；",
        .relatedProvision, "第2项非罪有违法事实时没收或销毁。"⟩,
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1.3"
          "（三）没有违法事实的，或者与案件无关的，应当解除查封、扣押、冻结，并及时返还相关财物；造成损失的，应当依法予以赔偿。",
        .relatedProvision, "第3项无违法事实或与案无关时解除并返还。"⟩]
     methods := [.literal]
     conclusion := "第62条第1款明示刑事处理、没收/销毁与解除返还三项处置分支。"
     scopeNote := "第（二）项未写出有违法事实且与案件有关但不属依法应没收销毁财物的解除返还分支。" },
   [.handleUnderCriminalProcedure, .confiscateOrDestroy, .unsealReturnAndCompensateIfDamaged]⟩

@[legal_model] def art62DisposalActionTerms :
    LegalModel.EnumerationMapping art62DisposalActions :=
  { entries := [
      ("依照《中华人民共和国刑事诉讼法》等有关法律的规定处理", [.handleUnderCriminalProcedure]),
      ("对依法应当没收的予以没收，依法应当销毁的予以销毁", [.confiscateOrDestroy]),
      ("应当解除查封、扣押、冻结，并及时返还相关财物", [.unsealReturnAndCompensateIfDamaged])] }

/-- 《行政强制法》第28条第1款第（一）至（五）项明列的五类解除查封、扣押法定事由。 -/
@[legal_model, legal_non_action] inductive AdminCompulsionArt28UnsealGround where
  | noUnlawfulAct
  | unrelatedToUnlawfulAct
  | dispositionMadeNoLongerNeeded
  | measurePeriodExpired
  | otherNoLongerNeeded
  deriving DecidableEq, Repr

@[legal_model] def adminCompulsionArt28Grounds :
    LegalModel (List AdminCompulsionArt28UnsealGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1"
        "有下列情形之一的，行政机关应当及时作出解除查封、扣押决定："
     supporting := [
       ⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1.1"
          "（一）当事人没有违法行为；",
        .relatedProvision, "第1项当事人无违法行为。"⟩,
       ⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1.2"
          "（二）查封、扣押的场所、设施或者财物与违法行为无关；",
        .relatedProvision, "第2项财物与违法行为无关。"⟩,
       ⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1.3"
          "（三）行政机关对违法行为已经作出处理决定，不再需要查封、扣押；",
        .relatedProvision, "第3项已作出处理决定不再需要查封扣押。"⟩,
       ⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1.4"
          "（四）查封、扣押期限已经届满；",
        .relatedProvision, "第4项查封扣押期限届满。"⟩,
       ⟨.inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "1.5"
          "（五）其他不再需要采取查封、扣押措施的情形。",
        .relatedProvision, "第5项其他不再需要情形。"⟩]
     methods := [.literal]
     conclusion := "一般行政强制法除无违法行为、与违法无关外，还明文规定已作处理决定不再需要、期限届满及其他不再需要三类解除事由。"
     scopeNote := "第2款进一步规定解除查封、扣押应当立即退还财物。" },
   [.noUnlawfulAct, .unrelatedToUnlawfulAct, .dispositionMadeNoLongerNeeded,
    .measurePeriodExpired, .otherNoLongerNeeded]⟩

@[legal_model] def adminCompulsionArt28GroundTerms :
    LegalModel.EnumerationMapping adminCompulsionArt28Grounds :=
  { entries := [
      ("当事人没有违法行为", [.noUnlawfulAct]),
      ("查封、扣押的场所、设施或者财物与违法行为无关", [.unrelatedToUnlawfulAct]),
      ("行政机关对违法行为已经作出处理决定，不再需要查封、扣押", [.dispositionMadeNoLongerNeeded]),
      ("查封、扣押期限已经届满", [.measurePeriodExpired]),
      ("其他不再需要采取查封、扣押措施的情形", [.otherNoLongerNeeded])] }

/-- 第63条三值要件核验：涉案财物符合第63条三项之一时应当依法追缴、没收或消除隐患。 -/
@[legal_model] def art63MandatoryRecovery :
    LegalModel ((Art63TaintedPropertyKind → FactStatus) → FactStatus) :=
  ⟨{ source := art63TaintedPropertyKinds.reading.source
     supporting := art63TaintedPropertyKinds.reading.supporting
     methods := [.literal]
     conclusion := "三项涉案财物属性任一确证即触发依法追缴、没收或采取措施消除隐患；三项均否定时不属于第63条追缴没收对象。"
     scopeNote := "其他法律另有特别没收或销毁规定的，结合具体单行法另核。"
     externalFacts := ["违法所得或供间谍行为所用本人财物、非法国家秘密载体、非法专用间谍器材认定。"] },
   fun t =>
     (t .illegalProceedsOrEspionageOwnTool).or
       ((t .unlawfulStateSecretMaterial).or
         (t .unlawfulDedicatedEspionageEquipment))⟩

/-- 国家安全机关查封、扣押、冻结财物处置的四维核心状态与《行政强制法》第28条事后解除条件记录。 -/
@[legal_model] structure SeizedPropertyFacts where
  suspectedCrime : Bool
  hasUnlawfulFact : Bool
  caseRelated : Bool
  art63Taint : Art63TaintedPropertyKind → Bool
  otherStatutoryConfiscateOrDestroy : Bool
  dispositionMadeNoLongerNeeded : Bool
  measurePeriodExpired : Bool
  otherNoLongerNeeded : Bool

/-- 财物是否属于第63条三项或依法应当没收、销毁的对象。 -/
@[legal_model] def confiscableOrDestructibleUnderArt63 (f : SeizedPropertyFacts) : Bool :=
  f.art63Taint .illegalProceedsOrEspionageOwnTool ||
  f.art63Taint .unlawfulStateSecretMaterial ||
  f.art63Taint .unlawfulDedicatedEspionageEquipment ||
  f.otherStatutoryConfiscateOrDestroy

/-- 《反间谍法》第62条第1款本法内部明文处置映射：
在 `(false, true, true, false)` 状态（不构成犯罪、有违法事实、与案件有关、但不属依法应没收或销毁对象）下返回 `none`。 -/
@[legal_model] def art62InternalDisposal :
    LegalModel (SeizedPropertyFacts → Option Art62DisposalAction) :=
  ⟨{ source := art62DisposalActions.reading.source
     supporting := art62DisposalActions.reading.supporting ++ [
       ⟨art63TaintedPropertyKinds.reading.source, .relatedProvision,
        "第63条界定本法涉案财物追缴、没收或消除隐患范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "仅依《反间谍法》第62条第1款三项明文，非罪、有违法事实且与案件有关但不应没收销毁的涉案财物不落入任一明示处置项。"
     scopeNote := "涉嫌犯罪优先走第（一）项刑事诉讼程序；非罪时再按第（二）（三）项核对。" },
   fun f =>
     if f.suspectedCrime then
       some .handleUnderCriminalProcedure
     else if f.hasUnlawfulFact && f.caseRelated && confiscableOrDestructibleUnderArt63 f then
       some .confiscateOrDestroy
     else if !f.hasUnlawfulFact || !f.caseRelated then
       some .unsealReturnAndCompensateIfDamaged
     else
       none⟩

/-- 《行政强制法》第28条第1款在非刑事、非应没收销毁查封扣押财物上的解除退还触发判定。 -/
@[legal_model] def adminCompulsionArt28Unseal :
    LegalModel (SeizedPropertyFacts → Bool) :=
  ⟨{ source := adminCompulsionArt28Grounds.reading.source
     supporting := adminCompulsionArt28Grounds.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "对不涉嫌犯罪且不属没收销毁对象的查封、扣押财物，具备无违法行为、与违法无关、已作处理决定不再需要、期限届满或其他不再需要五项情形之一的，应及时解除。"
     scopeNote := "冻结解除另见《行政强制法》第33条同构规定。" },
   fun f =>
     !f.suspectedCrime &&
     !confiscableOrDestructibleUnderArt63 f &&
     (!f.hasUnlawfulFact || !f.caseRelated ||
      f.dispositionMadeNoLongerNeeded || f.measurePeriodExpired || f.otherNoLongerNeeded)⟩

/-- 引入《行政强制法》第28条第1款、第2款一般法补充后的跨法处置模型：
保持《反间谍法》第62条全部既有明文分支不变，对本法未规定的 `(false, true, true, false)` 状态在满足第28条事后解除情形时返回解除并退还财物。 -/
@[legal_model] def art62CrossNormDisposal :
    LegalModel (SeizedPropertyFacts → Option Art62DisposalAction) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ 28 "2"
        "解除查封、扣押应当立即退还财物；已将鲜活物品或者其他不易保管的财物拍卖或者变卖的，退还拍卖或者变卖所得款项。变卖价格明显低于市场价格，给当事人造成损失的，应当给予补偿。"
     supporting := [
       ⟨adminCompulsionArt28Grounds.reading.source, .relatedProvision, "第28条第1款五项解除事由。"⟩,
       ⟨art62DisposalActions.reading.source, .companionNorm, "《反间谍法》第62条第1款特别法查封扣押冻结处置框架。"⟩]
     methods := [.systematic]
     conclusion := "以《行政强制法》第28条作为行政查封扣押一般法兜底后，违法行为处理完毕、期限届满或不再需要扣押的非没收涉案财物应当解除措施并退还。"
     scopeNote := "国家安全机关特别执法程序是否完全准用一般行政强制法，保留为候选解释分歧供专家复核。" },
   fun f =>
     match art62InternalDisposal.expected f with
     | some action => some action
     | none =>
       if adminCompulsionArt28Unseal.expected f then
         some .unsealReturnAndCompensateIfDamaged
       else none⟩

/-- 《反间谍法》第62条非罪非没收涉案财物能否依法解除并返还的两类候选解释：
`false` 为仅限本法第62条第1款第（三）项明文范围的封闭读法，`true` 为引入《行政强制法》第28条一般法补充读法。 -/
@[legal_model] def art62UnsealReturnCandidate :
    LegalModel (Bool → Interpretation.Candidate SeizedPropertyFacts) :=
  ⟨{ source := .inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1.3"
        "（三）没有违法事实的，或者与案件无关的，应当解除查封、扣押、冻结，并及时返还相关财物；造成损失的，应当依法予以赔偿。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_002", "2023-07-01"⟩ 62 "1.2"
          "（二）尚不构成犯罪，有违法事实的，对依法应当没收的予以没收，依法应当销毁的予以销毁；",
        .relatedProvision, "第2项仅规定应没收与应销毁财物。"⟩,
       ⟨art63TaintedPropertyKinds.reading.source, .relatedProvision, "第63条没收追缴范围。"⟩,
       ⟨adminCompulsionArt28Grounds.reading.source, .companionNorm, "《行政强制法》第28条第1款解除事由。"⟩,
       ⟨art62CrossNormDisposal.reading.source, .companionNorm, "《行政强制法》第28条第2款立即退还规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在尚不构成犯罪、有违法事实、与案件有关、不属第63条没收销毁范围且已作出处理决定不再需要继续扣押的案件上，本法封闭读法与《行政强制法》第28条补充读法就解除返还义务是否成立给出相反结论。"
     scopeNote := "两候选解释均标为 .unverified，供结合反间谍行政执法程序规范复核。" },
   fun crossNorm => {
     id := if crossNorm then "ce.art62.admin_compulsion_art28_supplemented_return"
           else "ce.art62.internal_closed_text_only"
     provisionId := "cn_08_002#art62.1.3"
     methods := if crossNorm then [.systematic] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国反间谍法第六十二条、中华人民共和国行政强制法第二十八条"
       effectiveDate := some 20230701
       scopeNote := "非刑事违法案件中不属没收销毁范围的涉案财物解除查封扣押与返还衔接" }
     status := .unverified
     applies := fun f =>
       f.suspectedCrime = false
     holds := fun f =>
       if crossNorm then
         art62CrossNormDisposal.expected f = some .unsealReturnAndCompensateIfDamaged
       else
         art62InternalDisposal.expected f = some .unsealReturnAndCompensateIfDamaged }⟩

/-- 《反间谍法》第63条三项涉案财物追缴没收要件充要刻画与非间谍一般阻碍执法自用车辆否定定理。 -/
theorem art63MandatoryRecovery_iff (t : Art63TaintedPropertyKind → FactStatus) :
    (art63MandatoryRecovery.expected t = .established ↔
      t .illegalProceedsOrEspionageOwnTool = .established ∨
      t .unlawfulStateSecretMaterial = .established ∨
      t .unlawfulDedicatedEspionageEquipment = .established) ∧
    art63MandatoryRecovery.expected (fun _ => .negated) = .negated := by
  refine ⟨?_, rfl⟩
  simp [art63MandatoryRecovery, either]

/-- 《反间谍法》第62条第1款第（二）项关联第63条三类涉案财物或其他法定没收销毁事由的布尔充要刻画定理。 -/
theorem confiscableOrDestructibleUnderArt63_iff (f : SeizedPropertyFacts) :
    confiscableOrDestructibleUnderArt63 f = true ↔
      f.art63Taint .illegalProceedsOrEspionageOwnTool = true ∨
      f.art63Taint .unlawfulStateSecretMaterial = true ∨
      f.art63Taint .unlawfulDedicatedEspionageEquipment = true ∨
      f.otherStatutoryConfiscateOrDestroy = true := by
  unfold confiscableOrDestructibleUnderArt63
  cases f.art63Taint .illegalProceedsOrEspionageOwnTool <;>
    cases f.art63Taint .unlawfulStateSecretMaterial <;>
    cases f.art63Taint .unlawfulDedicatedEspionageEquipment <;>
    cases f.otherStatutoryConfiscateOrDestroy <;>
    decide

/-- 反隐藏冲突核心定理（#448 第12项）：
在 `(suspectedCrime, hasUnlawfulFact, caseRelated, confiscableOrDestructibleUnderArt63)` 全状态空间上，
《反间谍法》第62条第1款内部处置 `art62InternalDisposal` 返回 `none` **当且仅当** 四元组恰好取值为
`(false, true, true, false)`（即尚不构成犯罪、有违法事实、与案件有关、但不属于依法应予没收或销毁的财物）。 -/
theorem art62InternalDisposal_gap_iff (f : SeizedPropertyFacts) :
    (art62InternalDisposal.expected f = some .handleUnderCriminalProcedure ↔
      f.suspectedCrime = true) ∧
    (art62InternalDisposal.expected f = some .confiscateOrDestroy ↔
      f.suspectedCrime = false ∧ f.hasUnlawfulFact = true ∧ f.caseRelated = true ∧
      confiscableOrDestructibleUnderArt63 f = true) ∧
    (art62InternalDisposal.expected f = some .unsealReturnAndCompensateIfDamaged ↔
      f.suspectedCrime = false ∧ (f.hasUnlawfulFact = false ∨ f.caseRelated = false)) ∧
    (art62InternalDisposal.expected f = none ↔
      f.suspectedCrime = false ∧
      f.hasUnlawfulFact = true ∧
      f.caseRelated = true ∧
      confiscableOrDestructibleUnderArt63 f = false) := by
  cases hC : f.suspectedCrime <;>
    cases hU : f.hasUnlawfulFact <;>
    cases hR : f.caseRelated <;>
    cases hD : confiscableOrDestructibleUnderArt63 f <;>
    simp [art62InternalDisposal, hC, hU, hR, hD]

/-- 《行政强制法》第28条跨法补充完备性与保守扩展定理（#448 第12项）：
1. 对任意《反间谍法》第62条已有明文结论（`art62InternalDisposal.expected f = some a`）的情形，跨法补充模型严格保持原结论 `some a`；
2. 对落入 `(false, true, true, false)` 缺口的财物，只要具备已作处理决定不再需要扣押、期限届满或其他不再需要情形之一，
   `adminCompulsionArt28Unseal` 即返回 `true` 且 `art62CrossNormDisposal` 确定返回解除并退还财物。 -/
theorem adminCompulsionArt28_fills_non_confiscable_gap (f : SeizedPropertyFacts) :
    (adminCompulsionArt28Unseal.expected f = true ↔
      f.suspectedCrime = false ∧
      confiscableOrDestructibleUnderArt63 f = false ∧
      (f.hasUnlawfulFact = false ∨ f.caseRelated = false ∨
       f.dispositionMadeNoLongerNeeded = true ∨
       f.measurePeriodExpired = true ∨
       f.otherNoLongerNeeded = true)) ∧
    (∀ a : Art62DisposalAction,
      art62InternalDisposal.expected f = some a →
      art62CrossNormDisposal.expected f = some a) ∧
    (art62InternalDisposal.expected f = none →
      (f.dispositionMadeNoLongerNeeded = true ∨
       f.measurePeriodExpired = true ∨
       f.otherNoLongerNeeded = true) →
      art62CrossNormDisposal.expected f = some .unsealReturnAndCompensateIfDamaged) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [adminCompulsionArt28Unseal]
    cases f.suspectedCrime <;>
      cases confiscableOrDestructibleUnderArt63 f <;>
      cases f.hasUnlawfulFact <;>
      cases f.caseRelated <;>
      cases f.dispositionMadeNoLongerNeeded <;>
      cases f.measurePeriodExpired <;>
      cases f.otherNoLongerNeeded <;>
      decide
  · intro a hSome
    simp [art62CrossNormDisposal, hSome]
  · intro hNone hPost
    have ⟨hC, hU, hR, hD⟩ := (art62InternalDisposal_gap_iff f).2.2.2.mp hNone
    have hUnseal : adminCompulsionArt28Unseal.expected f = true := by
      rcases hPost with h | h | h <;>
        simp [adminCompulsionArt28Unseal, hC, hD, hU, hR, h]
    simp [art62CrossNormDisposal, hNone, hUnseal]

/-- 《反间谍法》第62条与《行政强制法》第28条候选解释元数据校验（2023-07-01施行边界）及 `Interpretation.DisagreeOn` 分歧定理（#448 第12项）。 -/
theorem art62_unseal_candidates_disagree :
    (art62UnsealReturnCandidate.expected false).status = .unverified ∧
    (art62UnsealReturnCandidate.expected false).methods = [.literal] ∧
    (art62UnsealReturnCandidate.expected true).methods = [.systematic] ∧
    (art62UnsealReturnCandidate.expected false).basis.activeOn 20230700 = false ∧
    (art62UnsealReturnCandidate.expected false).basis.activeOn 20230701 = true ∧
    (art62UnsealReturnCandidate.expected false).holds
      { suspectedCrime := false
        hasUnlawfulFact := false
        caseRelated := false
        art63Taint := fun _ => false
        otherStatutoryConfiscateOrDestroy := false
        dispositionMadeNoLongerNeeded := false
        measurePeriodExpired := false
        otherNoLongerNeeded := false } ∧
    (∀ b : Bool, ∀ f : SeizedPropertyFacts,
      (art62UnsealReturnCandidate.expected b).applies f ↔ f.suspectedCrime = false) ∧
    Interpretation.DisagreeOn
      (art62UnsealReturnCandidate.expected false).applies
      (art62UnsealReturnCandidate.expected false).holds
      (art62UnsealReturnCandidate.expected true).holds := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [art62UnsealReturnCandidate]; decide
  · intro b f
    rfl
  · let blockingCarWitness : SeizedPropertyFacts := {
      suspectedCrime := false
      hasUnlawfulFact := true
      caseRelated := true
      art63Taint := fun _ => false
      otherStatutoryConfiscateOrDestroy := false
      dispositionMadeNoLongerNeeded := true
      measurePeriodExpired := false
      otherNoLongerNeeded := false }
    refine ⟨blockingCarWitness, ?_, .inr ⟨?_, ?_⟩⟩
    · rfl
    · dsimp only [blockingCarWitness, art62UnsealReturnCandidate]; decide
    · dsimp only [blockingCarWitness, art62UnsealReturnCandidate]; decide

-- 防止全部主法源与关联支持法源（supporting）的法律标识、版别、条号及款项路径发生漂移。
example :
    ([occupationalCrimeNexuses.reading.source] ++ occupationalCrimeNexuses.supporting ++
     [sentenceExecutionAnchorKinds.reading.source] ++ sentenceExecutionAnchorKinds.supporting ++
     [probationMandatoryGroups.reading.source] ++ probationMandatoryGroups.supporting ++
     [art37ExemptionBlocksPenalty.reading.source] ++ art37ExemptionBlocksPenalty.supporting ++
     [art72ProbationMode.reading.source] ++ art72ProbationMode.supporting ++
     [art76OriginalPenaltyNonExecution.reading.source] ++ art76OriginalPenaltyNonExecution.supporting ++
     [art37_1OrderApplicable.reading.source] ++ art37_1OrderApplicable.supporting ++
     [art37_1ViolationSanction.reading.source] ++ art37_1ViolationSanction.supporting ++
     [art37_1LiteralStartWindow.reading.source] ++ art37_1LiteralStartWindow.supporting ++
     [art37_1ProbationBridgedWindow.reading.source] ++ art37_1ProbationBridgedWindow.supporting ++
     [art37_1StartAnchorCandidate.reading.source] ++ art37_1StartAnchorCandidate.supporting ++
     [dangerousDrivingProngs.reading.source] ++ dangerousDrivingProngs.supporting ++
     [dangerousDrivingActorRoles.reading.source] ++ dangerousDrivingActorRoles.supporting ++
     [art133_1Conviction.reading.source] ++ art133_1Conviction.supporting ++
     [art133_1Disposition.reading.source] ++ art133_1Disposition.supporting ++
     [singleDetentionValid.reading.source] ++ singleDetentionValid.supporting ++
     [singleFixedTermValid.reading.source] ++ singleFixedTermValid.supporting ++
     [art69DetentionBand.reading.source] ++ art69DetentionBand.supporting ++
     [art69FixedTermDecisionValid.reading.source] ++ art69FixedTermDecisionValid.supporting ++
     [art69LiteralExecutedMonths.reading.source] ++ art69LiteralExecutedMonths.supporting ++
     [art69FloorPatchedMonths.reading.source] ++ art69FloorPatchedMonths.supporting ++
     [art69AbsorptionCandidate.reading.source] ++ art69AbsorptionCandidate.supporting ++
     [aocOffenderCategories.reading.source] ++ aocOffenderCategories.supporting ++
     [aocHeavySentenceKinds.reading.source] ++ aocHeavySentenceKinds.supporting ++
     [lenienceCaseKinds.reading.source] ++ lenienceCaseKinds.supporting ++
     [aocArt2GroupConsistency.reading.source] ++ aocArt2GroupConsistency.supporting ++
     [aocArt36ProvincialReview.reading.source] ++ aocArt36ProvincialReview.supporting ++
     [aocArt37LiteralHearingNotice.reading.source] ++ aocArt37LiteralHearingNotice.supporting ++
     [aocArt37HearingCandidate.reading.source] ++ aocArt37HearingCandidate.supporting ++
     [antiFraudOperatorClasses.reading.source] ++ antiFraudOperatorClasses.supporting ++
     [art25p2MonitoredServices.reading.source] ++ art25p2MonitoredServices.supporting ++
     [art15PaymentDueDiligence.reading.source] ++ art15PaymentDueDiligence.supporting ++
     [art18PaymentAnomalyMonitoring.reading.source] ++ art18PaymentAnomalyMonitoring.supporting ++
     [art25p2LiteralDutyAndBreach.reading.source] ++ art25p2LiteralDutyAndBreach.supporting ++
     [art25p2BroadPaymentBreach.reading.source] ++ art25p2BroadPaymentBreach.supporting ++
     [art43PenaltyBandValid.reading.source] ++ art43PenaltyBandValid.supporting ++
     [art25p2Item4SubjectCandidate.reading.source] ++ art25p2Item4SubjectCandidate.supporting ++
     [art63TaintedPropertyKinds.reading.source] ++ art63TaintedPropertyKinds.supporting ++
     [art62DisposalActions.reading.source] ++ art62DisposalActions.supporting ++
     [adminCompulsionArt28Grounds.reading.source] ++ adminCompulsionArt28Grounds.supporting ++
     [art63MandatoryRecovery.reading.source] ++ art63MandatoryRecovery.supporting ++
     [art62InternalDisposal.reading.source] ++ art62InternalDisposal.supporting ++
     [adminCompulsionArt28Unseal.reading.source] ++ adminCompulsionArt28Unseal.supporting ++
     [art62CrossNormDisposal.reading.source] ++ art62CrossNormDisposal.supporting ++
     [art62UnsealReturnCandidate.reading.source] ++ art62UnsealReturnCandidate.supporting).map
      (fun s => (s.provision.law, s.provision.edition, s.provision.article, s.provision.paragraph)) =
    [(.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 76, "1"),
     (.registered "cn_08_001", "2024-03-01", 72, "1"),
     (.registered "cn_08_001", "2024-03-01", 37, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 72, "1"),
     (.registered "cn_08_001", "2024-03-01", 72, "1.1"),
     (.registered "cn_08_001", "2024-03-01", 72, "1.2"),
     (.registered "cn_08_001", "2024-03-01", 72, "1.3"),
     (.registered "cn_08_001", "2024-03-01", 72, "1.4"),
     (.registered "cn_08_001", "2024-03-01", 72, "2"),
     (.registered "cn_08_001", "2024-03-01", 72, "3"),
     (.registered "cn_08_001", "2024-03-01", 76, "1"),
     (.registered "cn_08_001", "2024-03-01", 72, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "3"),
     (.registered "cn_08_001", "2024-03-01", 37, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 313, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 76, "1"),
     (.registered "cn_08_001", "2024-03-01", 76, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 72, "2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 37 1, "1"),
     (.registered "cn_08_001", "2024-03-01", 76, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.3"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.4"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.3"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1.4"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "2"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "3"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "1"),
     (.registered "cn_08_001", "2024-03-01", .inserted 133 1, "2"),
     (.registered "cn_08_001", "2024-03-01", 42, "1"),
     (.registered "cn_08_001", "2024-03-01", 45, "1"),
     (.registered "cn_08_001", "2024-03-01", 69, "1"),
     (.registered "cn_08_001", "2024-03-01", 42, "1"),
     (.registered "cn_08_001", "2024-03-01", 69, "1"),
     (.registered "cn_08_001", "2024-03-01", 45, "1"),
     (.registered "cn_08_001", "2024-03-01", 69, "2"),
     (.registered "cn_08_001", "2024-03-01", 69, "1"),
     (.registered "cn_08_001", "2024-03-01", 45, "1"),
     (.registered "cn_08_001", "2024-03-01", 69, "1"),
     (.registered "cn_08_001", "2024-03-01", 69, "2"),
     (.registered "cn_08_001", "2024-03-01", 69, "2"),
     (.registered "cn_08_001", "2024-03-01", 69, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "1"),
     (.registered "cn_08_003", "2021-12-24", 2, "1"),
     (.registered "cn_08_003", "2021-12-24", 2, "2"),
     (.registered "cn_08_003", "2021-12-24", 37, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "1"),
     (.registered "cn_08_003", "2021-12-24", 37, "1"),
     (.registered "cn_08_003", "2021-12-24", 2, "2"),
     (.registered "cn_08_003", "2021-12-24", 2, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "2"),
     (.registered "cn_08_003", "2021-12-24", 2, "2"),
     (.registered "cn_08_003", "2021-12-24", 37, "1"),
     (.registered "cn_08_003", "2021-12-24", 2, "2"),
     (.registered "cn_08_003", "2021-12-24", 36, "1"),
     (.registered "cn_08_003", "2021-12-24", 37, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "1"),
     (.registered "cn_08_003", "2021-12-24", 36, "2"),
     (.registered "cn_08_003", "2021-12-24", 2, "2"),
     (.registered "cn_08_004", "2022-12-01", 6, "5"),
     (.registered "cn_08_004", "2022-12-01", 25, "2"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.1"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.2"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.3"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.4"),
     (.registered "cn_08_004", "2022-12-01", 15, "1"),
     (.registered "cn_08_004", "2022-12-01", 6, "5"),
     (.registered "cn_08_004", "2022-12-01", 18, "1"),
     (.registered "cn_08_004", "2022-12-01", 18, "3"),
     (.registered "cn_08_004", "2022-12-01", 15, "1"),
     (.registered "cn_08_004", "2022-12-01", 25, "2"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.1"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.2"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.3"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.4"),
     (.registered "cn_08_004", "2022-12-01", 6, "5"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.4"),
     (.registered "cn_08_004", "2022-12-01", 25, "2"),
     (.registered "cn_08_004", "2022-12-01", 6, "5"),
     (.registered "cn_08_004", "2022-12-01", 43, "1"),
     (.registered "cn_08_004", "2022-12-01", 25, "2"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.4"),
     (.registered "cn_08_004", "2022-12-01", 25, "2.4"),
     (.registered "cn_08_004", "2022-12-01", 25, "2"),
     (.registered "cn_08_004", "2022-12-01", 6, "5"),
     (.registered "cn_08_004", "2022-12-01", 18, "1"),
     (.registered "cn_08_004", "2022-12-01", 43, "1"),
     (.registered "cn_08_002", "2023-07-01", 63, "1"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.1"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.2"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.3"),
     (.registered "cn_08_002", "2023-07-01", 62, "1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.2"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.3"),
     (.registered "cn_04_057", "2012-01-01", 28, "1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.2"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.3"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.4"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.5"),
     (.registered "cn_08_002", "2023-07-01", 63, "1"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.1"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.2"),
     (.registered "cn_08_002", "2023-07-01", 63, "1.3"),
     (.registered "cn_08_002", "2023-07-01", 62, "1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.2"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.3"),
     (.registered "cn_08_002", "2023-07-01", 63, "1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.2"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.3"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.4"),
     (.registered "cn_04_057", "2012-01-01", 28, "1.5"),
     (.registered "cn_04_057", "2012-01-01", 28, "2"),
     (.registered "cn_04_057", "2012-01-01", 28, "1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.3"),
     (.registered "cn_08_002", "2023-07-01", 62, "1.2"),
     (.registered "cn_08_002", "2023-07-01", 63, "1"),
     (.registered "cn_04_057", "2012-01-01", 28, "1"),
     (.registered "cn_04_057", "2012-01-01", 28, "2")] := by decide

end CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
