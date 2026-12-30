import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》贪污罪、挪用公款罪与公务礼物不交公转致（第93、382、383、384、394条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，与仓库固定语料镜像逐字一致）。

配套司法解释与批复（逐字核对官方公布与仓库司法解释镜像文本）：
1. 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》
   （2016-04-18 施行，待登记标识 `fashi_2016_9`）第1至6条、第18条、第19条；
2. 《最高人民检察院关于贪污养老、医疗等社会保险基金能否适用〈最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释〉第一条第二款第一项规定的批复》
   （高检发释字〔2017〕1号，2017-07-26，待登记标识 `gaojianfashizi_2017_1`）全文两段；
3. 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）》
   （2026-05-01 施行，待登记标识 `fashi_2026_graft_ii`）第9条、第10条、第21至24条。

阅读与核验导航：
1. **第93条、第382条与第394条贪污主体谱系及公务礼物不交公转致**：完整覆盖国家机关从事公务人员与三类准国家工作人员（第93条四类）、受国有单位委托管理经营国有财产人员（第382条第2款，严格限定客体为国有财物）、内外勾结伙同贪污共犯（第382条第3款），以及国家工作人员在国内公务活动或对外交往中接受礼物应当交公而不交公且达“数额较大”（3万元）转依第382、383条定罪处罚的边界；
2. **第383条第1、2、4款与《法释〔2016〕9号》第1至4条、第19条及《高检发释字〔2017〕1号》阶梯量刑与终身监禁锁**：核验未经处理多次贪污累计计额、三档基础数额（3万／20万／300万元）与六类加重情节折半／三分之一降格门槛（1万／10万／150万元，含养老、医疗、工伤、失业、生育五类社会保险基金归入“特定款物”）、各档并处罚金法定区间（10万至50万元、20万元至犯罪数额2倍、50万元至犯罪数额2倍），并严格证成“终身监禁”充要门禁（须符合死刑适用条件、判处死刑缓期二年执行且在死缓裁判中同时决定，直接判处无期徒刑一律排除；死缓二年期满减为无期徒刑后永久不得减刑、假释）；
3. **第383条第3款与《贪污贿赂解释（二）》第21至23条及《法释〔2016〕9号》第18条从宽与追缴体系**：覆盖监察机关已掌握数额未达3万元时主动如实供述绝大部分未掌握罪行“以自首论”（第21条）、三类“积极退赃”认定及亲友经要求或同意自愿代退等视（第22条）、提起公诉前认罪悔罪退赃在第一档（可从轻、减轻或免除）与第二、三档（仅可从轻）之间的法定分流，以及原物、转化物份额收益、第三人代持追缴与善意取得阻断后追缴等值财产的四分流规则（第23条）；
4. **第384条挪用公款罪与《法释〔2016〕9号》第5至6条、《贪污贿赂解释（二）》第9至10条**：核验进行非法活动（3万入罪／100万或特定款物50万或不退还50万情节严重／300万数额巨大）与进行营利活动、超过三个月未还（5万入罪／200万或特定款物100万或不退还100万情节严重／500万数额巨大）三通道双轨数额标准、第384条第2款七类特定款物从重处罚及与贪污罪特定款物外延差异、虚构付款事由或应收账款不入账逃避监管供其他单位使用视为“以个人名义”（第9条），以及因客观原因在提起公诉前不能退还认定“挪用公款数额巨大不退还”（十年以上或无期徒刑）与办案机关依职权在提起公诉前追回公款阻断升入该档（第10条）的精确对偶。

模型边界：金额统一以整数“分”（`Nat`，`1 元 = 100 分`）精确运算，日期统一以八位整数（`YYYYMMDD`）表示，零浮点运算与零截断除法。未查明事实在强克林三值逻辑下保持 `.undetermined`（无法排除潜在更高刑档时量刑档位返回 `none`）。共同犯罪主从犯具体证据权重、总则第67条一般自首及第68条立功的裁量幅度、跨新旧司法解释案件依第12条从旧兼从轻确定的适用基准日由外部规范与个案证据另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.GraftAndPublicFunds

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证充要引理，供复合法定要件证明化简"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取否定充要引理，供全项否定排除证明化简"]
private theorem or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 公历整月数落入给定上下限闭区间（依《刑法》第99条“以上、以下、以内，包括本数”）的通用核对模型。 -/
@[legal_model] def withinMonthBounds : LegalModel ((Nat × Nat) → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
        "本法所称以上、以下、以内，包括本数。"
     methods := [.literal]
     conclusion := "法定自由刑整月数幅度按第99条包含上下限本数。"
     scopeNote := "供第383条、第384条各档定期自由刑整月数边界统一校验。"
     assumptions := ["自由刑按公历整月比较上下限，1年=12个月。"] },
   fun bounds months => decide (bounds.1 ≤ months ∧ months ≤ bounds.2)⟩

/-! ## 一、第93条、第382条与第394条：国家工作人员四类范畴、贪污罪三类主体通道与公务礼物不交公转致 -/

/-- 《刑法》第93条第1款与第2款界定的四类国家工作人员（含以国家工作人员论人员）法定范畴。 -/
@[legal_model, legal_non_action] inductive Art93StateFunctionaryCategory where
  | stateOrganPublicService
  | stateUnitPublicService
  | stateSecondedPublicService
  | otherLawBasedPublicService
  deriving DecidableEq, Repr

@[legal_model] def art93StateFunctionaryCategories :
    LegalModel (List Art93StateFunctionaryCategory) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 93 "1"
        "本法所称国家工作人员，是指国家机关中从事公务的人员。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 93 "2"
        "国有公司、企业、事业单位、人民团体中从事公务的人员和国家机关、国有公司、企业、事业单位委派到非国有公司、企业、事业单位、社会团体从事公务的人员，以及其他依照法律从事公务的人员，以国家工作人员论。",
        .relatedProvision, "第93条第2款三类以国家工作人员论的从事公务人员。"⟩]
     methods := [.literal, .systematic]
     conclusion := "刑法上的国家工作人员由国家机关从事公务人员、国有单位从事公务人员、国家机关或国有单位委派到非国有单位从事公务人员、其他依照法律从事公务人员四类组成。"
     scopeNote := "均以‘从事公务’为核心实质特征；单纯从事劳务、技术服务而不具有公务职权者不属本条范畴。" },
   [.stateOrganPublicService,
    .stateUnitPublicService,
    .stateSecondedPublicService,
    .otherLawBasedPublicService]⟩

@[legal_model] def art93StateFunctionaryCategoryTerms :
    LegalModel.EnumerationMapping art93StateFunctionaryCategories :=
  { entries := [
      ("国家机关中从事公务的人员", [.stateOrganPublicService]),
      ("人民团体中从事公务的人员", [.stateUnitPublicService]),
      ("委派到非国有公司、企业", [.stateSecondedPublicService]),
      ("其他依照法律从事公务的人员", [.otherLawBasedPublicService])] }

/-- 第93条主体身份核验事实。 -/
@[legal_model] structure Art93SubjectFacts where
  categoryStatus : Art93StateFunctionaryCategory → FactStatus

/-- 第93条国家工作人员适格性三值判定模型：四类从事公务身份任一成立即具备国家工作人员主体资格。 -/
@[legal_model] def art93QualifiesAsStateFunctionary :
    LegalModel (Art93SubjectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 93 "2"
        "国有公司、企业、事业单位、人民团体中从事公务的人员和国家机关、国有公司、企业、事业单位委派到非国有公司、企业、事业单位、社会团体从事公务的人员，以及其他依照法律从事公务的人员，以国家工作人员论。"
     supporting := [
       ⟨art93StateFunctionaryCategories.reading.source, .relatedProvision,
        "第93条第1款国家机关从事公务人员原本定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款国家机关公务人员与第2款三类准国家工作人员在刑法主体资格上完全等置，四类任一确证即属国家工作人员。"
     scopeNote := "仅判定第93条意义上的国家工作人员身份；第382条第2款受委托管理、经营国有财产人员并非第93条国家工作人员，由第382条专项条款单独规制。"
     externalFacts := ["行为人实际任职机构性质、委派来源及是否依法从事公务。"] },
   fun f =>
     (f.categoryStatus .stateOrganPublicService).or
       ((f.categoryStatus .stateUnitPublicService).or
         ((f.categoryStatus .stateSecondedPublicService).or
           (f.categoryStatus .otherLawBasedPublicService)))⟩

/-- 第382条第1至3款规定的三类贪污罪责任主体通道。 -/
@[legal_model, legal_non_action] inductive Art382GraftSubjectRoute where
  | stateFunctionaryPublicProperty
  | entrustedStatePropertyManager
  | colludingAccomplice
  deriving DecidableEq, Repr

@[legal_model] def art382GraftSubjectRoutes : LegalModel (List Art382GraftSubjectRoute) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "1"
        "国家工作人员利用职务上的便利，侵吞、窃取、骗取或者以其他手段非法占有公共财物的，是贪污罪。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "2"
        "受国家机关、国有公司、企业、事业单位、人民团体委托管理、经营国有财产的人员，利用职务上的便利，侵吞、窃取、骗取或者以其他手段非法占有国有财物的，以贪污论。",
        .relatedProvision, "第382条第2款受委托管理、经营国有财产人员以贪污论。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "3"
        "与前两款所列人员勾结，伙同贪污的，以共犯论处。",
        .relatedProvision, "第382条第3款内外勾结伙同贪污共犯。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污罪责任主体涵盖第1款国家工作人员（客体为公共财物）、第2款受委托管理经营国有财产人员（客体限于国有财物）及第3款与前两款人员勾结伙同贪污的共犯。"
     scopeNote := "混合利用国家工作人员与非国家工作人员各自职务便利的共同犯罪定性，另依《法释〔2000〕15号》第3条主犯性质规则衔接。" },
   [.stateFunctionaryPublicProperty,
    .entrustedStatePropertyManager,
    .colludingAccomplice]⟩

@[legal_model] def art382GraftSubjectRouteTerms :
    LegalModel.EnumerationMapping art382GraftSubjectRoutes :=
  { entries := [
      ("国家工作人员", [.stateFunctionaryPublicProperty]),
      ("受国家机关、国有公司、企业、事业单位、人民团体委托管理、经营国有财产的人员",
       [.entrustedStatePropertyManager]),
      ("与前两款所列人员勾结", [.colludingAccomplice])] }

/-- 第382条第1、2款明列的四类非法占有手段。 -/
@[legal_model, legal_non_action] inductive Art382AppropriationMeans where
  | embezzle
  | steal
  | defraud
  | otherMeans
  deriving DecidableEq, Repr

@[legal_model] def art382AppropriationMeansList : LegalModel (List Art382AppropriationMeans) :=
  ⟨{ source := art382GraftSubjectRoutes.reading.source
     methods := [.literal]
     conclusion := "贪污罪客观取财手段包括侵吞、窃取、骗取或者其他利用职务便利非法占有财物的手段。"
     scopeNote := "四种手段均须以‘利用职务上的便利’为前提；未利用职务便利而单纯秘密窃取或虚构事实骗取公共财物的，分属盗窃罪或诈骗罪。" },
   [.embezzle, .steal, .defraud, .otherMeans]⟩

@[legal_model] def art382AppropriationMeansTerms :
    LegalModel.EnumerationMapping art382AppropriationMeansList :=
  { entries := [
      ("侵吞", [.embezzle]),
      ("窃取", [.steal]),
      ("骗取", [.defraud]),
      ("其他手段", [.otherMeans])] }

/-- 第382条贪污罪主体与行为要件核验事实。
注：国有财物属于公共财物的核心组成部分（刑法第91条），故 `appropriatedStateProperty = .established`
自然满足第1款公共财物客体；反之，非国有之其他公共财物（`appropriatedNonStatePublicProperty`）
仅满足第1款国家工作人员贪污客体，不满足第2款受委托人员“非法占有国有财物”的特定客体限制。 -/
@[legal_model] structure Art382ConductFacts where
  art93Subject : Art93SubjectFacts
  isEntrustedStatePropertyManager : FactStatus
  usedOfficeConvenience : FactStatus
  meansStatus : Art382AppropriationMeans → FactStatus
  appropriatedStateProperty : FactStatus
  appropriatedNonStatePublicProperty : FactStatus
  colludedJointGraftWithPara1Or2Personnel : FactStatus

/-- 核验四类法定贪污手段是否至少成立其一。 -/
@[legal_model] def art382AnyMeansEstablished (f : Art382ConductFacts) : FactStatus :=
  (f.meansStatus .embezzle).or
    ((f.meansStatus .steal).or
      ((f.meansStatus .defraud).or
        (f.meansStatus .otherMeans)))

/-- 第382条第1至3款贪污罪行为定性与主体通道归属模型（数额与情节起刑门槛由第383条模型衔接核定）。 -/
@[legal_model] def art382GraftLiability :
    LegalModel (Art382ConductFacts → FactStatus × Option Art382GraftSubjectRoute) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "2"
        "受国家机关、国有公司、企业、事业单位、人民团体委托管理、经营国有财产的人员，利用职务上的便利，侵吞、窃取、骗取或者以其他手段非法占有国有财物的，以贪污论。"
     supporting := [
       ⟨art382GraftSubjectRoutes.reading.source, .relatedProvision,
        "第382条第1款国家工作人员利用职务便利非法占有公共财物。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "3"
        "与前两款所列人员勾结，伙同贪污的，以共犯论处。",
        .relatedProvision, "第382条第3款与前两款人员勾结伙同贪污以共犯论处。"⟩,
       ⟨art93StateFunctionaryCategories.reading.source, .relatedProvision, "第93条第1款国家工作人员定义。"⟩,
       ⟨art93QualifiesAsStateFunctionary.reading.source, .relatedProvision, "第93条第2款以国家工作人员论范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款要求第93条国家工作人员身份、利用职务便利、实施四类手段之一并占有公共财物（含国有或非国有公共财物）；第2款针对受委托管理经营国有财产人员，客体严格限定为国有财物；第3款针对勾结伙同实施贪污行为的共犯。"
     scopeNote := "本函数核验第382条贪污行为定性与主体通道；是否达到追诉标准及具体刑档须结合第383条数额与情节模型综合判定。"
     externalFacts := ["主体身份或受托关系、职务便利利用、取财手段、财物属国有抑或非国有公共财物、共犯勾结事实。"] },
   fun f =>
     let means := art382AnyMeansEstablished f
     let publicProp := f.appropriatedStateProperty.or f.appropriatedNonStatePublicProperty
     let r1 := FactStatus.all [
       art93QualifiesAsStateFunctionary.expected f.art93Subject,
       f.usedOfficeConvenience,
       means,
       publicProp]
     let r2 := FactStatus.all [
       f.isEntrustedStatePropertyManager,
       f.usedOfficeConvenience,
       means,
       f.appropriatedStateProperty]
     let r3 := FactStatus.all [
       f.colludedJointGraftWithPara1Or2Personnel,
       means,
       publicProp]
     if r1 = .established then (.established, some .stateFunctionaryPublicProperty)
     else if r2 = .established then (.established, some .entrustedStatePropertyManager)
     else if r3 = .established then (.established, some .colludingAccomplice)
     else ((r1.or r2).or r3, none)⟩

/-- 第394条明列的两类收受礼物公务场景。 -/
@[legal_model, legal_non_action] inductive Art394GiftContext where
  | domesticPublicService
  | foreignIntercourse
  deriving DecidableEq, Repr

@[legal_model] def art394GiftContexts : LegalModel (List Art394GiftContext) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 394 "1"
        "国家工作人员在国内公务活动或者对外交往中接受礼物，依照国家规定应当交公而不交公，数额较大的，依照本法第三百八十二条、第三百八十三条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "第394条适用场景限定为国内公务活动或者对外交往两类公务情境。"
     scopeNote := "与具体请托事项挂钩、权钱交易性质的收受财物直依第385条受贿罪论处，不属本条公务礼仪接受礼物不交公范畴。" },
   [.domesticPublicService, .foreignIntercourse]⟩

@[legal_model] def art394GiftContextTerms : LegalModel.EnumerationMapping art394GiftContexts :=
  { entries := [
      ("国内公务活动", [.domesticPublicService]),
      ("对外交往", [.foreignIntercourse])] }

/-- 第394条接受礼物不交公案件事实（`giftValueFen` 以整数“分”计）。 -/
@[legal_model] structure Art394GiftFacts where
  art93Subject : Art93SubjectFacts
  contextStatus : Art394GiftContext → FactStatus
  requiredTurnOverByStateRule : FactStatus
  failedToTurnOver : FactStatus
  giftValueFen : Nat

/-- 第394条公务活动／对外交往接受礼物不交公转致贪污罪判定模型：
严格要求第93条国家工作人员主体、两类法定公务交往场景之一、依国家规定应当交公而不交公，
且礼物价值达到贪污罪“数额较大”起点（`3_000_000` 分 = 3万元；注意第394条明文以“数额较大的”为转化门槛，不含1万至3万元情节入罪通道）。 -/
@[legal_model] def art394GiftGraftConversion : LegalModel (Art394GiftFacts → FactStatus) :=
  ⟨{ source := art394GiftContexts.reading.source
     supporting := [
       ⟨art382GraftSubjectRoutes.reading.source, .relatedProvision, "转致第382条以贪污罪定罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1"
        "对犯贪污罪的，根据情节轻重，分别依照下列规定处罚：",
        .relatedProvision, "转致第383条按贪污罪量刑阶梯处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "1"⟩,
        "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .authoritativeInterpretation, "贪污罪‘数额较大’法定起点为三万元（3,000,000分）。"⟩,
       ⟨art93StateFunctionaryCategories.reading.source, .relatedProvision, "国家工作人员主体定义。"⟩,
       ⟨art93QualifiesAsStateFunctionary.reading.source, .relatedProvision, "以国家工作人员论主体范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员在国内公务活动或对外交往中受礼应交公而不交公且达3万元（3,000,000分）以上的，转化为贪污罪定罪处罚；不足3万元不构成本条犯罪。"
     scopeNote := "非国家工作人员（含仅属第382条第2款受委托人员）不构成本条主体；依国家规定无需交公的小额纪念品或未达3万元的不交公行为由党纪政务处分规制。"
     assumptions := ["金额统一按人民币分（1元=100分）核计。"]
     externalFacts := ["国家工作人员身份、受礼活动性质、国家交公规定义务及未交公礼物折合人民币分值。"] },
   fun f =>
     if f.giftValueFen < 3_000_000 then .negated
     else
       FactStatus.all [
         art93QualifiesAsStateFunctionary.expected f.art93Subject,
         (f.contextStatus .domesticPublicService).or (f.contextStatus .foreignIntercourse),
         f.requiredTurnOverByStateRule,
         f.failedToTurnOver]⟩

/-! ### 第一节定理群（第93、382、394条） -/

/-- 第93条国家工作人员四类范畴析取充要刻画与全否定排除定理。 -/
theorem art93QualifiesAsStateFunctionary_iff (f : Art93SubjectFacts) :
    (art93QualifiesAsStateFunctionary.expected f = .established ↔
      f.categoryStatus .stateOrganPublicService = .established ∨
      f.categoryStatus .stateUnitPublicService = .established ∨
      f.categoryStatus .stateSecondedPublicService = .established ∨
      f.categoryStatus .otherLawBasedPublicService = .established) ∧
    (art93QualifiesAsStateFunctionary.expected f = .negated ↔
      f.categoryStatus .stateOrganPublicService = .negated ∧
      f.categoryStatus .stateUnitPublicService = .negated ∧
      f.categoryStatus .stateSecondedPublicService = .negated ∧
      f.categoryStatus .otherLawBasedPublicService = .negated) := by
  simp [art93QualifiesAsStateFunctionary, or_eq_established_iff, or_eq_negated_iff]

/-- 第93条四类公务身份各自独立充分性及未决状态保全定理。 -/
theorem art93_each_category_sufficient_and_undetermined_preserved
    (cat : Art93StateFunctionaryCategory) :
    art93QualifiesAsStateFunctionary.expected
      ⟨fun c => if c = cat then .established else .negated⟩ = .established ∧
    art93QualifiesAsStateFunctionary.expected
      ⟨fun c => if c = cat then .undetermined else .negated⟩ = .undetermined := by
  cases cat <;> decide

/-- 第382条第1至3款三类主体归责通道完整充要刻画定理。 -/
theorem art382GraftLiability_three_routes_iff (f : Art382ConductFacts) :
    (art382GraftLiability.expected f =
        (.established, some .stateFunctionaryPublicProperty) ↔
      art93QualifiesAsStateFunctionary.expected f.art93Subject = .established ∧
      f.usedOfficeConvenience = .established ∧
      art382AnyMeansEstablished f = .established ∧
      (f.appropriatedStateProperty = .established ∨
       f.appropriatedNonStatePublicProperty = .established)) ∧
    (art382GraftLiability.expected f =
        (.established, some .entrustedStatePropertyManager) ↔
      art93QualifiesAsStateFunctionary.expected f.art93Subject ≠ .established ∧
      f.isEntrustedStatePropertyManager = .established ∧
      f.usedOfficeConvenience = .established ∧
      art382AnyMeansEstablished f = .established ∧
      f.appropriatedStateProperty = .established) ∧
    (art382GraftLiability.expected f =
        (.established, some .colludingAccomplice) ↔
      (art93QualifiesAsStateFunctionary.expected f.art93Subject ≠ .established ∨
       f.usedOfficeConvenience ≠ .established) ∧
      (f.isEntrustedStatePropertyManager ≠ .established ∨
       f.usedOfficeConvenience ≠ .established ∨
       f.appropriatedStateProperty ≠ .established) ∧
      f.colludedJointGraftWithPara1Or2Personnel = .established ∧
      art382AnyMeansEstablished f = .established ∧
      (f.appropriatedStateProperty = .established ∨
       f.appropriatedNonStatePublicProperty = .established)) := by
  unfold art382GraftLiability
  dsimp only
  cases h93 : art93QualifiesAsStateFunctionary.expected f.art93Subject <;>
    cases hEnt : f.isEntrustedStatePropertyManager <;>
    cases hOff : f.usedOfficeConvenience <;>
    cases hMeans : art382AnyMeansEstablished f <;>
    cases hState : f.appropriatedStateProperty <;>
    cases hPub : f.appropriatedNonStatePublicProperty <;>
    cases hCol : f.colludedJointGraftWithPara1Or2Personnel <;>
    simp [FactStatus.all, FactStatus.and, FactStatus.or]

/-- 第382条第1款“公共财物”与第2款“国有财物”客体不对称定理：
1. 第93条国家工作人员利用职务便利非法占有非国有之公共财物（如集体或公务管理中的社会公共财物），仍构成第1款贪污罪；
2. 非国家工作人员仅受委托管理、经营国有财产（第2款）时，占有国有财物构成贪污，而占有非国有之其他财物不成立第382条第2款贪污。 -/
theorem art382_public_vs_state_property_object_asymmetry :
    let stateFuncOnly : Art93SubjectFacts :=
      ⟨fun c => if c = .stateOrganPublicService then .established else .negated⟩
    let nonState : Art93SubjectFacts := ⟨fun _ => .negated⟩
    let embezzleOnly : Art382AppropriationMeans → FactStatus :=
      fun m => if m = .embezzle then .established else .negated
    -- 国家工作人员占有非国有公共财物 → 成立第1款贪污
    art382GraftLiability.expected
      ⟨stateFuncOnly, .negated, .established, embezzleOnly, .negated, .established, .negated⟩ =
      (.established, some .stateFunctionaryPublicProperty) ∧
    -- 受委托管理国有财产的非国家工作人员占有国有财物 → 成立第2款以贪污论
    art382GraftLiability.expected
      ⟨nonState, .established, .established, embezzleOnly, .established, .negated, .negated⟩ =
      (.established, some .entrustedStatePropertyManager) ∧
    -- 受委托人员仅涉及非国有财物且无共犯勾结 → 第382条贪污否定
    art382GraftLiability.expected
      ⟨nonState, .established, .established, embezzleOnly, .negated, .established, .negated⟩ =
      (.negated, none) := by
  decide

/-- 第394条公务活动／对外交往受礼不交公转致贪污罪充要刻画定理。 -/
theorem art394GiftGraftConversion_iff (f : Art394GiftFacts) :
    art394GiftGraftConversion.expected f = .established ↔
      3_000_000 ≤ f.giftValueFen ∧
      art93QualifiesAsStateFunctionary.expected f.art93Subject = .established ∧
      (f.contextStatus .domesticPublicService = .established ∨
       f.contextStatus .foreignIntercourse = .established) ∧
      f.requiredTurnOverByStateRule = .established ∧
      f.failedToTurnOver = .established := by
  unfold art394GiftGraftConversion
  dsimp only
  by_cases hlt : f.giftValueFen < 3_000_000
  · have hnot : ¬(3_000_000 ≤ f.giftValueFen) := by omega
    simp [hlt, hnot]
  · have hge : 3_000_000 ≤ f.giftValueFen := by omega
    cases h93 : art93QualifiesAsStateFunctionary.expected f.art93Subject <;>
      cases hDom : f.contextStatus .domesticPublicService <;>
      cases hFor : f.contextStatus .foreignIntercourse <;>
      cases hReq : f.requiredTurnOverByStateRule <;>
      cases hFail : f.failedToTurnOver <;>
      simp [hlt, hge, FactStatus.all, FactStatus.and, FactStatus.or]

/-- 第394条 30,000 元（`3_000_000` 分）±1 分精确分界及非国家工作人员排除定理：
即使全部公务受礼不交公事实确证，`2_999_999` 分（29,999.99元）恒为 `.negated`，`3_000_000` 分（30,000.00元）恒为 `.established`。 -/
theorem art394_fen_boundary_and_subject_exclusion :
    let stateFunc : Art93SubjectFacts :=
      ⟨fun c => if c = .stateOrganPublicService then .established else .negated⟩
    let nonState : Art93SubjectFacts := ⟨fun _ => .negated⟩
    let domCtx : Art394GiftContext → FactStatus :=
      fun ctx => if ctx = .domesticPublicService then .established else .negated
    let forCtx : Art394GiftContext → FactStatus :=
      fun ctx => if ctx = .foreignIntercourse then .established else .negated
    art394GiftGraftConversion.expected
      ⟨stateFunc, domCtx, .established, .established, 2_999_999⟩ = .negated ∧
    art394GiftGraftConversion.expected
      ⟨stateFunc, domCtx, .established, .established, 3_000_000⟩ = .established ∧
    art394GiftGraftConversion.expected
      ⟨stateFunc, forCtx, .established, .established, 3_000_000⟩ = .established ∧
    art394GiftGraftConversion.expected
      ⟨nonState, domCtx, .established, .established, 10_000_000⟩ = .negated ∧
    art394GiftGraftConversion.expected
      ⟨stateFunc, domCtx, .established, .established, 1_500_000⟩ = .negated := by
  decide

/-! ## 二、第383条第1、2、4款、《法释〔2016〕9号》第1至4、19条与《高检发释字〔2017〕1号》：阶梯量刑、社保特定款物、罚金区间与终身监禁锁 -/

/-- 第383条第1款第（一）至（三）项规定的四阶法定刑档位（第3项拆分为一般无期／十年以上档与特别重大损失无期／死刑并处没收财产档）。 -/
@[legal_model, legal_non_action] inductive Art383SentencingTier where
  | tier1UpToThreeYearsAndFine
  | tier2ThreeToTenYearsFineOrConfiscation
  | tier3ATenYearsUpOrLifeFineOrConfiscation
  | tier3BLifeOrDeathAndConfiscation
  deriving DecidableEq, Repr

@[legal_model] def art383SentencingTiers : LegalModel (List Art383SentencingTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1"
        "对犯贪污罪的，根据情节轻重，分别依照下列规定处罚："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.1"
        "（一）贪污数额较大或者有其他较重情节的，处三年以下有期徒刑或者拘役，并处罚金；",
        .relatedProvision, "第383条第1款第1项三年以下或拘役并处罚金。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.2"
        "（二）贪污数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金或者没收财产；",
        .relatedProvision, "第383条第1款第2项三至十年并处罚金或没收财产。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.3"
        "（三）贪污数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；数额特别巨大，并使国家和人民利益遭受特别重大损失的，处无期徒刑或者死刑，并处没收财产。",
        .relatedProvision, "第383条第1款第3项前段十年以上或无期、后段特别重大损失无期或死刑并处没收财产。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污罪按数额与情节轻重递进分设四阶法定刑，其中最高阶（数额特别巨大且使国家和人民利益遭受特别重大损失）排除有期徒刑与选处罚金，专处无期徒刑或死刑并处没收财产。"
     scopeNote := "受贿罪依第386条适用同款四阶法定刑架构（索贿从重另由受贿模块规制）。" },
   [.tier1UpToThreeYearsAndFine,
    .tier2ThreeToTenYearsFineOrConfiscation,
    .tier3ATenYearsUpOrLifeFineOrConfiscation,
    .tier3BLifeOrDeathAndConfiscation]⟩

@[legal_model] def art383SentencingTierTerms :
    LegalModel.EnumerationMapping art383SentencingTiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役，并处罚金", [.tier1UpToThreeYearsAndFine]),
      ("处三年以上十年以下有期徒刑，并处罚金或者没收财产", [.tier2ThreeToTenYearsFineOrConfiscation]),
      ("处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产", [.tier3ATenYearsUpOrLifeFineOrConfiscation]),
      ("处无期徒刑或者死刑，并处没收财产", [.tier3BLifeOrDeathAndConfiscation])] }

/-- 第383条各档定期自由刑可选整月数区间与生命／终身刑配置（`(定期刑月数上下限, 可处无期徒刑, 可处死刑)`）：
`tier3BLifeOrDeathAndConfiscation` 不配置有期徒刑（定期刑返回 `none`），仅允许无期徒刑或死刑。 -/
@[legal_model] def art383CustodialBoundsAndExtremes :
    LegalModel (Art383SentencingTier → Option (Nat × Nat) × Bool × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.3"
        "（三）贪污数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；数额特别巨大，并使国家和人民利益遭受特别重大损失的，处无期徒刑或者死刑，并处没收财产。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.1"
        "（一）贪污数额较大或者有其他较重情节的，处三年以下有期徒刑或者拘役，并处罚金；",
        .relatedProvision, "第一档0至36个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "1.2"
        "（二）贪污数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金或者没收财产；",
        .relatedProvision, "第二档36至120个月。"⟩,
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、十年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一档定期刑为0至36个月（无无期、死刑）；第二档为36至120个月（无无期、死刑）；第三档前段有期徒刑为120至180个月且可处无期徒刑（无死刑）；第三档后段无有期徒刑，仅处无期徒刑或死刑。"
     scopeNote := "第三档前段单罪有期徒刑180个月上限依刑法总则第45条确定；死刑含死刑立即执行与死刑缓期二年执行（总则第48条）。"
     assumptions := ["1年=12个月；单罪有期徒刑上限按15年（180个月）核计。"] },
   fun
   | .tier1UpToThreeYearsAndFine => (some (0, 36), false, false)
   | .tier2ThreeToTenYearsFineOrConfiscation => (some (36, 120), false, false)
   | .tier3ATenYearsUpOrLifeFineOrConfiscation => (some (120, 180), true, false)
   | .tier3BLifeOrDeathAndConfiscation => (none, true, true)⟩

/-- 单次贪污事实记录（用于第383条第2款多次贪污累计计额）。 -/
@[legal_model] structure GraftEpisode where
  amountFen : Nat
  alreadyProcessed : Bool
  deriving DecidableEq, Repr

/-- 第383条第2款“对多次贪污未经处理的，按照累计贪污数额处罚”计算模型：
严格累加 `alreadyProcessed = false`（未经处理）的各笔贪污数额，已依法受过处理的笔数不重复累计入本次追诉总额。 -/
@[legal_model] def art383CumulativeUnprocessedFen : LegalModel (List GraftEpisode → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "2"
        "对多次贪污未经处理的，按照累计贪污数额处罚。"
     methods := [.literal]
     conclusion := "仅对未经处理的各次贪污数额逐笔求和作为量刑数额基准。"
     scopeNote := "此前已受刑事处罚的贪污事实依漏罪并罚或新罪并罚（总则第70、71条）处理，不按本款简单累加。"
     assumptions := ["各笔金额均以人民币整数分（1元=100分）表示。"]
     externalFacts := ["各次贪污事实核定金额及此前是否已经依法处理。"] },
   fun episodes =>
     episodes.foldl (fun acc ep => if ep.alreadyProcessed then acc else acc + ep.amountFen) 0⟩

/-- 《法释〔2016〕9号》第1条第2款明列的六类贪污加重情节（同时复用于第2条第2款“其他严重情节”与第3条第2款“其他特别严重情节”）。 -/
@[legal_model, legal_non_action] inductive GraftAggravatingPlot where
  | item1SpecificReliefOrSocialFunds
  | item2PriorPartyOrAdminDiscipline
  | item3PriorIntentionalCrimeProsecution
  | item4ProceedsUsedForIllegalActivity
  | item5RefusedDisclosureCausingUnrecoverable
  | item6AdverseImpactOrSeriousConsequences
  deriving DecidableEq, Repr

@[legal_model] def graftAggravatingPlots : LegalModel (List GraftAggravatingPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 1, "2"⟩,
        "贪污数额在一万元以上不满三万元，具有下列情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他较重情节”，依法判处三年以下有期徒刑或者拘役，并处罚金："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.1"⟩,
        "（一）贪污救灾、抢险、防汛、优抚、扶贫、移民、救济、防疫、社会捐助等特定款物的；"⟩,
        .relatedProvision, "第1项贪污特定款物。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.2"⟩,
        "（二）曾因贪污、受贿、挪用公款受过党纪、行政处分的；"⟩,
        .relatedProvision, "第2项曾因贪污受贿挪用公款受过党纪、行政处分。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.3"⟩,
        "（三）曾因故意犯罪受过刑事追究的；"⟩,
        .relatedProvision, "第3项曾因故意犯罪受过刑事追究。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.4"⟩,
        "（四）赃款赃物用于非法活动的；"⟩,
        .relatedProvision, "第4项赃款赃物用于非法活动。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.5"⟩,
        "（五）拒不交待赃款赃物去向或者拒不配合追缴工作，致使无法追缴的；"⟩,
        .relatedProvision, "第5项拒不交待去向或拒不配合追缴致无法追缴。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "2.6"⟩,
        "（六）造成恶劣影响或者其他严重后果的。"⟩,
        .relatedProvision, "第6项造成恶劣影响或者其他严重后果。"⟩]
     methods := [.literal, .systematic]
     conclusion := "六类特定情节在1万至3万元区间触发‘其他较重情节’入第一档，在10万至20万元区间触发‘其他严重情节’升第二档，在150万至300万元区间触发‘其他特别严重情节’升第三档。"
     scopeNote := "受贿罪的特殊情节由《法释〔2016〕9号》第1条第3款（第2至6项加多次索贿等三项）另行规定，不直接适用第1项特定款物条款。" },
   [.item1SpecificReliefOrSocialFunds,
    .item2PriorPartyOrAdminDiscipline,
    .item3PriorIntentionalCrimeProsecution,
    .item4ProceedsUsedForIllegalActivity,
    .item5RefusedDisclosureCausingUnrecoverable,
    .item6AdverseImpactOrSeriousConsequences]⟩

@[legal_model] def graftAggravatingPlotTerms :
    LegalModel.EnumerationMapping graftAggravatingPlots :=
  { entries := [
      ("贪污救灾、抢险、防汛、优抚、扶贫、移民、救济、防疫、社会捐助等特定款物的",
       [.item1SpecificReliefOrSocialFunds]),
      ("曾因贪污、受贿、挪用公款受过党纪、行政处分的", [.item2PriorPartyOrAdminDiscipline]),
      ("曾因故意犯罪受过刑事追究的", [.item3PriorIntentionalCrimeProsecution]),
      ("赃款赃物用于非法活动的", [.item4ProceedsUsedForIllegalActivity]),
      ("拒不交待赃款赃物去向或者拒不配合追缴工作，致使无法追缴的",
       [.item5RefusedDisclosureCausingUnrecoverable]),
      ("造成恶劣影响或者其他严重后果的", [.item6AdverseImpactOrSeriousConsequences])] }

/-- 《法释〔2016〕9号》第1条第2款第1项明文列举的九类贪污罪特定款物。 -/
@[legal_model, legal_non_action] inductive GraftSpecificFundKind where
  | disasterRelief
  | emergencyRescue
  | floodControl
  | specialCare
  | povertyAlleviation
  | resettlement
  | generalRelief
  | epidemicPrevention
  | socialDonation
  deriving DecidableEq, Repr

@[legal_model] def graftSpecificFundKinds : LegalModel (List GraftSpecificFundKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 1, "2.1"⟩,
        "（一）贪污救灾、抢险、防汛、优抚、扶贫、移民、救济、防疫、社会捐助等特定款物的；"⟩
     methods := [.literal]
     conclusion := "贪污罪特定款物在传统七类救灾救济款物之外，明文增列‘防疫’与‘社会捐助’，并以‘等特定款物’保留经权威解释认定的民生专项基金接口。"
     scopeNote := "相较《刑法》第384条第2款挪用公款罪封闭列举的七类特定款物，贪污罪特定款物外延更宽。" },
   [.disasterRelief, .emergencyRescue, .floodControl, .specialCare,
    .povertyAlleviation, .resettlement, .generalRelief, .epidemicPrevention, .socialDonation]⟩

@[legal_model] def graftSpecificFundKindTerms :
    LegalModel.EnumerationMapping graftSpecificFundKinds :=
  { entries := [
      ("救灾", [.disasterRelief]),
      ("抢险", [.emergencyRescue]),
      ("防汛", [.floodControl]),
      ("优抚", [.specialCare]),
      ("扶贫", [.povertyAlleviation]),
      ("移民", [.resettlement]),
      ("救济", [.generalRelief]),
      ("防疫", [.epidemicPrevention]),
      ("社会捐助", [.socialDonation])] }

/-- 《高检发释字〔2017〕1号》明文认定属于《法释〔2016〕9号》第1条第2款第1项“特定款物”的五类社会保险基金。 -/
@[legal_model, legal_non_action] inductive Spp2017SocialInsuranceFundKind where
  | pensionInsuranceFund
  | medicalInsuranceFund
  | workInjuryInsuranceFund
  | unemploymentInsuranceFund
  | maternityInsuranceFund
  deriving DecidableEq, Repr

@[legal_model] def spp2017SocialInsuranceFundKinds :
    LegalModel (List Spp2017SocialInsuranceFundKind) :=
  ⟨{ source := ⟨⟨.pending "gaojianfashizi_2017_1"
        "最高人民检察院关于贪污养老、医疗等社会保险基金能否适用《最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的批复",
        "2017-07-26", .body, "1"⟩,
        "养老、医疗、工伤、失业、生育等社会保险基金可以认定为《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的“特定款物”。"⟩
     supporting := [
       ⟨⟨⟨.pending "gaojianfashizi_2017_1"
          "最高人民检察院关于贪污养老、医疗等社会保险基金能否适用《最高人民法院最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》第一条第二款第一项规定的批复",
          "2017-07-26", .body, "2"⟩,
        "根据刑法和有关司法解释规定，贪污罪和挪用公款罪中的“特定款物”的范围有所不同，实践中应注意区分，依法适用。"⟩,
        .authoritativeInterpretation, "明确贪污罪与挪用公款罪中‘特定款物’范围不同，不得直接混同套用。"⟩,
       ⟨graftSpecificFundKinds.reading.source, .relatedProvision,
        "《法释〔2016〕9号》第1条第2款第1项‘特定款物’母条。"⟩]
     methods := [.literal, .systematic]
     conclusion := "养老、医疗、工伤、失业、生育五类社会保险基金在贪污罪中均属《法释〔2016〕9号》第1条第2款第1项之‘特定款物’。"
     scopeNote := "本批复仅适用于贪污罪定罪量刑标准（1万／10万／150万元门槛）；挪用公款罪特定款物范围须严格按第384条第2款及《高检发释字〔2003〕1号》区分适用。" },
   [.pensionInsuranceFund,
    .medicalInsuranceFund,
    .workInjuryInsuranceFund,
    .unemploymentInsuranceFund,
    .maternityInsuranceFund]⟩

@[legal_model] def spp2017SocialInsuranceFundKindTerms :
    LegalModel.EnumerationMapping spp2017SocialInsuranceFundKinds :=
  { entries := [
      ("养老", [.pensionInsuranceFund]),
      ("医疗", [.medicalInsuranceFund]),
      ("工伤", [.workInjuryInsuranceFund]),
      ("失业", [.unemploymentInsuranceFund]),
      ("生育", [.maternityInsuranceFund])] }

/-- 依《高检发释字〔2017〕1号》将五类社会保险基金映射为《法释〔2016〕9号》第1条第2款第1项贪污特定款物情节。 -/
@[legal_model] def spp2017QualifiesAsGraftItem1Plot :
    LegalModel (Spp2017SocialInsuranceFundKind → GraftAggravatingPlot) :=
  ⟨{ source := spp2017SocialInsuranceFundKinds.reading.source
     supporting := [
       ⟨graftSpecificFundKinds.reading.source, .relatedProvision,
        "对应《法释〔2016〕9号》第1条第2款第1项特定款物情节。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污五类社会保险基金之任一类，均触发贪污特定款物加重情节（入罪门槛降至1万元，升档门槛分别降至10万元与150万元）。"
     scopeNote := "仅确立贪污罪第1项情节归属；具体刑档须结合涉案金额区间核定。" },
   fun _ => .item1SpecificReliefOrSocialFunds⟩

/-- 第383条第1款及《法释〔2016〕9号》第1至3条量刑核定输入事实。 -/
@[legal_model] structure Art383GraftSentencingFacts where
  graftLiabilityConstituted : FactStatus
  amountFen : Nat
  specificFundStatus : GraftSpecificFundKind → FactStatus
  socialInsuranceFundStatus : Spp2017SocialInsuranceFundKind → FactStatus
  otherPlotStatus : GraftAggravatingPlot → FactStatus
  especiallyMajorLossToStateAndPeople : FactStatus

/-- 综合九类明列特定款物、五类社保基金与第1条第2款全六项情形，核定贪污加重情节三值状态。 -/
@[legal_model] def art383AggravatingPlotStatus (f : Art383GraftSentencingFacts) : FactStatus :=
  let nineSpecific :=
    (f.specificFundStatus .disasterRelief).or
      ((f.specificFundStatus .emergencyRescue).or
        ((f.specificFundStatus .floodControl).or
          ((f.specificFundStatus .specialCare).or
            ((f.specificFundStatus .povertyAlleviation).or
              ((f.specificFundStatus .resettlement).or
                ((f.specificFundStatus .generalRelief).or
                  ((f.specificFundStatus .epidemicPrevention).or
                    (f.specificFundStatus .socialDonation))))))))
  let fiveSocialIns :=
    (match spp2017QualifiesAsGraftItem1Plot.expected .pensionInsuranceFund with
     | .item1SpecificReliefOrSocialFunds => f.socialInsuranceFundStatus .pensionInsuranceFund
     | _ => .negated).or
    ((match spp2017QualifiesAsGraftItem1Plot.expected .medicalInsuranceFund with
      | .item1SpecificReliefOrSocialFunds => f.socialInsuranceFundStatus .medicalInsuranceFund
      | _ => .negated).or
     ((match spp2017QualifiesAsGraftItem1Plot.expected .workInjuryInsuranceFund with
       | .item1SpecificReliefOrSocialFunds => f.socialInsuranceFundStatus .workInjuryInsuranceFund
       | _ => .negated).or
      ((match spp2017QualifiesAsGraftItem1Plot.expected .unemploymentInsuranceFund with
        | .item1SpecificReliefOrSocialFunds => f.socialInsuranceFundStatus .unemploymentInsuranceFund
        | _ => .negated).or
       (match spp2017QualifiesAsGraftItem1Plot.expected .maternityInsuranceFund with
        | .item1SpecificReliefOrSocialFunds => f.socialInsuranceFundStatus .maternityInsuranceFund
        | _ => .negated))))
  let item1 :=
    (f.otherPlotStatus .item1SpecificReliefOrSocialFunds).or (nineSpecific.or fiveSocialIns)
  item1.or
    ((f.otherPlotStatus .item2PriorPartyOrAdminDiscipline).or
      ((f.otherPlotStatus .item3PriorIntentionalCrimeProsecution).or
        ((f.otherPlotStatus .item4ProceedsUsedForIllegalActivity).or
          ((f.otherPlotStatus .item5RefusedDisclosureCausingUnrecoverable).or
            (f.otherPlotStatus .item6AdverseImpactOrSeriousConsequences)))))

/-- 第383条第1款联读《法释〔2016〕9号》第1至4条与《高检发释字〔2017〕1号》的四阶定罪量刑模型：
- `< 1_000_000` 分（不满1万元）：`(.negated, none)`；
- `1_000_000 ≤ fen < 3_000_000`（1万至3万元）：具备六类情节之一入第一档，无情节不构成犯罪；
- `3_000_000 ≤ fen < 10_000_000`（3万至10万元）：确定入第一档（无需依赖加重情节）；
- `10_000_000 ≤ fen < 20_000_000`（10万至20万元）：无情节留第一档，有情节升第二档（情节未决时定罪确证、刑档 `none`）；
- `20_000_000 ≤ fen < 150_000_000`（20万至150万元）：确定入第二档；
- `150_000_000 ≤ fen < 300_000_000`（150万至300万元）：无情节留第二档，有情节升第三档前段 `tier3A`（因未达300万元“数额特别巨大”，严格不适用第三档后段死刑／死缓档）；
- `300_000_000 ≤ fen`（300万元以上，“数额特别巨大”）：按是否“使国家和人民利益遭受特别重大损失”在 `tier3A`（十年以上或无期）与 `tier3B`（无期或死刑并处没收财产）之间分流。 -/
@[legal_model] def art383GraftSentencing :
    LegalModel (Art383GraftSentencingFacts → FactStatus × Option Art383SentencingTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 1, "1"⟩,
        "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩
     supporting := [
       ⟨graftAggravatingPlots.reading.source, .authoritativeInterpretation,
        "1万元以上不满3万元具有六项情节之一认定‘其他较重情节’。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 2, "1"⟩,
        "贪污或者受贿数额在二十万元以上不满三百万元的，应当认定为刑法第三百八十三条第一款规定的“数额巨大”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "20万元以上不满300万元认定‘数额巨大’。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 2, "2"⟩,
        "贪污数额在十万元以上不满二十万元，具有本解释第一条第二款规定的情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他严重情节”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "10万元以上不满20万元具有六项情节之一认定‘其他严重情节’。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 3, "1"⟩,
        "贪污或者受贿数额在三百万元以上的，应当认定为刑法第三百八十三条第一款规定的“数额特别巨大”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "300万元以上认定‘数额特别巨大’。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 3, "2"⟩,
        "贪污数额在一百五十万元以上不满三百万元，具有本解释第一条第二款规定的情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他特别严重情节”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "150万元以上不满300万元具有六项情节之一认定‘其他特别严重情节’（结合刑法第383条第1款第3项后段及第4条第1款，死刑以‘数额特别巨大’300万元以上且造成特别重大损失为必要前提）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "1"⟩,
        "贪污、受贿数额特别巨大，犯罪情节特别严重、社会影响特别恶劣、给国家和人民利益造成特别重大损失的，可以判处死刑。"⟩,
        .authoritativeInterpretation, "死刑适用须满足‘数额特别巨大’（300万元以上）及特别重大损失前提。"⟩,
       ⟨spp2017SocialInsuranceFundKinds.reading.source, .authoritativeInterpretation,
        "五类社会保险基金适用第1条第2款第1项特定款物规定。"⟩,
       ⟨art383SentencingTiers.reading.source, .relatedProvision, "刑法第383条第1款统领句。"⟩,
       ⟨art383CustodialBoundsAndExtremes.reading.source, .relatedProvision, "刑法第383条第1款第3项前段与后段区分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以3万／20万／300万元为纯数额三阶基准，以1万／10万／150万元配六项加重情节为降格入罪及升档基准，且仅在300万元以上‘数额特别巨大’并使国家和人民利益遭受特别重大损失时进入无期／死刑并处没收财产最高阶。"
     scopeNote := "第382条或第394条主体行为前提未确立（graftLiabilityConstituted ≠ .established）或金额低于1万元时，依法不进入量刑选档。"
     assumptions := ["金额以人民币整数分（1元=100分）计。"]
     externalFacts := ["贪污主体行为成立状态、累计未经处理涉案金额（分）、六类加重情节（含特定款物与社保基金）及是否造成国家和人民利益特别重大损失。"] },
   fun f =>
     if f.amountFen < 1_000_000 then (.negated, none)
     else
       match f.graftLiabilityConstituted with
       | .negated => (.negated, none)
       | .undetermined =>
         if f.amountFen < 3_000_000 ∧ art383AggravatingPlotStatus f = .negated then
           (.negated, none)
         else
           (.undetermined, none)
       | .established =>
         let plot := art383AggravatingPlotStatus f
         if f.amountFen < 3_000_000 then
           match plot with
           | .established => (.established, some .tier1UpToThreeYearsAndFine)
           | .negated => (.negated, none)
           | .undetermined => (.undetermined, none)
         else if f.amountFen < 10_000_000 then
           (.established, some .tier1UpToThreeYearsAndFine)
         else if f.amountFen < 20_000_000 then
           match plot with
           | .established => (.established, some .tier2ThreeToTenYearsFineOrConfiscation)
           | .negated => (.established, some .tier1UpToThreeYearsAndFine)
           | .undetermined => (.established, none)
         else if f.amountFen < 150_000_000 then
           (.established, some .tier2ThreeToTenYearsFineOrConfiscation)
         else if f.amountFen < 300_000_000 then
           match plot with
           | .established => (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation)
           | .negated => (.established, some .tier2ThreeToTenYearsFineOrConfiscation)
           | .undetermined => (.established, none)
         else
           match f.especiallyMajorLossToStateAndPeople with
           | .established => (.established, some .tier3BLifeOrDeathAndConfiscation)
           | .negated => (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation)
           | .undetermined => (.established, none)⟩

/-- 《法释〔2016〕9号》第19条第1款贪污罪各档并处罚金合法数额区间核验模型（参数：`(刑档, 犯罪数额分, 拟判罚金分)`）：
- 第一档（三年以下或拘役）：`10_000_000 ≤ fineFen ≤ 50_000_000`（10万元以上50万元以下）；
- 第二档（三至十年）：`20_000_000 ≤ fineFen ≤ 2 * crimeAmountFen`（20万元以上犯罪数额二倍以下）；
- 第三档前段（十年以上或无期）：`50_000_000 ≤ fineFen ≤ 2 * crimeAmountFen`（50万元以上犯罪数额二倍以下）；
- 第三档后段（无期或死刑，第383条第1款第3项后段明定“并处没收财产”）：不适用罚金选处，恒为 `false`。 -/
@[legal_model] def art383ConcurrentFineValid :
    LegalModel (Art383SentencingTier → Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 19, "1"⟩,
        "对贪污罪、受贿罪判处三年以下有期徒刑或者拘役的，应当并处十万元以上五十万元以下的罚金；判处三年以上十年以下有期徒刑的，应当并处二十万元以上犯罪数额二倍以下的罚金或者没收财产；判处十年以上有期徒刑或者无期徒刑的，应当并处五十万元以上犯罪数额二倍以下的罚金或者没收财产。"⟩
     supporting := [
       ⟨art383CustodialBoundsAndExtremes.reading.source, .relatedProvision,
        "第383条第1款第3项后段特别重大损失档专处‘并处没收财产’，不适用罚金。"⟩,
       ⟨withinMonthBounds.reading.source, .relatedProvision, "以上、以下包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污罪前三档并处罚金分别受[10万, 50万]、[20万, 2×犯罪数额]、[50万, 2×犯罪数额]闭区间约束；特别重大损失无期／死刑档须并处没收财产而不得以罚金替代。"
     scopeNote := "第二档与第三档前段若依法选择‘没收财产’，则不进入本罚金数额校验；判处减轻处罚跨越主刑档位时按实际判处主刑档位对应适用。"
     assumptions := ["犯罪数额与罚金数额均按人民币整数分（1元=100分）精确比较，零除法运算。"] },
   fun tier crimeAmountFen fineFen =>
     match tier with
     | .tier1UpToThreeYearsAndFine =>
       decide (10_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000)
     | .tier2ThreeToTenYearsFineOrConfiscation =>
       decide (20_000_000 ≤ fineFen ∧ fineFen ≤ 2 * crimeAmountFen)
     | .tier3ATenYearsUpOrLifeFineOrConfiscation =>
       decide (50_000_000 ≤ fineFen ∧ fineFen ≤ 2 * crimeAmountFen)
     | .tier3BLifeOrDeathAndConfiscation => false⟩

/-- 第383条第1款第3项及《法释〔2016〕9号》第3、4条第三档重刑裁判的四种主刑宣告形态（用于严格隔离死缓与直接无期徒刑）。 -/
@[legal_model, legal_non_action] inductive Art383HeavySentenceModality where
  | fixedTermTenYearsOrMore
  | directLifeImprisonment
  | deathWithTwoYearReprieve
  | deathImmediateExecution
  deriving DecidableEq, Repr

@[legal_model] def art383HeavySentenceModalities :
    LegalModel (List Art383HeavySentenceModality) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 4, "2"⟩,
        "符合前款规定的情形，但具有自首，立功，如实供述自己罪行、真诚悔罪、积极退赃，或者避免、减少损害结果的发生等情节，不是必须立即执行的，可以判处死刑缓期二年执行。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 3, "1"⟩,
        "贪污或者受贿数额在三百万元以上的，应当认定为刑法第三百八十三条第一款规定的“数额特别巨大”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .relatedProvision, "第三档涵盖十年以上有期徒刑、无期徒刑与死刑。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "1"⟩,
        "贪污、受贿数额特别巨大，犯罪情节特别严重、社会影响特别恶劣、给国家和人民利益造成特别重大损失的，可以判处死刑。"⟩,
        .relatedProvision, "死刑适用实质条件。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "3"⟩,
        "符合第一款规定情形的，根据犯罪情节等情况可以判处死刑缓期二年执行，同时裁判决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .relatedProvision, "死刑缓期二年执行附加终身监禁宣告。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第三档重刑宣告形态严格区分为十年以上有期徒刑、直接判处无期徒刑、判处死刑缓期二年执行、判处死刑（立即执行）四类。"
     scopeNote := "死刑缓期二年执行是死刑的执行制度而非独立于死刑之外的轻刑种，故唯有符合死刑适用条件者方可判处死缓并进而讨论终身监禁。" },
   [.fixedTermTenYearsOrMore,
    .directLifeImprisonment,
    .deathWithTwoYearReprieve,
    .deathImmediateExecution]⟩

@[legal_model] def art383HeavySentenceModalityTerms :
    LegalModel.EnumerationMapping art383HeavySentenceModalities :=
  { entries := [
      ("十年以上有期徒刑", [.fixedTermTenYearsOrMore]),
      ("无期徒刑", [.directLifeImprisonment]),
      ("死刑缓期二年执行", [.deathWithTwoYearReprieve]),
      ("可以判处死刑", [.deathImmediateExecution])] }

/-- 第383条第4款与《法释〔2016〕9号》第4条第1、3款“终身监禁”适用与执行事实。 -/
@[legal_model] structure LifeWithoutParoleFacts where
  amountFen : Nat
  crimeCircumstancesEspeciallySerious : FactStatus
  socialImpactEspeciallyVile : FactStatus
  especiallyMajorLossToStateAndPeople : FactStatus
  imposedSentence : Art383HeavySentenceModality
  decidedSimultaneouslyInJudgment : FactStatus
  twoYearReprieveExpiredAndCommutedToLife : FactStatus

/-- 第383条第4款联读《法释〔2016〕9号》第4条第1、3款“终身监禁”裁判合法性核验模型：
终身监禁成立当且仅当：
1. 达到“数额特别巨大”（`300_000_000 ≤ amountFen`，排除150万至300万元情节升档情形）；
2. 同时具备犯罪情节特别严重、社会影响特别恶劣、使国家和人民利益遭受特别重大损失（符合第4条第1款死刑适用条件）；
3. 所判处刑罚严格为“死刑缓期二年执行”（直接判处无期徒刑、十年以上有期徒刑或死刑立即执行一律否定 `.negated`）；
4. 人民法院在判处死缓的裁判中**同时决定**（事后执行阶段补加一律否定 `.negated`）。 -/
@[legal_model] def art383LifeImprisonmentLock :
    LegalModel (LifeWithoutParoleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "4"
        "犯第一款罪，有第三项规定情形被判处死刑缓期执行的，人民法院根据犯罪情节等情况可以同时决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "1"⟩,
        "贪污、受贿数额特别巨大，犯罪情节特别严重、社会影响特别恶劣、给国家和人民利益造成特别重大损失的，可以判处死刑。"⟩,
        .authoritativeInterpretation, "终身监禁以符合第4条第1款死刑适用实质要件为前置门槛。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "3"⟩,
        "符合第一款规定情形的，根据犯罪情节等情况可以判处死刑缓期二年执行，同时裁判决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .authoritativeInterpretation, "须符合第1款死刑条件、判处死缓且同时裁判决定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "终身监禁仅适用于本应适用死刑而判处死刑缓期二年执行的数额特别巨大（300万元以上）贪污受贿罪犯，且须在死缓裁判同时宣告；初审直接判处无期徒刑者绝对不适用终身监禁。"
     scopeNote := "受贿罪依第386条同等适用本款终身监禁规则。"
     assumptions := ["数额特别巨大按《法释〔2016〕9号》第3条第1款300万元（300,000,000分）核定。"]
     externalFacts := ["贪污数额、死刑三项实质危害情节、原审宣告主刑种类及是否在死缓裁判中同时作出终身监禁决定。"] },
   fun f =>
     if f.amountFen < 300_000_000 then .negated
     else if f.imposedSentence ≠ .deathWithTwoYearReprieve then .negated
     else
       FactStatus.all [
         f.crimeCircumstancesEspeciallySerious,
         f.socialImpactEspeciallyVile,
         f.especiallyMajorLossToStateAndPeople,
         f.decidedSimultaneouslyInJudgment]⟩

/-- 死刑缓期二年执行期满依法减为无期徒刑后的减刑与假释许可性判定（`some (允许减刑, 允许假释)`）：
一旦终身监禁合法生效且二年死缓期满依法减为无期徒刑，永久锁定 `(false, false)`（不得减刑、假释）。 -/
@[legal_model] def art383PostReprieveExecutionPolicy :
    LegalModel (LifeWithoutParoleFacts → Option (Bool × Bool)) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 4, "3"⟩,
        "符合第一款规定情形的，根据犯罪情节等情况可以判处死刑缓期二年执行，同时裁判决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩
     supporting := [
       ⟨art383LifeImprisonmentLock.reading.source, .relatedProvision,
        "刑法第383条第4款死缓期满减为无期徒刑后终身监禁不得减刑、假释。"⟩]
     methods := [.literal]
     conclusion := "终身监禁裁判生效并在死缓二年期满依法减为无期徒刑后，减刑权能与假释权能同时永久归零（commutationAllowed = false ∧ paroleAllowed = false）。"
     scopeNote := "仅表征适用终身监禁且死缓二年期满减为无期徒刑后的终身执行锁；未附加终身监禁的普通死缓或限制减刑死缓另依刑法总则第50、78、81条执行。"
     externalFacts := ["终身监禁原判合法生效状态及死刑缓期二年期满是否已依法裁定减为无期徒刑。"] },
   fun f =>
     if art383LifeImprisonmentLock.expected f = .established ∧
        f.twoYearReprieveExpiredAndCommutedToLife = .established then
       some (false, false)
     else
       none⟩

/-! ### 第二节定理群（第383条第1、2、4款及2016解释、2017社保批复） -/

/-- 第383条四阶法定刑整月数上下限、无期／死刑配置及 ±1 月边界核验定理。 -/
theorem art383CustodialBoundsAndExtremes_edges :
    art383CustodialBoundsAndExtremes.expected .tier1UpToThreeYearsAndFine = (some (0, 36), false, false) ∧
    art383CustodialBoundsAndExtremes.expected .tier2ThreeToTenYearsFineOrConfiscation = (some (36, 120), false, false) ∧
    art383CustodialBoundsAndExtremes.expected .tier3ATenYearsUpOrLifeFineOrConfiscation = (some (120, 180), true, false) ∧
    art383CustodialBoundsAndExtremes.expected .tier3BLifeOrDeathAndConfiscation = (none, true, true) ∧
    withinMonthBounds.expected (0, 36) 0 = true ∧
    withinMonthBounds.expected (0, 36) 36 = true ∧
    withinMonthBounds.expected (0, 36) 37 = false ∧
    withinMonthBounds.expected (36, 120) 35 = false ∧
    withinMonthBounds.expected (36, 120) 36 = true ∧
    withinMonthBounds.expected (36, 120) 120 = true ∧
    withinMonthBounds.expected (36, 120) 121 = false ∧
    withinMonthBounds.expected (120, 180) 119 = false ∧
    withinMonthBounds.expected (120, 180) 120 = true ∧
    withinMonthBounds.expected (120, 180) 180 = true ∧
    withinMonthBounds.expected (120, 180) 181 = false := by
  decide

/-- 第383条第2款多次贪污累计计额精确剔除已处理笔数及单调累加定理：
两笔各 1.2 万元与 1.8 万元未经处理时累计达 3 万元（入第一档），若其中 1.8 万元已处理则仅余 1.2 万元（无加重情节时不入罪）。 -/
theorem art383CumulativeUnprocessedFen_excludes_processed
    (ep : GraftEpisode) (rest : List GraftEpisode) :
    art383CumulativeUnprocessedFen.expected [⟨1_200_000, false⟩, ⟨1_800_000, false⟩] = 3_000_000 ∧
    art383CumulativeUnprocessedFen.expected [⟨1_200_000, false⟩, ⟨1_800_000, true⟩] = 1_200_000 ∧
    art383CumulativeUnprocessedFen.expected rest ≤
      art383CumulativeUnprocessedFen.expected (rest ++ [ep]) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold art383CumulativeUnprocessedFen
  dsimp only
  rw [List.foldl_append]
  dsimp only [List.foldl]
  cases ep.alreadyProcessed <;> simp

/-- 《高检发释字〔2017〕1号》五类社会保险基金全面激活贪污特定款物降格门槛定理：
即便《法释〔2016〕9号》第1条第2款第1项明列的九类救灾防疫标签全部为 `.negated`，
只要涉案系养老、医疗、工伤、失业、生育任一类社会保险基金，即分别在 1 万元（`1_000_000` 分）、
10 万元（`10_000_000` 分）、150 万元（`150_000_000` 分）触发第一档、第二档与第三档前段。 -/
theorem art383_spp2017_social_insurance_funds_lower_all_three_tiers
    (fund : Spp2017SocialInsuranceFundKind) :
    let mkFacts (amt : Nat) : Art383GraftSentencingFacts := {
      graftLiabilityConstituted := .established
      amountFen := amt
      specificFundStatus := fun _ => .negated
      socialInsuranceFundStatus := fun k => if k = fund then .established else .negated
      otherPlotStatus := fun _ => .negated
      especiallyMajorLossToStateAndPeople := .negated
    }
    spp2017QualifiesAsGraftItem1Plot.expected fund = .item1SpecificReliefOrSocialFunds ∧
    art383GraftSentencing.expected (mkFacts 999_999) = (.negated, none) ∧
    art383GraftSentencing.expected (mkFacts 1_000_000) =
      (.established, some .tier1UpToThreeYearsAndFine) ∧
    art383GraftSentencing.expected (mkFacts 10_000_000) =
      (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ∧
    art383GraftSentencing.expected (mkFacts 150_000_000) =
      (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation) := by
  cases fund <;> decide

/-- 第383条第1款联读《法释〔2016〕9号》第1至4条四阶法定刑选档完整充要刻画定理。 -/
theorem art383GraftSentencing_four_tiers_iff (f : Art383GraftSentencingFacts) :
    (art383GraftSentencing.expected f =
        (.established, some .tier1UpToThreeYearsAndFine) ↔
      f.graftLiabilityConstituted = .established ∧
      ((1_000_000 ≤ f.amountFen ∧ f.amountFen < 3_000_000 ∧
        art383AggravatingPlotStatus f = .established) ∨
       (3_000_000 ≤ f.amountFen ∧ f.amountFen < 10_000_000) ∨
       (10_000_000 ≤ f.amountFen ∧ f.amountFen < 20_000_000 ∧
        art383AggravatingPlotStatus f = .negated))) ∧
    (art383GraftSentencing.expected f =
        (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ↔
      f.graftLiabilityConstituted = .established ∧
      ((10_000_000 ≤ f.amountFen ∧ f.amountFen < 20_000_000 ∧
        art383AggravatingPlotStatus f = .established) ∨
       (20_000_000 ≤ f.amountFen ∧ f.amountFen < 150_000_000) ∨
       (150_000_000 ≤ f.amountFen ∧ f.amountFen < 300_000_000 ∧
        art383AggravatingPlotStatus f = .negated))) ∧
    (art383GraftSentencing.expected f =
        (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation) ↔
      f.graftLiabilityConstituted = .established ∧
      ((150_000_000 ≤ f.amountFen ∧ f.amountFen < 300_000_000 ∧
        art383AggravatingPlotStatus f = .established) ∨
       (300_000_000 ≤ f.amountFen ∧
        f.especiallyMajorLossToStateAndPeople = .negated))) ∧
    (art383GraftSentencing.expected f =
        (.established, some .tier3BLifeOrDeathAndConfiscation) ↔
      f.graftLiabilityConstituted = .established ∧
      300_000_000 ≤ f.amountFen ∧
      f.especiallyMajorLossToStateAndPeople = .established) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold art383GraftSentencing
    dsimp only
    by_cases h1 : f.amountFen < 1_000_000
    · simp [h1]; try omega
    · cases f.graftLiabilityConstituted
      · by_cases h3 : f.amountFen < 3_000_000
        · cases art383AggravatingPlotStatus f <;> (simp [h1, h3]; try omega)
        · by_cases h10 : f.amountFen < 10_000_000
          · simp [h1, h3, h10]; try omega
          · by_cases h20 : f.amountFen < 20_000_000
            · cases art383AggravatingPlotStatus f <;> (simp [h1, h3, h10, h20]; try omega)
            · by_cases h150 : f.amountFen < 150_000_000
              · simp [h1, h3, h10, h20, h150]; try omega
              · by_cases h300 : f.amountFen < 300_000_000
                · cases art383AggravatingPlotStatus f <;>
                    (simp [h1, h3, h10, h20, h150, h300]; try omega)
                · cases f.especiallyMajorLossToStateAndPeople <;>
                    (simp [h1, h3, h10, h20, h150, h300]; try omega)
      · simp [h1]
      · by_cases hSub : f.amountFen < 3_000_000 ∧ art383AggravatingPlotStatus f = .negated <;>
          simp [h1, hSub]

/-- 第383条六个数额分界点（1万／3万／10万／20万／150万／300万元）全部 ±1 分悬崖与死刑 300 万元硬底线定理：
特别证明 `299_999_999` 分（差1分不满300万元）即便同时具备加重情节与特别重大损失，亦封顶于 `tier3A`（最高无期徒刑，排除死刑），
唯有达到 `300_000_000` 分且具特别重大损失方可进入 `tier3B`（无期徒刑或者死刑，并处没收财产）。 -/
theorem art383_all_six_fen_cliffs_and_death_floor :
    let plain (amt : Nat) : Art383GraftSentencingFacts :=
      ⟨.established, amt, fun _ => .negated, fun _ => .negated, fun _ => .negated, .negated⟩
    let plotted (amt : Nat) (loss : FactStatus) : Art383GraftSentencingFacts :=
      ⟨.established, amt,
       fun k => if k = .disasterRelief then .established else .negated,
       fun _ => .negated, fun _ => .negated, loss⟩
    -- 纯数额三阶边界：3万、20万、300万元 ±1 分
    art383GraftSentencing.expected (plain 2_999_999) = (.negated, none) ∧
    art383GraftSentencing.expected (plain 3_000_000) = (.established, some .tier1UpToThreeYearsAndFine) ∧
    art383GraftSentencing.expected (plain 19_999_999) = (.established, some .tier1UpToThreeYearsAndFine) ∧
    art383GraftSentencing.expected (plain 20_000_000) = (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ∧
    art383GraftSentencing.expected (plain 299_999_999) = (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ∧
    art383GraftSentencing.expected (plain 300_000_000) = (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation) ∧
    -- 加重情节三阶边界：1万、10万、150万元 ±1 分
    art383GraftSentencing.expected (plotted 999_999 .negated) = (.negated, none) ∧
    art383GraftSentencing.expected (plotted 1_000_000 .negated) = (.established, some .tier1UpToThreeYearsAndFine) ∧
    art383GraftSentencing.expected (plotted 9_999_999 .negated) = (.established, some .tier1UpToThreeYearsAndFine) ∧
    art383GraftSentencing.expected (plotted 10_000_000 .negated) = (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ∧
    art383GraftSentencing.expected (plotted 149_999_999 .negated) = (.established, some .tier2ThreeToTenYearsFineOrConfiscation) ∧
    art383GraftSentencing.expected (plotted 150_000_000 .negated) = (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation) ∧
    -- 死刑／没收财产最高阶 300 万元硬底线：299,999,999 分 + 情节 + 特别重大损失 仍封顶 tier3A，300,000,000 分 升入 tier3B
    art383GraftSentencing.expected (plotted 299_999_999 .established) =
      (.established, some .tier3ATenYearsUpOrLifeFineOrConfiscation) ∧
    art383GraftSentencing.expected (plotted 300_000_000 .established) =
      (.established, some .tier3BLifeOrDeathAndConfiscation) := by
  decide

@[legal_auxiliary "贪污罪四阶刑档偏序编号，供金额单调性定理比较"]
private def art383TierOrder : Art383SentencingTier → Nat
  | .tier1UpToThreeYearsAndFine => 1
  | .tier2ThreeToTenYearsFineOrConfiscation => 2
  | .tier3ATenYearsUpOrLifeFineOrConfiscation => 3
  | .tier3BLifeOrDeathAndConfiscation => 4

/-- 第383条贪污数额全局单调性定理：固定其余事实状态，当涉案金额从 `amt₁` 增至 `amt₂`（`amt₁ ≤ amt₂`）且两者均得出确定刑档时，刑档绝不倒退。 -/
theorem art383_amount_monotonicity
    (f : Art383GraftSentencingFacts) (amt₁ amt₂ : Nat)
    (t₁ t₂ : Art383SentencingTier)
    (hle : amt₁ ≤ amt₂)
    (h₁ : art383GraftSentencing.expected { f with amountFen := amt₁ } = (.established, some t₁))
    (h₂ : art383GraftSentencing.expected { f with amountFen := amt₂ } = (.established, some t₂)) :
    art383TierOrder t₁ ≤ art383TierOrder t₂ := by
  have hPlotEq :
      art383AggravatingPlotStatus { f with amountFen := amt₂ } =
        art383AggravatingPlotStatus { f with amountFen := amt₁ } := rfl
  have c₁ := art383GraftSentencing_four_tiers_iff { f with amountFen := amt₁ }
  have c₂ := art383GraftSentencing_four_tiers_iff { f with amountFen := amt₂ }
  dsimp only at c₁ c₂
  rw [hPlotEq] at c₂
  cases t₁ <;> cases t₂
  all_goals dsimp only [art383TierOrder]
  all_goals try omega
  · have ⟨_, h₁'⟩ := c₁.2.1.mp h₁
    have ⟨_, h₂'⟩ := c₂.1.mp h₂
    rcases h₁' with ⟨_, _, hp₁⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      rcases h₂' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, hp₂⟩ <;>
      (try omega)
    rw [hp₁] at hp₂; cases hp₂
  · have ⟨_, h₁'⟩ := c₁.2.2.1.mp h₁
    have ⟨_, h₂'⟩ := c₂.1.mp h₂
    rcases h₁' with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
      rcases h₂' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · have ⟨_, h₁'⟩ := c₁.2.2.1.mp h₁
    have ⟨_, h₂'⟩ := c₂.2.1.mp h₂
    rcases h₁' with ⟨_, _, hp₁⟩ | ⟨_, _⟩ <;>
      rcases h₂' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, hp₂⟩ <;>
      (try omega)
    rw [hp₁] at hp₂; cases hp₂
  · have ⟨_, _, _⟩ := c₁.2.2.2.mp h₁
    have ⟨_, h₂'⟩ := c₂.1.mp h₂
    rcases h₂' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · have ⟨_, _, _⟩ := c₁.2.2.2.mp h₁
    have ⟨_, h₂'⟩ := c₂.2.1.mp h₂
    rcases h₂' with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · have ⟨_, _, hl₁⟩ := c₁.2.2.2.mp h₁
    have ⟨_, h₂'⟩ := c₂.2.2.1.mp h₂
    rcases h₂' with ⟨_, _, _⟩ | ⟨_, hl₂⟩
    · omega
    · rw [hl₁] at hl₂; cases hl₂

/-- 《法释〔2016〕9号》第19条第1款并处罚金区间充要刻画、各档可满足性及 10 万元入第二档唯一罚金点（20 万元）定理：
当涉案金额恰好处于第二档最低门槛 `10_000_000` 分（10万元＋严重情节）时，`[20万元, 2×10万元]` 精确收敛为唯一合法罚金值 `20_000_000` 分（20万元）。 -/
theorem art383ConcurrentFineValid_iff_and_singleton_at_100k
    (tier : Art383SentencingTier) (crimeAmountFen fineFen : Nat) :
    (art383ConcurrentFineValid.expected tier crimeAmountFen fineFen = true ↔
      (tier = .tier1UpToThreeYearsAndFine ∧ 10_000_000 ≤ fineFen ∧ fineFen ≤ 50_000_000) ∨
      (tier = .tier2ThreeToTenYearsFineOrConfiscation ∧
        20_000_000 ≤ fineFen ∧ fineFen ≤ 2 * crimeAmountFen) ∨
      (tier = .tier3ATenYearsUpOrLifeFineOrConfiscation ∧
        50_000_000 ≤ fineFen ∧ fineFen ≤ 2 * crimeAmountFen)) ∧
    -- 10万元（10,000,000分）第二档罚金唯一收敛于20万元（20,000,000分）及±1分边界
    (art383ConcurrentFineValid.expected
        .tier2ThreeToTenYearsFineOrConfiscation 10_000_000 fineFen = true ↔
      fineFen = 20_000_000) ∧
    art383ConcurrentFineValid.expected .tier1UpToThreeYearsAndFine 3_000_000 9_999_999 = false ∧
    art383ConcurrentFineValid.expected .tier1UpToThreeYearsAndFine 3_000_000 10_000_000 = true ∧
    art383ConcurrentFineValid.expected .tier1UpToThreeYearsAndFine 3_000_000 50_000_000 = true ∧
    art383ConcurrentFineValid.expected .tier1UpToThreeYearsAndFine 3_000_000 50_000_001 = false ∧
    art383ConcurrentFineValid.expected .tier3ATenYearsUpOrLifeFineOrConfiscation 150_000_000 49_999_999 = false ∧
    art383ConcurrentFineValid.expected .tier3ATenYearsUpOrLifeFineOrConfiscation 150_000_000 50_000_000 = true ∧
    art383ConcurrentFineValid.expected .tier3ATenYearsUpOrLifeFineOrConfiscation 150_000_000 300_000_000 = true ∧
    art383ConcurrentFineValid.expected .tier3ATenYearsUpOrLifeFineOrConfiscation 150_000_000 300_000_001 = false ∧
    art383ConcurrentFineValid.expected .tier3BLifeOrDeathAndConfiscation 300_000_000 50_000_000 = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · cases tier <;> simp [art383ConcurrentFineValid]
  · simp [art383ConcurrentFineValid]; omega

/-- 第383条第4款与《法释〔2016〕9号》第4条第1、3款“终身监禁”适用充要定理：
终身监禁合法成立当且仅当犯罪数额达 300 万元以上（数额特别巨大）、符合死刑三项特别严重实质要件、
宣告主刑严格为“死刑缓期二年执行”且在死缓裁判中同时决定。 -/
theorem art383LifeImprisonmentLock_iff (f : LifeWithoutParoleFacts) :
    art383LifeImprisonmentLock.expected f = .established ↔
      300_000_000 ≤ f.amountFen ∧
      f.imposedSentence = .deathWithTwoYearReprieve ∧
      f.crimeCircumstancesEspeciallySerious = .established ∧
      f.socialImpactEspeciallyVile = .established ∧
      f.especiallyMajorLossToStateAndPeople = .established ∧
      f.decidedSimultaneouslyInJudgment = .established := by
  unfold art383LifeImprisonmentLock
  dsimp only
  by_cases hAmt : f.amountFen < 300_000_000
  · have hNotGe : ¬(300_000_000 ≤ f.amountFen) := by omega
    simp [hAmt, hNotGe]
  · have hGe : 300_000_000 ≤ f.amountFen := by omega
    cases hSent : f.imposedSentence <;>
      cases hCir : f.crimeCircumstancesEspeciallySerious <;>
      cases hSoc : f.socialImpactEspeciallyVile <;>
      cases hLoss : f.especiallyMajorLossToStateAndPeople <;>
      cases hSim : f.decidedSimultaneouslyInJudgment <;>
      simp [hAmt, hGe, FactStatus.all, FactStatus.and]

/-- 终身监禁对“直接判处无期徒刑”等非死缓刑种的绝对排斥、300万元 ±1 分边界及二年期满减为无期后永久禁止减刑假释定理。 -/
theorem art383_life_lock_rejects_direct_life_and_permanently_bars_release
    (f : LifeWithoutParoleFacts) :
    -- 初审直接判处无期徒刑、有期徒刑或死刑立即执行时，终身监禁恒为 .negated
    art383LifeImprisonmentLock.expected { f with imposedSentence := .directLifeImprisonment } = .negated ∧
    art383LifeImprisonmentLock.expected { f with imposedSentence := .fixedTermTenYearsOrMore } = .negated ∧
    art383LifeImprisonmentLock.expected { f with imposedSentence := .deathImmediateExecution } = .negated ∧
    -- 未达300万元（299,999,999分）或非同时裁判决定时，终身监禁恒为 .negated
    art383LifeImprisonmentLock.expected { f with amountFen := 299_999_999 } = .negated ∧
    art383LifeImprisonmentLock.expected { f with decidedSimultaneouslyInJudgment := .negated } = .negated ∧
    -- 二年死缓期满依法减为无期徒刑后，永久不得减刑、假释 (commutationAllowed = false ∧ paroleAllowed = false)
    (art383PostReprieveExecutionPolicy.expected f = some (false, false) ↔
      art383LifeImprisonmentLock.expected f = .established ∧
      f.twoYearReprieveExpiredAndCommutedToLife = .established) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold art383LifeImprisonmentLock; dsimp only; split <;> rfl
  · unfold art383LifeImprisonmentLock; dsimp only; split <;> rfl
  · unfold art383LifeImprisonmentLock; dsimp only; split <;> rfl
  · rfl
  · unfold art383LifeImprisonmentLock
    dsimp only
    by_cases hAmt : f.amountFen < 300_000_000
    · simp [hAmt]
    · by_cases hSent : f.imposedSentence ≠ .deathWithTwoYearReprieve
      · simp [hAmt, hSent]
      · cases f.crimeCircumstancesEspeciallySerious <;>
          cases f.socialImpactEspeciallyVile <;>
          cases f.especiallyMajorLossToStateAndPeople <;>
          simp [hAmt, hSent, FactStatus.all, FactStatus.and]
  · unfold art383PostReprieveExecutionPolicy
    dsimp only
    by_cases h : art383LifeImprisonmentLock.expected f = .established ∧
        f.twoYearReprieveExpiredAndCommutedToLife = .established <;>
      simp [h]

/-! ## 三、第383条第3款、《贪污贿赂解释（二）》（2026-05-01）第21至23条与《法释〔2016〕9号》第18条：准自首、积极退赃、诉前认罪从宽与追缴路由 -/

/-- 《贪污贿赂解释（二）》第21条监察调查阶段“以自首论”核验事实。 -/
@[legal_model] structure SupervisorySurrenderFacts where
  dateYmd : Nat
  masteredAmountFen : Nat
  voluntarilyConfessedUnmastered : FactStatus
  truthfullyConfessedUnmastered : FactStatus
  confessedMajorityOfUnmasteredCrimes : FactStatus

/-- 《贪污贿赂解释（二）》第21条（2026-05-01 施行）准自首认定模型：
当监察机关已掌握的贪污贿赂行为**尚未达到数额较大**（`masteredAmountFen < 3_000_000` 分，即不满3万元），
被调查人主动、如实供述监察机关尚未掌握的本人绝大部分犯罪事实的，以自首论；
若监察机关已掌握达3万元以上（`3_000_000 ≤ masteredAmountFen`），则不适用本条未达数额较大准自首规则（返回 `.negated`）。 -/
@[legal_model] def art21SupervisoryDeemedSurrender :
    LegalModel (SupervisorySurrenderFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 21, "1"⟩,
        "监察机关掌握的被调查人贪污贿赂行为尚未达到数额较大，被调查人主动、如实供述监察机关尚未掌握的本人绝大部分犯罪事实的，以自首论。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "2026年5月1日施行时间锚点。"⟩,
       ⟨art383GraftSentencing.reading.source, .authoritativeInterpretation,
        "贪污受贿‘数额较大’法定起点为三万元（3,000,000分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "自2026-05-01起，监察机关仅掌握不满3万元（3,000,000分）贪污贿赂违纪违法事实时，被调查人主动、如实供述尚未掌握的绝大部分犯罪事实的，以自首论。"
     scopeNote := "仅核定《解释（二）》第21条专项准自首；自动投案一般自首或供述不同种罪行余罪自首另依刑法总则第67条第1、2款核定；早于20260501的基准日不在本解释施行期内，返回 .undetermined。"
     assumptions := ["数额较大按贪污受贿统一基准30,000元（3,000,000分）核计，日期以YYYYMMDD整数计。"]
     externalFacts := ["适用解释基准日期、监察机关谈话／留置前已掌握涉案数额及被调查人供述未掌握主要罪行比例。"] },
   fun f =>
     if f.dateYmd < 20260501 then .undetermined
     else if 3_000_000 ≤ f.masteredAmountFen then .negated
     else
       FactStatus.all [
         f.voluntarilyConfessedUnmastered,
         f.truthfullyConfessedUnmastered,
         f.confessedMajorityOfUnmasteredCrimes]⟩

/-- 《贪污贿赂解释（二）》第22条第1款明列的三类“积极退赃”法定情形。 -/
@[legal_model, legal_non_action] inductive Art22RestitutionProng where
  | fullRestitution
  | activeCooperationWithMajoritySeizedOrFrozen
  | accompliceFullShareReturnedAndVoluntaryFurther
  deriving DecidableEq, Repr

@[legal_model] def art22RestitutionProngs : LegalModel (List Art22RestitutionProng) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 22, "1"⟩,
        "犯罪分子具有下列情形之一的，可以认定为刑法第三百八十三条第三款规定的“积极退赃”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 22, "1.1"⟩,
        "（一）全部退赃的；"⟩,
        .relatedProvision, "第1项全部退赃。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 22, "1.2"⟩,
        "（二）积极配合办案机关追缴赃款赃物，且大部分赃款赃物已被查封、扣押、冻结的；"⟩,
        .relatedProvision, "第2项积极配合追缴且大部分已被查封、扣押、冻结。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 22, "1.3"⟩,
        "（三）共同犯罪的犯罪分子对实际分取的赃款赃物已经全部退缴，并自愿继续退缴赃款赃物的。"⟩,
        .relatedProvision, "第3项共犯已全退实际分取部分并自愿继续退缴。"⟩]
     methods := [.literal]
     conclusion := "第383条第3款的‘积极退赃’涵盖全部退赃、积极配合追缴且大部分已查扣冻、共犯全退个人分赃并自愿继续退缴三类情形。"
     scopeNote := "仅大部分被强制查扣冻但犯罪分子拒不配合或隐匿资产的，不满足第2项‘积极配合’要件。" },
   [.fullRestitution,
    .activeCooperationWithMajoritySeizedOrFrozen,
    .accompliceFullShareReturnedAndVoluntaryFurther]⟩

@[legal_model] def art22RestitutionProngTerms :
    LegalModel.EnumerationMapping art22RestitutionProngs :=
  { entries := [
      ("全部退赃的", [.fullRestitution]),
      ("积极配合办案机关追缴赃款赃物，且大部分赃款赃物已被查封、扣押、冻结的",
       [.activeCooperationWithMajoritySeizedOrFrozen]),
      ("共同犯罪的犯罪分子对实际分取的赃款赃物已经全部退缴，并自愿继续退缴赃款赃物的",
       [.accompliceFullShareReturnedAndVoluntaryFurther])] }

/-- 《贪污贿赂解释（二）》第22条第1、2款退赃核验事实（覆盖本人直接退赃三分支与亲友代退等视要件）。 -/
@[legal_model] structure Art22RestitutionFacts where
  offenderReturnedAll : FactStatus
  offenderActivelyCooperatedRecovery : FactStatus
  offenderMajoritySeizedImpoundedFrozen : FactStatus
  offenderIsJointParticipant : FactStatus
  offenderReturnedFullPersonalShare : FactStatus
  offenderVoluntarilyContinuesFurtherReturn : FactStatus
  atOffenderRequest : FactStatus
  withOffenderConsent : FactStatus
  relativesVoluntarilyReturnedOnBehalf : FactStatus
  relativesSatisfiedProng : Art22RestitutionProng → FactStatus

/-- 《贪污贿赂解释（二）》第22条第1、2款“积极退赃”及亲友代为退赃等视判定模型：
本人直接满足第1款三项之一，或者应犯罪分子要求／经犯罪分子同意由亲友自愿代其退赃且满足第1款三项之一的，均认定为“积极退赃”；
若犯罪分子既未要求亦不同意（如拒不认罪、反对亲友退赃），亲友单方代退不视为犯罪分子本人积极退赃。 -/
@[legal_model] def art22ActiveRestitution :
    LegalModel (Art22RestitutionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 22, "2"⟩,
        "应犯罪分子要求或者经犯罪分子同意，犯罪分子亲友自愿代其退赃，具有前款情形之一的，视为犯罪分子积极退赃。"⟩
     supporting :=
       ⟨art22RestitutionProngs.reading.source, .relatedProvision, "第1款三类积极退赃标准。"⟩ ::
       art22RestitutionProngs.reading.supporting ++ [
         ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "3"
          "犯第一款罪，在提起公诉前如实供述自己罪行、真诚悔罪、积极退赃，避免、减少损害结果的发生，有第一项规定情形的，可以从轻、减轻或者免除处罚；有第二项、第三项规定情形的，可以从轻处罚。",
          .relatedProvision, "服务于刑法第383条第3款‘积极退赃’要件核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "犯罪分子本人满足三项退赃标准之一，或经本人要求／同意由亲友自愿代退达三项标准之一的，在规范评价上完全等价于本人积极退赃。"
     scopeNote := "未经本人要求且未经本人同意的亲友单方退赔，可在弥补财产损失层面酌情考量，但不满足第22条第2款‘视为犯罪分子积极退赃’的主客观连接条件。"
     externalFacts := ["本人退缴或配合查扣冻比例、共犯分赃退缴情况、亲友代退是否出于犯罪分子要求或同意及自愿性。"] },
   fun f =>
     let direct1 := f.offenderReturnedAll
     let direct2 := f.offenderActivelyCooperatedRecovery.and f.offenderMajoritySeizedImpoundedFrozen
     let direct3 := FactStatus.all [
       f.offenderIsJointParticipant,
       f.offenderReturnedFullPersonalShare,
       f.offenderVoluntarilyContinuesFurtherReturn]
     let directAny := direct1.or (direct2.or direct3)
     let relProngs :=
       (f.relativesSatisfiedProng .fullRestitution).or
         ((f.relativesSatisfiedProng .activeCooperationWithMajoritySeizedOrFrozen).or
           (f.relativesSatisfiedProng .accompliceFullShareReturnedAndVoluntaryFurther))
     let relativeDeemed := FactStatus.all [
       f.atOffenderRequest.or f.withOffenderConsent,
       f.relativesVoluntarilyReturnedOnBehalf,
       relProngs]
     directAny.or relativeDeemed⟩

/-- 第383条第3款提起公诉前如实供述、真诚悔罪、积极退赃的两阶从宽法律效果。 -/
@[legal_model, legal_non_action] inductive Art383ThirdParaLeniency where
  | mayBeLighterMitigatedOrExempted
  | mayBeLighterOnly
  deriving DecidableEq, Repr

@[legal_model] def art383ThirdParaLeniencies : LegalModel (List Art383ThirdParaLeniency) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 383 "3"
        "犯第一款罪，在提起公诉前如实供述自己罪行、真诚悔罪、积极退赃，避免、减少损害结果的发生，有第一项规定情形的，可以从轻、减轻或者免除处罚；有第二项、第三项规定情形的，可以从轻处罚。"
     methods := [.literal]
     conclusion := "第383条第3款按主刑档位严格分流从宽幅度：第一项（数额较大或较重情节）可从轻、减轻或免除处罚；第二、三项（数额巨大／特别巨大等）仅可从轻处罚，不得仅凭本款跨档减轻或免除。"
     scopeNote := "具有总则自首、重大立功等独立法定减轻免除情节的，另依刑法总则第67、68条或《法释〔2016〕9号》第4条第2款核定。" },
   [.mayBeLighterMitigatedOrExempted, .mayBeLighterOnly]⟩

@[legal_model] def art383ThirdParaLeniencyTerms :
    LegalModel.EnumerationMapping art383ThirdParaLeniencies :=
  { entries := [
      ("可以从轻、减轻或者免除处罚", [.mayBeLighterMitigatedOrExempted]),
      ("可以从轻处罚", [.mayBeLighterOnly])] }

/-- 第383条第3款诉前认罪悔罪退赃从宽门禁输入事实。 -/
@[legal_model] structure Art383ThirdParaFacts where
  tier : Option Art383SentencingTier
  beforePublicProsecution : FactStatus
  truthfulConfession : FactStatus
  sincereRemorse : FactStatus
  avoidedOrReducedHarm : FactStatus
  restitution : Art22RestitutionFacts

/-- 第383条第3款联读《贪污贿赂解释（二）》第22条的诉前从宽分流门禁模型。 -/
@[legal_model] def art383ThirdParaLeniencyGate :
    LegalModel (Art383ThirdParaFacts → Option Art383ThirdParaLeniency) :=
  ⟨{ source := art383ThirdParaLeniencies.reading.source
     supporting := [
       ⟨art22ActiveRestitution.reading.source, .authoritativeInterpretation,
        "亲友经要求或同意代退视同积极退赃。"⟩,
       ⟨art22RestitutionProngs.reading.source, .authoritativeInterpretation,
        "积极退赃三项认定标准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须在提起公诉前同时具备如实供述、真诚悔罪、积极退赃（含第22条三情形及亲友合规代退）及避免或减少损害结果发生四项条件；满足时按第一项抑或第二、三项精确输出对应从宽阶次。"
     scopeNote := "提起公诉后方才退赃认罪的不适用第383条第3款专项从宽。"
     externalFacts := ["刑档归属、供述退赃时点是否在提起公诉前、如实供述与真诚悔罪表现、损害避免减少情况及退赃事实。"] },
   fun f =>
     let prereq := FactStatus.all [
       f.beforePublicProsecution,
       f.truthfulConfession,
       f.sincereRemorse,
       art22ActiveRestitution.expected f.restitution,
       f.avoidedOrReducedHarm]
     if prereq = .established then
       match f.tier with
       | none => none
       | some .tier1UpToThreeYearsAndFine => some .mayBeLighterMitigatedOrExempted
       | some .tier2ThreeToTenYearsFineOrConfiscation
       | some .tier3ATenYearsUpOrLifeFineOrConfiscation
       | some .tier3BLifeOrDeathAndConfiscation => some .mayBeLighterOnly
     else none⟩

/-- 《法释〔2016〕9号》第18条与《贪污贿赂解释（二）》第23条规定的四类违法所得追缴执行路径。 -/
@[legal_model, legal_non_action] inductive Art23RecoveryMode where
  | recoverOriginalProperty
  | recoverConvertedPropertyOrShare
  | recoverFromThirdPartyCustodian
  | recoverEquivalentValueProperty
  deriving DecidableEq, Repr

@[legal_model] def art23RecoveryModes : LegalModel (List Art23RecoveryMode) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 23, "2"⟩,
        "对犯罪分子违法所得，一般应当追缴原物。行受贿双方形成贿赂房屋合意的，应当追缴房屋。有确实、充分证据证明原物已经转化为其他财物的，追缴转化后的财物。犯罪分子违法所得与其他合法财产共同转化为其他财物的，追缴与犯罪分子违法所得对应的份额及其收益。有确实、充分证据证明依法应当追缴、没收的涉案财物无法找到、被他人善意取得、价值灭失减损或者与其他合法财产混合且不可分割的，可以依法追缴、没收其他等值财产。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 23, "1"⟩,
        "犯罪分子违法所得的财物及其收益，应当予以追缴或者责令退赔。"⟩,
        .relatedProvision, "违法所得及其收益一并追缴或责令退赔原则。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 23, "3"⟩,
        "赃款赃物尚未交付给受贿人或者已经退还给行贿人的，依法向行贿人追缴；赃款赃物由第三人代为持有、保管的，依法向第三人追缴。"⟩,
        .relatedProvision, "第三人代持保管赃款赃物向第三人追缴。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污贿赂违法所得追缴按财物形态与第三人权利状态分为追缴原物、追缴转化后财物（含混合投资对应份额及收益）、向代持保管第三人追缴、以及在善意取得或灭失不可分时追缴没收其他等值财产四条路径。"
     scopeNote := "被害人合法财产应依《法释〔2016〕9号》第18条及时返还；尚未足额到案的继续追缴或责令退赔。" },
   [.recoverOriginalProperty,
    .recoverConvertedPropertyOrShare,
    .recoverFromThirdPartyCustodian,
    .recoverEquivalentValueProperty]⟩

@[legal_model] def art23RecoveryModeTerms : LegalModel.EnumerationMapping art23RecoveryModes :=
  { entries := [
      ("追缴原物", [.recoverOriginalProperty]),
      ("追缴转化后的财物", [.recoverConvertedPropertyOrShare]),
      ("依法向第三人追缴", [.recoverFromThirdPartyCustodian]),
      ("追缴、没收其他等值财产", [.recoverEquivalentValueProperty])] }

/-- 《贪污贿赂解释（二）》第23条与《法释〔2016〕9号》第18条涉案财物追缴核验事实。 -/
@[legal_model] structure Art23RecoveryFacts where
  illicitProceedsEstablished : FactStatus
  acquiredByBonaFideThirdParty : FactStatus
  unlocatableLostOrInseparablyMixed : FactStatus
  heldByNonBonaFideThirdPartyCustodian : FactStatus
  convertedToOtherAssetOrMixedShare : FactStatus

/-- 《贪污贿赂解释（二）》第23条联读《法释〔2016〕9号》第18条的涉案财物追缴路由模型：
- 若原物已被他人**善意取得**，或无法找到／价值灭失减损／与合法财产混合不可分割 → 阻断对善意第三人原物追夺，转而**追缴、没收犯罪分子其他等值财产**；
- 若未发生上述阻断，且由非善意第三人**代为持有、保管** → **依法向第三人追缴**；
- 若原物在犯罪分子控制下已**转化为其他财物**（含与合法财产共同转化） → **追缴转化后的财物（或对应份额及其收益）**；
- 其余原物尚存且无善意取得／转化／代持情形 → **一般追缴原物**。 -/
@[legal_model] def art23DetermineRecoveryMode :
    LegalModel (Art23RecoveryFacts → Option Art23RecoveryMode) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 23, "1"⟩,
        "犯罪分子违法所得的财物及其收益，应当予以追缴或者责令退赔。"⟩
     supporting := [
       ⟨art23RecoveryModes.reading.source, .relatedProvision,
        "第23条第2款原物、转化物份额及善意取得／灭失不可分时等值财产追缴顺位。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 23, "3"⟩,
        "赃款赃物尚未交付给受贿人或者已经退还给行贿人的，依法向行贿人追缴；赃款赃物由第三人代为持有、保管的，依法向第三人追缴。"⟩,
        .relatedProvision, "第23条第3款向代为持有、保管第三人追缴。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 18, "1"⟩,
        "贪污贿赂犯罪分子违法所得的一切财物，应当依照刑法第六十四条的规定予以追缴或者责令退赔，对被害人的合法财产应当及时返还。对尚未追缴到案或者尚未足额退赔的违法所得，应当继续追缴或者责令退赔。"⟩,
        .authoritativeInterpretation, "违法所得一切财物必予追缴或责令退赔及继续追缴原则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "善意取得或灭失不可分优先触发等值财产追缴（保护善意取得人）；非善意代持直接向代持第三人追缴；已转化财物追缴转化物或对应份额收益；原物在控且未转化时追缴原物。"
     scopeNote := "受贿未交付或已退回行贿人向行贿人追缴的专项规则由受贿行贿模块衔接；关键权属状态未决时返回 none 待核。"
     externalFacts := ["违法所得认定、第三人取得是否符合民法典善意取得要件、是否存在代持保管或形态转化事实。"] },
   fun f =>
     if f.illicitProceedsEstablished ≠ .established then none
     else
       match f.acquiredByBonaFideThirdParty.or f.unlocatableLostOrInseparablyMixed with
       | .established => some .recoverEquivalentValueProperty
       | .undetermined => none
       | .negated =>
         match f.heldByNonBonaFideThirdPartyCustodian with
         | .established => some .recoverFromThirdPartyCustodian
         | .undetermined => none
         | .negated =>
           match f.convertedToOtherAssetOrMixedShare with
           | .established => some .recoverConvertedPropertyOrShare
           | .undetermined => none
           | .negated => some .recoverOriginalProperty⟩

/-! ### 第三节定理群（第383条第3款及《贪污贿赂解释（二）》第21至23条） -/

/-- 《贪污贿赂解释（二）》第21条监察未掌握数额较大准自首充要刻画与 `20260501` 日期、`3_000_000` 分 ±1 边界定理。 -/
theorem art21SupervisoryDeemedSurrender_iff_and_boundaries
    (f : SupervisorySurrenderFacts) :
    (art21SupervisoryDeemedSurrender.expected f = .established ↔
      20260501 ≤ f.dateYmd ∧
      f.masteredAmountFen < 3_000_000 ∧
      f.voluntarilyConfessedUnmastered = .established ∧
      f.truthfullyConfessedUnmastered = .established ∧
      f.confessedMajorityOfUnmasteredCrimes = .established) ∧
    art21SupervisoryDeemedSurrender.expected
      ⟨20260500, 2_999_999, .established, .established, .established⟩ = .undetermined ∧
    art21SupervisoryDeemedSurrender.expected
      ⟨20260501, 2_999_999, .established, .established, .established⟩ = .established ∧
    art21SupervisoryDeemedSurrender.expected
      ⟨20260501, 3_000_000, .established, .established, .established⟩ = .negated := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold art21SupervisoryDeemedSurrender
  dsimp only
  by_cases hd : f.dateYmd < 20260501
  · simp [hd]; omega
  · have hdGe : 20260501 ≤ f.dateYmd := by omega
    by_cases hm : 3_000_000 ≤ f.masteredAmountFen
    · simp [hd, hm]; omega
    · have hmLt : f.masteredAmountFen < 3_000_000 := by omega
      cases f.voluntarilyConfessedUnmastered <;>
        cases f.truthfullyConfessedUnmastered <;>
        cases f.confessedMajorityOfUnmasteredCrimes <;>
        simp [hd, hdGe, hm, hmLt, FactStatus.all, FactStatus.and]

/-- 《贪污贿赂解释（二）》第22条三类“积极退赃”及亲友代为退赃等视充要刻画定理：
证明本人未直接退赃时，亲友经犯罪分子要求或同意自愿代退满足任一分支即等价成立 `.established`，
而未经要求且未经同意的亲友单方代退恒为 `.negated`。 -/
theorem art22ActiveRestitution_three_prongs_and_relative_equivalence_iff
    (f : Art22RestitutionFacts) :
    (art22ActiveRestitution.expected f = .established ↔
      f.offenderReturnedAll = .established ∨
      (f.offenderActivelyCooperatedRecovery = .established ∧
       f.offenderMajoritySeizedImpoundedFrozen = .established) ∨
      (f.offenderIsJointParticipant = .established ∧
       f.offenderReturnedFullPersonalShare = .established ∧
       f.offenderVoluntarilyContinuesFurtherReturn = .established) ∨
      ((f.atOffenderRequest = .established ∨ f.withOffenderConsent = .established) ∧
       f.relativesVoluntarilyReturnedOnBehalf = .established ∧
       (f.relativesSatisfiedProng .fullRestitution = .established ∨
        f.relativesSatisfiedProng .activeCooperationWithMajoritySeizedOrFrozen = .established ∨
        f.relativesSatisfiedProng .accompliceFullShareReturnedAndVoluntaryFurther = .established))) ∧
    -- 本人无退赃能力，但经犯罪分子同意由亲友自愿全额代退 → 视为积极退赃 (.established)
    art22ActiveRestitution.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated,
       .negated, .established, .established,
       fun p => if p = .fullRestitution then .established else .negated⟩ = .established ∧
    -- 犯罪分子既未要求亦不同意，亲友单方全额代退 → 不视为犯罪分子积极退赃 (.negated)
    art22ActiveRestitution.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated,
       .negated, .negated, .established,
       fun _ => .established⟩ = .negated := by
  refine ⟨?_, by decide, by decide⟩
  simp [art22ActiveRestitution, FactStatus.all, FactStatus.and_eq_established_iff,
    or_eq_established_iff, or_assoc]

/-- 第383条第3款诉前认罪悔罪积极退赃从宽阶次分流充要定理：
第一档开放“从轻、减轻或者免除处罚”，第二、三档严格锁定为“可以从轻处罚”（阻断仅凭本款跨档减轻或免除），提起公诉后实施一律返回 `none`。 -/
theorem art383ThirdParaLeniencyGate_tier_bifurcation_iff (f : Art383ThirdParaFacts) :
    (art383ThirdParaLeniencyGate.expected f = some .mayBeLighterMitigatedOrExempted ↔
      f.beforePublicProsecution = .established ∧
      f.truthfulConfession = .established ∧
      f.sincereRemorse = .established ∧
      art22ActiveRestitution.expected f.restitution = .established ∧
      f.avoidedOrReducedHarm = .established ∧
      f.tier = some .tier1UpToThreeYearsAndFine) ∧
    (art383ThirdParaLeniencyGate.expected f = some .mayBeLighterOnly ↔
      f.beforePublicProsecution = .established ∧
      f.truthfulConfession = .established ∧
      f.sincereRemorse = .established ∧
      art22ActiveRestitution.expected f.restitution = .established ∧
      f.avoidedOrReducedHarm = .established ∧
      (f.tier = some .tier2ThreeToTenYearsFineOrConfiscation ∨
       f.tier = some .tier3ATenYearsUpOrLifeFineOrConfiscation ∨
       f.tier = some .tier3BLifeOrDeathAndConfiscation)) ∧
    art383ThirdParaLeniencyGate.expected { f with beforePublicProsecution := .negated } = none := by
  refine ⟨?_, ?_, ?_⟩
  · unfold art383ThirdParaLeniencyGate
    dsimp only
    cases f.beforePublicProsecution <;>
      cases f.truthfulConfession <;>
      cases f.sincereRemorse <;>
      cases art22ActiveRestitution.expected f.restitution <;>
      cases f.avoidedOrReducedHarm <;>
      cases hTier : f.tier with
      | none => simp [FactStatus.all, FactStatus.and]
      | some t => cases t <;> simp [FactStatus.all, FactStatus.and]
  · unfold art383ThirdParaLeniencyGate
    dsimp only
    cases f.beforePublicProsecution <;>
      cases f.truthfulConfession <;>
      cases f.sincereRemorse <;>
      cases art22ActiveRestitution.expected f.restitution <;>
      cases f.avoidedOrReducedHarm <;>
      cases hTier : f.tier with
      | none => simp [FactStatus.all, FactStatus.and]
      | some t => cases t <;> simp [FactStatus.all, FactStatus.and]
  · simp [art383ThirdParaLeniencyGate, FactStatus.all, FactStatus.and]

/-- 《贪污贿赂解释（二）》第23条与《法释〔2016〕9号》第18条违法所得四路径追缴充要条件及善意取得屏蔽对偶定理：
第三人善意取得阻断原物及第三人追缴而转向犯罪分子其他等值财产，非善意第三人代持保管则直接向该第三人追缴。 -/
theorem art23DetermineRecoveryMode_iff_and_bona_fide_shield (f : Art23RecoveryFacts) :
    (art23DetermineRecoveryMode.expected f = some .recoverEquivalentValueProperty ↔
      f.illicitProceedsEstablished = .established ∧
      (f.acquiredByBonaFideThirdParty = .established ∨
       f.unlocatableLostOrInseparablyMixed = .established)) ∧
    (art23DetermineRecoveryMode.expected f = some .recoverFromThirdPartyCustodian ↔
      f.illicitProceedsEstablished = .established ∧
      f.acquiredByBonaFideThirdParty = .negated ∧
      f.unlocatableLostOrInseparablyMixed = .negated ∧
      f.heldByNonBonaFideThirdPartyCustodian = .established) ∧
    (art23DetermineRecoveryMode.expected f = some .recoverConvertedPropertyOrShare ↔
      f.illicitProceedsEstablished = .established ∧
      f.acquiredByBonaFideThirdParty = .negated ∧
      f.unlocatableLostOrInseparablyMixed = .negated ∧
      f.heldByNonBonaFideThirdPartyCustodian = .negated ∧
      f.convertedToOtherAssetOrMixedShare = .established) ∧
    (art23DetermineRecoveryMode.expected f = some .recoverOriginalProperty ↔
      f.illicitProceedsEstablished = .established ∧
      f.acquiredByBonaFideThirdParty = .negated ∧
      f.unlocatableLostOrInseparablyMixed = .negated ∧
      f.heldByNonBonaFideThirdPartyCustodian = .negated ∧
      f.convertedToOtherAssetOrMixedShare = .negated) := by
  rcases f with ⟨ill, bf, lost, cust, conv⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    cases ill <;> cases bf <;> cases lost <;> cases cust <;> cases conv <;>
    simp [art23DetermineRecoveryMode, FactStatus.or]

/-! ## 四、第384条挪用公款罪、《法释〔2016〕9号》第5至6条与《贪污贿赂解释（二）》第9至10条 -/

/-- 第384条第1款明列的三类挪用公款归个人使用犯罪通道。 -/
@[legal_model, legal_non_action] inductive Art384MisappropriationPathway where
  | illegalActivity
  | forProfitActivity
  | overdueThreeMonthsUnreturned
  deriving DecidableEq, Repr

@[legal_model] def art384MisappropriationPathways :
    LegalModel (List Art384MisappropriationPathway) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 384 "1"
        "国家工作人员利用职务上的便利，挪用公款归个人使用，进行非法活动的，或者挪用公款数额较大、进行营利活动的，或者挪用公款数额较大、超过三个月未还的，是挪用公款罪，处五年以下有期徒刑或者拘役；情节严重的，处五年以上有期徒刑。挪用公款数额巨大不退还的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "挪用公款罪包含进行非法活动、数额较大进行营利活动、数额较大超过三个月未还三类法定行为通道。"
     scopeNote := "进行非法活动与进行营利活动均不受挪用时间是否满三个月的限制。" },
   [.illegalActivity, .forProfitActivity, .overdueThreeMonthsUnreturned]⟩

@[legal_model] def art384MisappropriationPathwayTerms :
    LegalModel.EnumerationMapping art384MisappropriationPathways :=
  { entries := [
      ("进行非法活动的", [.illegalActivity]),
      ("进行营利活动的", [.forProfitActivity]),
      ("超过三个月未还的", [.overdueThreeMonthsUnreturned])] }

/-- 第384条第1款规定的三档无财产刑自由刑（五年以下或拘役、五年以上有期徒刑、数额巨大不退还十年以上有期徒刑或无期徒刑）。 -/
@[legal_model, legal_non_action] inductive Art384SentencingTier where
  | upToFiveYearsOrDetention
  | fiveYearsOrMoreFixedTerm
  | tenYearsUpOrLifeForHugeUnreturned
  deriving DecidableEq, Repr

@[legal_model] def art384SentencingTiers : LegalModel (List Art384SentencingTier) :=
  ⟨{ source := art384MisappropriationPathways.reading.source
     methods := [.literal]
     conclusion := "挪用公款罪分设五年以下有期徒刑或拘役、情节严重五年以上有期徒刑、数额巨大不退还十年以上有期徒刑或无期徒刑三档，且全条不设罚金或没收财产附加刑。"
     scopeNote := "第二档‘处五年以上有期徒刑’受刑法总则第45条单罪有期徒刑15年上限约束，不得判处无期徒刑；唯有‘挪用公款数额巨大不退还’方可适用无期徒刑。" },
   [.upToFiveYearsOrDetention,
    .fiveYearsOrMoreFixedTerm,
    .tenYearsUpOrLifeForHugeUnreturned]⟩

@[legal_model] def art384SentencingTierTerms :
    LegalModel.EnumerationMapping art384SentencingTiers :=
  { entries := [
      ("处五年以下有期徒刑或者拘役", [.upToFiveYearsOrDetention]),
      ("处五年以上有期徒刑", [.fiveYearsOrMoreFixedTerm]),
      ("处十年以上有期徒刑或者无期徒刑", [.tenYearsUpOrLifeForHugeUnreturned])] }

/-- 第384条三档自由刑整月数上下限及无期徒刑许可性（`((下限整月, 单罪有期上限整月), 允许无期徒刑)`）。 -/
@[legal_model] def art384MonthBoundsAndLife :
    LegalModel (Art384SentencingTier → (Nat × Nat) × Bool) :=
  ⟨{ source := art384MisappropriationPathways.reading.source
     supporting := [⟨withinMonthBounds.reading.source, .relatedProvision, "五年、十年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一档为0至60个月（无无期），第二档为60至180个月（无无期），第三档有期徒刑为120至180个月且可处无期徒刑。"
     scopeNote := "五年以上有期徒刑与十年以上有期徒刑的单罪上限均依刑法总则第45条按15年（180个月）核定。"
     assumptions := ["1年=12个月；单罪有期徒刑上限15年=180个月。"] },
   fun
   | .upToFiveYearsOrDetention => ((0, 60), false)
   | .fiveYearsOrMoreFixedTerm => ((60, 180), false)
   | .tenYearsUpOrLifeForHugeUnreturned => ((120, 180), true)⟩

/-- 第384条第2款（及《法释〔2016〕9号》第5条第2项、第6条第2项）封闭列举的七类挪用公款罪特定款物。 -/
@[legal_model, legal_non_action] inductive Art384SpecificReliefCategory where
  | disasterRelief
  | emergencyRescue
  | floodControl
  | specialCare
  | povertyAlleviation
  | resettlement
  | generalRelief
  deriving DecidableEq, Repr

@[legal_model] def art384SpecificReliefCategories :
    LegalModel (List Art384SpecificReliefCategory) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 384 "2"
        "挪用用于救灾、抢险、防汛、优抚、扶贫、移民、救济款物归个人使用的，从重处罚。"
     methods := [.literal]
     conclusion := "挪用公款罪从重处罚特定款物法定列举为救灾、抢险、防汛、优抚、扶贫、移民、救济七类（不含贪污罪解释新增的防疫、社会捐助及一般社会保险基金开放兜底）。"
     scopeNote := "失业保险基金和下岗职工基本生活保障资金依《高检发释字〔2003〕1号》归入本款‘救济’类目；其他社保险种依《高检发释字〔2017〕1号》第2段与贪污罪严格区分。" },
   [.disasterRelief, .emergencyRescue, .floodControl, .specialCare,
    .povertyAlleviation, .resettlement, .generalRelief]⟩

@[legal_model] def art384SpecificReliefCategoryTerms :
    LegalModel.EnumerationMapping art384SpecificReliefCategories :=
  { entries := [
      ("救灾", [.disasterRelief]),
      ("抢险", [.emergencyRescue]),
      ("防汛", [.floodControl]),
      ("优抚", [.specialCare]),
      ("扶贫", [.povertyAlleviation]),
      ("移民", [.resettlement]),
      ("救济", [.generalRelief])] }

/-- 《贪污贿赂解释（二）》第9条明列的三类逃避单位监管将公款供其他单位使用方式。 -/
@[legal_model, legal_non_action] inductive Art9EvasionMethod where
  | fabricatedPaymentGrounds
  | offBookReceivables
  | otherSupervisionEvasion
  deriving DecidableEq, Repr

@[legal_model] def art9EvasionMethods : LegalModel (List Art9EvasionMethod) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 9, "1"⟩,
        "个人通过虚构付款事由或者将单位应收账款不按规定入账等逃避单位监管的方式，将公款提供给其他单位使用的，应当认定为《全国人民代表大会常务委员会关于〈中华人民共和国刑法〉第三百八十四条第一款的解释》第二项规定的“以个人名义将公款供其他单位使用”。"⟩
     methods := [.literal]
     conclusion := "个人以虚构付款事由、将单位应收账款不按规定入账或其他逃避单位监管方式把公款提供给其他单位使用的，即便形式上走单位往来，仍依法认定为‘以个人名义将公款供其他单位使用’。"
     scopeNote := "经单位合规集体决策或履行正常财务审批入账监管程序的公对公出借，不属本条逃避监管个人名义挪用。" },
   [.fabricatedPaymentGrounds, .offBookReceivables, .otherSupervisionEvasion]⟩

@[legal_model] def art9EvasionMethodTerms : LegalModel.EnumerationMapping art9EvasionMethods :=
  { entries := [
      ("虚构付款事由", [.fabricatedPaymentGrounds]),
      ("将单位应收账款不按规定入账", [.offBookReceivables]),
      ("逃避单位监管的方式", [.otherSupervisionEvasion])] }

/-- 第384条第1款“归个人使用”联读《贪污贿赂解释（二）》第9条核验事实。 -/
@[legal_model] structure Art9PersonalUseFacts where
  dateYmd : Nat
  directPersonalOrPersonalNameUse : FactStatus
  providedPublicFundsToOtherUnit : FactStatus
  evasionMethodStatus : Art9EvasionMethod → FactStatus

/-- 《贪污贿赂解释（二）》第9条“归个人使用／以个人名义供其他单位使用”认定模型：
直接供本人／他人使用或显名以个人名义供其他单位使用的直接成立；
自 `20260501` 起，虽形式上将公款提供给其他单位使用，但通过虚构付款事由、应收账款不按规定入账等逃避单位监管方式实施的，依法拟制认定成立“归个人使用”。 -/
@[legal_model] def art9PersonalUseQualification :
    LegalModel (Art9PersonalUseFacts → FactStatus) :=
  ⟨{ source := art9EvasionMethods.reading.source
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "2026年5月1日施行日锚点。"⟩,
       ⟨art384MisappropriationPathways.reading.source, .relatedProvision,
        "服务于刑法第384条第1款‘挪用公款归个人使用’要件认定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "直接归个人（或显名个人名义）使用，或者在2026-05-01后以逃避单位监管方式将公款提供给其他单位使用的，均满足第384条第1款‘挪用公款归个人使用’要件。"
     scopeNote := "在早于20260501的基准日下，若无直接个人使用／显名个人名义事实而仅存在逃避监管向单位提供情形，保持返回 .undetermined 待按旧解释个案审查。"
     assumptions := ["日期以YYYYMMDD整数计。"]
     externalFacts := ["基准日期、公款实际使用流向、财务入账与付款事由真实性及是否逃避单位监管。"] },
   fun f =>
     let anyEvasion :=
       (f.evasionMethodStatus .fabricatedPaymentGrounds).or
         ((f.evasionMethodStatus .offBookReceivables).or
           (f.evasionMethodStatus .otherSupervisionEvasion))
     let rawEvasionToUnit := f.providedPublicFundsToOtherUnit.and anyEvasion
     let deemedByArt9 :=
       if f.dateYmd < 20260501 then
         if rawEvasionToUnit = .negated then .negated else .undetermined
       else
         rawEvasionToUnit
     f.directPersonalOrPersonalNameUse.or deemedByArt9⟩

/-- 《贪污贿赂解释（二）》第10条“挪用公款数额巨大不退还”核验输入事实：
`courtElectsNonRecognitionOnExOfficioRecovery` 表征第10条第2句“可以不认定”之司法裁量决定（`.established` 裁量不认定、`.negated` 裁量仍予认定、`.undetermined` 裁量未决）。 -/
@[legal_model] structure Art10HugeUnreturnedFacts where
  pathway : Art384MisappropriationPathway
  amountFen : Nat
  cannotReturnBeforeProsecutionObjective : FactStatus
  recoveredExOfficioBeforeProsecution : FactStatus
  courtElectsNonRecognitionOnExOfficioRecovery : FactStatus

/-- 《贪污贿赂解释（二）》第10条联读《法释〔2016〕9号》第5、6条“挪用公款数额巨大不退还”及依职权追回裁量不认定模型：
返回 `("挪用公款数额巨大不退还"成立状态, 量刑须区分依职权追回与被告人自行退还标记)`：
1. 首先须达对应通道“数额巨大”门槛（进行非法活动 `300_000_000` 分 = 300万元；进行营利活动或超三月未还 `500_000_000` 分 = 500万元）；未达数额巨大恒返回 `(.negated, false)`；
2. 达数额巨大时，先核验“因客观原因在提起公诉前不能退还”：否定返回 `(.negated, false)`，待核恒保持 `(.undetermined, false)`（不得在前提待核时径行输出否定）；
3. 达数额巨大且客观不能退还已确证：
   - 提起公诉前办案机关**未**依职权追回（`.negated`） → 应当认定 `(.established, false)`；
   - 是否依职权追回待核（`.undetermined`） → 保持待核 `(.undetermined, false)`；
   - 提起公诉前办案机关**依照职权将公款追回**（`.established`） → 依第10条第2句“可以不认定”，置区分标记 `true` 并依 `courtElectsNonRecognitionOnExOfficioRecovery` 区分裁量不认定（`(.negated, true)`）、裁量仍认定（`(.established, true)`）与裁量未决（`(.undetermined, true)`）。 -/
@[legal_model] def art10HugeUnreturnedStatus :
    LegalModel (Art10HugeUnreturnedFacts → FactStatus × Bool) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 10, "1"⟩,
        "挪用公款数额巨大，因客观原因在提起公诉前不能退还的，应当认定为刑法第三百八十四条规定的“挪用公款数额巨大不退还”。在提起公诉前办案机关依照职权将公款追回的，可以不认定为“挪用公款数额巨大不退还”，但是量刑时应当考虑其与被告人自己退还情形的区别。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 5, "1"⟩,
        "挪用公款归个人使用，进行非法活动，数额在三万元以上的，应当依照刑法第三百八十四条的规定以挪用公款罪追究刑事责任；数额在三百万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额巨大”。具有下列情形之一的，应当认定为刑法第三百八十四条第一款规定的“情节严重”："⟩,
        .authoritativeInterpretation, "非法活动通道‘数额巨大’起点为300万元（300,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1"⟩,
        "挪用公款归个人使用，进行营利活动或者超过三个月未还，数额在五万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额较大”；数额在五百万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额巨大”。具有下列情形之一的，应当认定为刑法第三百八十四条第一款规定的“情节严重”："⟩,
        .authoritativeInterpretation, "营利活动与超过三个月未还通道‘数额巨大’起点为500万元（500,000,000分）。"⟩,
       ⟨art384MisappropriationPathways.reading.source, .relatedProvision,
        "刑法第384条第1款‘挪用公款数额巨大不退还的，处十年以上有期徒刑或者无期徒刑’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "‘挪用公款数额巨大不退还’以300万元（非法活动）或500万元（营利／超三月未还）及提起公诉前因客观原因不能退还为前提；未被办案机关依职权追回的应当认定，在提起公诉前由办案机关依职权追回的‘可以不认定’（属司法机关个案裁量，区分裁量不认定、仍予认定与裁量未决，且量刑须与自行退还相区分）；客观不能退还前提待核时保持待定。"
     scopeNote := "第10条第2句采用授权性措辞‘可以不认定’，故通过 `courtElectsNonRecognitionOnExOfficioRecovery` 保留司法机关个案裁量，不将依职权追回固化为必然排除；有能力退还而拒不退还或携款潜逃（主观转化为非法占有目的）的，依司法解释转按第382、383条贪污罪定罪处罚，不属本条范畴。"
     assumptions := ["金额以人民币整数分（1元=100分）计。"]
     externalFacts := ["行为通道、挪用金额、提起公诉前是否因客观原因不能退还、办案机关是否在提起公诉前依职权追回公款，以及司法机关是否依第10条第2句裁量不认定。"] },
   fun f =>
     let hugeFloor :=
       match f.pathway with
       | .illegalActivity => 300_000_000
       | .forProfitActivity | .overdueThreeMonthsUnreturned => 500_000_000
     if f.amountFen < hugeFloor then (.negated, false)
     else
       match f.cannotReturnBeforeProsecutionObjective with
       | .negated => (.negated, false)
       | .undetermined => (.undetermined, false)
       | .established =>
         match f.recoveredExOfficioBeforeProsecution with
         | .negated => (.established, false)
         | .undetermined => (.undetermined, false)
         | .established =>
           match f.courtElectsNonRecognitionOnExOfficioRecovery with
           | .established => (.negated, true)
           | .negated => (.established, true)
           | .undetermined => (.undetermined, true)⟩

/-- 第384条单一行为通道量刑核定输入结构。 -/
@[legal_model] structure Art384PathwayInput where
  pathway : Art384MisappropriationPathway
  amountFen : Nat
  involvesArt384SpecificRelief : FactStatus
  unreturnedAtAssessment : FactStatus
  otherSeriousCircumstances : FactStatus
  cannotReturnBeforeProsecutionObjective : FactStatus
  recoveredExOfficioBeforeProsecution : FactStatus
  courtElectsNonRecognitionOnExOfficioRecovery : FactStatus

/-- 《法释〔2016〕9号》第5、6条联读《贪污贿赂解释（二）》第10条的单一通道三档量刑模型：
1. **进行非法活动**（第5条）：
   - 入罪起点：`3_000_000` 分（3万元）；
   - “情节严重”（升第二档五年以上）：`100_000_000 ≤ fen`（100万元以上），或 `50_000_000 ≤ fen`（50万元以上）且属七类特定款物／不退还，或具其他严重情节；
   - “数额巨大不退还”（升第三档十年以上或无期）：`300_000_000 ≤ fen`（300万元以上）且满足 `art10HugeUnreturnedStatus = .established`；
2. **进行营利活动／超过三个月未还**（第6条）：
   - 入罪起点（“数额较大”）：`5_000_000` 分（5万元）；
   - “情节严重”（升第二档五年以上）：`200_000_000 ≤ fen`（200万元以上），或 `100_000_000 ≤ fen`（100万元以上）且属七类特定款物／不退还，或具其他严重情节；
   - “数额巨大不退还”（升第三档十年以上或无期）：`500_000_000 ≤ fen`（500万元以上）且满足 `art10HugeUnreturnedStatus = .established`。 -/
@[legal_model] def art384SinglePathwayTier :
    LegalModel (Art384PathwayInput → Option Art384SentencingTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 5, "1"⟩,
        "挪用公款归个人使用，进行非法活动，数额在三万元以上的，应当依照刑法第三百八十四条的规定以挪用公款罪追究刑事责任；数额在三百万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额巨大”。具有下列情形之一的，应当认定为刑法第三百八十四条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 5, "1.1"⟩,
        "（一）挪用公款数额在一百万元以上的；"⟩,
        .relatedProvision, "非法活动纯数额100万元情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 5, "1.2"⟩,
        "（二）挪用救灾、抢险、防汛、优抚、扶贫、移民、救济特定款物，数额在五十万元以上不满一百万元的；"⟩,
        .relatedProvision, "非法活动挪用七类特定款物50万元以上情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 5, "1.3"⟩,
        "（三）挪用公款不退还，数额在五十万元以上不满一百万元的；"⟩,
        .relatedProvision, "非法活动挪用公款不退还50万元以上情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 5, "1.4"⟩,
        "（四）其他严重的情节。"⟩,
        .relatedProvision, "非法活动其他严重情节。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1"⟩,
        "挪用公款归个人使用，进行营利活动或者超过三个月未还，数额在五万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额较大”；数额在五百万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额巨大”。具有下列情形之一的，应当认定为刑法第三百八十四条第一款规定的“情节严重”："⟩,
        .authoritativeInterpretation, "营利活动与超三月未还5万元入罪、500万元数额巨大。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1.1"⟩,
        "（一）挪用公款数额在二百万元以上的；"⟩,
        .relatedProvision, "营利或超三月未还纯数额200万元情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1.2"⟩,
        "（二）挪用救灾、抢险、防汛、优抚、扶贫、移民、救济特定款物，数额在一百万元以上不满二百万元的；"⟩,
        .relatedProvision, "营利或超三月未还挪用七类特定款物100万元以上情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1.3"⟩,
        "（三）挪用公款不退还，数额在一百万元以上不满二百万元的；"⟩,
        .relatedProvision, "营利或超三月未还挪用公款不退还100万元以上情节严重。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 6, "1.4"⟩,
        "（四）其他严重的情节。"⟩,
        .relatedProvision, "营利或超三月未还其他严重情节。"⟩,
       ⟨art10HugeUnreturnedStatus.reading.source, .authoritativeInterpretation,
        "挪用公款数额巨大不退还的诉前客观不能退还标准与依职权追回排除规则。"⟩,
       ⟨art384MisappropriationPathways.reading.source, .relatedProvision, "刑法第384条第1款三档法定刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "非法活动按3万／（50万特定款物或不退还；100万纯数额）／300万巨大不退还定三档；营利与超三月未还按5万／（100万特定款物或不退还；200万纯数额）／500万巨大不退还定三档；升级事实未决时失败关闭返回none。"
     scopeNote := "低于该通道入罪门槛时恒返回 none。"
     assumptions := ["金额以人民币整数分（1元=100分）计。"] },
   fun inp =>
     let (entryFen, halfSeriousFen, fullSeriousFen) :=
       match inp.pathway with
       | .illegalActivity => (3_000_000, 50_000_000, 100_000_000)
       | .forProfitActivity | .overdueThreeMonthsUnreturned =>
         (5_000_000, 100_000_000, 200_000_000)
     if inp.amountFen < entryFen then none
     else
       let hugeUnret :=
         (art10HugeUnreturnedStatus.expected {
           pathway := inp.pathway
           amountFen := inp.amountFen
           cannotReturnBeforeProsecutionObjective := inp.cannotReturnBeforeProsecutionObjective
           recoveredExOfficioBeforeProsecution := inp.recoveredExOfficioBeforeProsecution
           courtElectsNonRecognitionOnExOfficioRecovery := inp.courtElectsNonRecognitionOnExOfficioRecovery
         }).1
       match hugeUnret with
       | .established => some .tenYearsUpOrLifeForHugeUnreturned
       | .undetermined => none
       | .negated =>
         let fullAmtSerious : FactStatus :=
           if fullSeriousFen ≤ inp.amountFen then .established else .negated
         let halfAmtSerious : FactStatus :=
           if halfSeriousFen ≤ inp.amountFen then
             inp.involvesArt384SpecificRelief.or inp.unreturnedAtAssessment
           else .negated
         let serious := fullAmtSerious.or (halfAmtSerious.or inp.otherSeriousCircumstances)
         match serious with
         | .established => some .fiveYearsOrMoreFixedTerm
         | .negated => some .upToFiveYearsOrDetention
         | .undetermined => none⟩

/-- 多通道并存时取较高法定刑档位的归并函数。 -/
@[legal_model] def maxArt384Tier
    (t₁ t₂ : Option Art384SentencingTier) : Option Art384SentencingTier :=
  match t₁, t₂ with
  | some .tenYearsUpOrLifeForHugeUnreturned, _
  | _, some .tenYearsUpOrLifeForHugeUnreturned => some .tenYearsUpOrLifeForHugeUnreturned
  | some .fiveYearsOrMoreFixedTerm, _
  | _, some .fiveYearsOrMoreFixedTerm => some .fiveYearsOrMoreFixedTerm
  | some .upToFiveYearsOrDetention, _
  | _, some .upToFiveYearsOrDetention => some .upToFiveYearsOrDetention
  | none, none => none

/-- 第384条全案核验输入事实。 -/
@[legal_model] structure Art384Facts where
  art93Subject : Art93SubjectFacts
  usedOfficeConvenience : FactStatus
  personalUse : Art9PersonalUseFacts
  forIllegalActivity : FactStatus
  forProfitActivity : FactStatus
  exceededThreeMonthsUnreturned : FactStatus
  specificReliefStatus : Art384SpecificReliefCategory → FactStatus
  unreturnedAtAssessment : FactStatus
  otherSeriousCircumstances : FactStatus
  cannotReturnBeforeProsecutionObjective : FactStatus
  recoveredExOfficioBeforeProsecution : FactStatus
  courtElectsNonRecognitionOnExOfficioRecovery : FactStatus
  amountFen : Nat

/-- 第384条综合评估输出结构。 -/
@[legal_model] structure Art384Outcome where
  conviction : FactStatus
  tier : Option Art384SentencingTier
  heavierPunishmentForSpecificRelief : FactStatus
  distinguishExOfficioRecoveryFromSelfReturn : Bool
  deriving DecidableEq, Repr

/-- 核验涉案公款是否属于第384条第2款封闭列举的七类特定款物。 -/
@[legal_model] def art384SpecificReliefAny (f : Art384Facts) : FactStatus :=
  (f.specificReliefStatus .disasterRelief).or
    ((f.specificReliefStatus .emergencyRescue).or
      ((f.specificReliefStatus .floodControl).or
        ((f.specificReliefStatus .specialCare).or
          ((f.specificReliefStatus .povertyAlleviation).or
            ((f.specificReliefStatus .resettlement).or
              (f.specificReliefStatus .generalRelief))))))

/-- 第384条第1、2款联读《法释〔2016〕9号》第5、6条及《贪污贿赂解释（二）》第9、10条综合定罪量刑模型：
- 严格要求第93条国家工作人员身份（仅具第382条第2款受委托身份而非国家工作人员者不构成挪用公款罪）；
- 核验利用职务便利与“归个人使用”（含第9条逃避单位监管向其他单位提供公款拟制）；
- 支持三通道并存按最高已确证刑档处断，未决通道潜在刑档更高时刑档失败关闭返回 `none`；
- 涉及第384条第2款七类特定款物归个人使用构成犯罪时，同步输出 `heavierPunishmentForSpecificRelief = .established`（从重处罚）；
- 因办案机关在提起公诉前依职权追回公款而排除“挪用公款数额巨大不退还”时，输出 `distinguishExOfficioRecoveryFromSelfReturn = true`。 -/
@[legal_model] def art384Evaluation : LegalModel (Art384Facts → Art384Outcome) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 6, "1"⟩,
        "挪用公款归个人使用，进行营利活动或者超过三个月未还，数额在五万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额较大”；数额在五百万元以上的，应当认定为刑法第三百八十四条第一款规定的“数额巨大”。具有下列情形之一的，应当认定为刑法第三百八十四条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨art384MisappropriationPathways.reading.source, .relatedProvision,
        "刑法第384条第1款主体、三通道构成与三档法定刑。"⟩,
       ⟨art384SpecificReliefCategories.reading.source, .relatedProvision,
        "刑法第384条第2款挪用七类特定款物归个人使用从重处罚。"⟩,
       ⟨art384SinglePathwayTier.reading.source, .authoritativeInterpretation,
        "非法活动通道3万／100万（50万）／300万标准。"⟩,
       ⟨art9EvasionMethods.reading.source, .authoritativeInterpretation,
        "《解释（二）》第9条逃避单位监管供其他单位使用认定为以个人名义。"⟩,
       ⟨art10HugeUnreturnedStatus.reading.source, .authoritativeInterpretation,
        "《解释（二）》第10条诉前客观不能退还与依职权追回区分规则。"⟩,
       ⟨art93StateFunctionaryCategories.reading.source, .relatedProvision, "第93条第1款国家工作人员主体。"⟩,
       ⟨art93QualifiesAsStateFunctionary.reading.source, .relatedProvision, "第93条第2款准国家工作人员主体。"⟩]
     methods := [.literal, .systematic]
     conclusion := "挪用公款罪以第93条国家工作人员身份、职务便利及归个人使用（含逃避监管供其他单位使用）为共同前提，按三通道数额与情节选定最高法定刑档，并叠加第2款七类特定款物从重处罚与第10条依职权追回量刑区分标记。"
     scopeNote := "不具有第93条国家工作人员身份的受委托管理经营国有财产人员挪用资金构成犯罪的，另依第272条第1款挪用资金罪处理，不构成本条挪用公款罪。"
     assumptions := ["金额以人民币整数分（1元=100分）计。"]
     externalFacts := ["第93条公务身份、职务便利与个人使用／逃避监管事实、三类用途／期限事实、七类特定款物属性、诉前退还或追回状态及涉案金额。"] },
   fun f =>
     let baseCore := FactStatus.all [
       art93QualifiesAsStateFunctionary.expected f.art93Subject,
       f.usedOfficeConvenience,
       art9PersonalUseQualification.expected f.personalUse]
     match baseCore with
     | .negated => ⟨.negated, none, .negated, false⟩
     | .undetermined => ⟨.undetermined, none, .undetermined, false⟩
     | .established =>
       let specRelief := art384SpecificReliefAny f
       let mkInp (p : Art384MisappropriationPathway) : Art384PathwayInput := {
         pathway := p
         amountFen := f.amountFen
         involvesArt384SpecificRelief := specRelief
         unreturnedAtAssessment := f.unreturnedAtAssessment
         otherSeriousCircumstances := f.otherSeriousCircumstances
         cannotReturnBeforeProsecutionObjective := f.cannotReturnBeforeProsecutionObjective
         recoveredExOfficioBeforeProsecution := f.recoveredExOfficioBeforeProsecution
         courtElectsNonRecognitionOnExOfficioRecovery := f.courtElectsNonRecognitionOnExOfficioRecovery
       }
       let cIll : FactStatus :=
         if 3_000_000 ≤ f.amountFen then f.forIllegalActivity else .negated
       let cProf : FactStatus :=
         if 5_000_000 ≤ f.amountFen then f.forProfitActivity else .negated
       let cOver : FactStatus :=
         if 5_000_000 ≤ f.amountFen then f.exceededThreeMonthsUnreturned else .negated
       let conv := cIll.or (cProf.or cOver)
       if conv = .established then
         let tIll :=
           if f.forIllegalActivity = .established then
             art384SinglePathwayTier.expected (mkInp .illegalActivity)
           else none
         let tProf :=
           if f.forProfitActivity = .established then
             art384SinglePathwayTier.expected (mkInp .forProfitActivity)
           else none
         let tOver :=
           if f.exceededThreeMonthsUnreturned = .established then
             art384SinglePathwayTier.expected (mkInp .overdueThreeMonthsUnreturned)
           else none
         let estTier := maxArt384Tier tIll (maxArt384Tier tProf tOver)
         let potIll :=
           if f.forIllegalActivity = .negated then none
           else art384SinglePathwayTier.expected (mkInp .illegalActivity)
         let potProf :=
           if f.forProfitActivity = .negated then none
           else art384SinglePathwayTier.expected (mkInp .forProfitActivity)
         let potOver :=
           if f.exceededThreeMonthsUnreturned = .negated then none
           else art384SinglePathwayTier.expected (mkInp .overdueThreeMonthsUnreturned)
         let potUnresolved :=
           (f.forIllegalActivity = .established ∧ tIll.isNone) ∨
           (f.forProfitActivity = .established ∧ tProf.isNone) ∨
           (f.exceededThreeMonthsUnreturned = .established ∧ tOver.isNone) ∨
           (f.forIllegalActivity = .undetermined ∧ 3_000_000 ≤ f.amountFen ∧ potIll.isNone) ∨
           (f.forProfitActivity = .undetermined ∧ 5_000_000 ≤ f.amountFen ∧ potProf.isNone) ∨
           (f.exceededThreeMonthsUnreturned = .undetermined ∧ 5_000_000 ≤ f.amountFen ∧ potOver.isNone)
         let maxPotTier := maxArt384Tier potIll (maxArt384Tier potProf potOver)
         let finalTier :=
           if potUnresolved then none
           else if estTier = maxPotTier then estTier
           else none
         let exOfficioFlag :=
           (f.forIllegalActivity = .established ∧
             (art10HugeUnreturnedStatus.expected {
               pathway := .illegalActivity
               amountFen := f.amountFen
               cannotReturnBeforeProsecutionObjective := f.cannotReturnBeforeProsecutionObjective
               recoveredExOfficioBeforeProsecution := f.recoveredExOfficioBeforeProsecution
               courtElectsNonRecognitionOnExOfficioRecovery := f.courtElectsNonRecognitionOnExOfficioRecovery }).2) ||
           ((f.forProfitActivity = .established ∨ f.exceededThreeMonthsUnreturned = .established) ∧
             (art10HugeUnreturnedStatus.expected {
               pathway := .forProfitActivity
               amountFen := f.amountFen
               cannotReturnBeforeProsecutionObjective := f.cannotReturnBeforeProsecutionObjective
               recoveredExOfficioBeforeProsecution := f.recoveredExOfficioBeforeProsecution
               courtElectsNonRecognitionOnExOfficioRecovery := f.courtElectsNonRecognitionOnExOfficioRecovery }).2)
         ⟨.established, finalTier, specRelief, exOfficioFlag⟩
       else
         ⟨conv, none, .negated, false⟩⟩

/-! ### 第四节定理群（第384条及2016解释第5–6条、2026解释（二）第9–10条） -/

/-- 第384条三档自由刑整月数上下限、无期徒刑专属第三档及 ±1 月边界核验定理。 -/
theorem art384MonthBoundsAndLife_edges :
    art384MonthBoundsAndLife.expected .upToFiveYearsOrDetention = ((0, 60), false) ∧
    art384MonthBoundsAndLife.expected .fiveYearsOrMoreFixedTerm = ((60, 180), false) ∧
    art384MonthBoundsAndLife.expected .tenYearsUpOrLifeForHugeUnreturned = ((120, 180), true) ∧
    withinMonthBounds.expected (0, 60) 0 = true ∧
    withinMonthBounds.expected (0, 60) 60 = true ∧
    withinMonthBounds.expected (0, 60) 61 = false ∧
    withinMonthBounds.expected (60, 180) 59 = false ∧
    withinMonthBounds.expected (60, 180) 60 = true ∧
    withinMonthBounds.expected (60, 180) 180 = true ∧
    withinMonthBounds.expected (60, 180) 181 = false ∧
    withinMonthBounds.expected (120, 180) 119 = false ∧
    withinMonthBounds.expected (120, 180) 120 = true ∧
    withinMonthBounds.expected (120, 180) 180 = true ∧
    withinMonthBounds.expected (120, 180) 181 = false := by
  decide

/-- 《贪污贿赂解释（二）》第9条逃避单位监管向其他单位提供公款视为“以个人名义／归个人使用”充要刻画与日期边界定理。 -/
theorem art9PersonalUseQualification_evasion_deemed_iff (f : Art9PersonalUseFacts) :
    (art9PersonalUseQualification.expected f = .established ↔
      f.directPersonalOrPersonalNameUse = .established ∨
      (20260501 ≤ f.dateYmd ∧
       f.providedPublicFundsToOtherUnit = .established ∧
       (f.evasionMethodStatus .fabricatedPaymentGrounds = .established ∨
        f.evasionMethodStatus .offBookReceivables = .established ∨
        f.evasionMethodStatus .otherSupervisionEvasion = .established))) ∧
    art9PersonalUseQualification.expected
      ⟨20260500, .negated, .established,
       fun m => if m = .offBookReceivables then .established else .negated⟩ = .undetermined ∧
    art9PersonalUseQualification.expected
      ⟨20260501, .negated, .established,
       fun m => if m = .offBookReceivables then .established else .negated⟩ = .established ∧
    art9PersonalUseQualification.expected
      ⟨20260501, .negated, .established, fun _ => .negated⟩ = .negated := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold art9PersonalUseQualification
  dsimp only
  by_cases hd : f.dateYmd < 20260501
  · have hNotGe : ¬(20260501 ≤ f.dateYmd) := by omega
    cases f.directPersonalOrPersonalNameUse <;>
      cases f.providedPublicFundsToOtherUnit <;>
      cases f.evasionMethodStatus .fabricatedPaymentGrounds <;>
      cases f.evasionMethodStatus .offBookReceivables <;>
      cases f.evasionMethodStatus .otherSupervisionEvasion <;>
      simp [hd, hNotGe, FactStatus.and, FactStatus.or]
  · have hGe : 20260501 ≤ f.dateYmd := by omega
    cases f.directPersonalOrPersonalNameUse <;>
      cases f.providedPublicFundsToOtherUnit <;>
      cases f.evasionMethodStatus .fabricatedPaymentGrounds <;>
      cases f.evasionMethodStatus .offBookReceivables <;>
      cases f.evasionMethodStatus .otherSupervisionEvasion <;>
      simp [hd, hGe, FactStatus.and, FactStatus.or]

/-- 《贪污贿赂解释（二）》第10条“挪用公款数额巨大不退还”与办案机关依职权诉前追回“可以不认定”裁量全称充要定理：
1. 达数额巨大且因客观原因诉前不能退还、未经依职权追回时，应当认定 `(.established, false)`；
2. 达数额巨大且客观不能退还前提已核、办案机关在提起公诉前依职权追回时，置区分标记 `true`，并依第10条第2句“可以不认定”裁量位精确区分：
   - 裁量不认定（`.established`） → `(.negated, true)`；
   - 裁量仍认定（`.negated`） → `(.established, true)`；
   - 裁量未决（`.undetermined`） → `(.undetermined, true)`；
3. 当客观不能退还前提待核（`.undetermined`）时，即使依职权追回已核亦恒保持待定 `(.undetermined, false)`，绝不径行输出否定。 -/
theorem art10HugeUnreturnedStatus_ex_officio_exclusion_iff
    (f : Art10HugeUnreturnedFacts) :
    (art10HugeUnreturnedStatus.expected f = (.established, false) ↔
      ((f.pathway = .illegalActivity ∧ 300_000_000 ≤ f.amountFen) ∨
       (f.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ f.amountFen)) ∧
      f.cannotReturnBeforeProsecutionObjective = .established ∧
      f.recoveredExOfficioBeforeProsecution = .negated) ∧
    (art10HugeUnreturnedStatus.expected f = (.negated, true) ↔
      ((f.pathway = .illegalActivity ∧ 300_000_000 ≤ f.amountFen) ∨
       (f.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ f.amountFen)) ∧
      f.cannotReturnBeforeProsecutionObjective = .established ∧
      f.recoveredExOfficioBeforeProsecution = .established ∧
      f.courtElectsNonRecognitionOnExOfficioRecovery = .established) ∧
    (art10HugeUnreturnedStatus.expected f = (.established, true) ↔
      ((f.pathway = .illegalActivity ∧ 300_000_000 ≤ f.amountFen) ∨
       (f.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ f.amountFen)) ∧
      f.cannotReturnBeforeProsecutionObjective = .established ∧
      f.recoveredExOfficioBeforeProsecution = .established ∧
      f.courtElectsNonRecognitionOnExOfficioRecovery = .negated) ∧
    (art10HugeUnreturnedStatus.expected f = (.undetermined, true) ↔
      ((f.pathway = .illegalActivity ∧ 300_000_000 ≤ f.amountFen) ∨
       (f.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ f.amountFen)) ∧
      f.cannotReturnBeforeProsecutionObjective = .established ∧
      f.recoveredExOfficioBeforeProsecution = .established ∧
      f.courtElectsNonRecognitionOnExOfficioRecovery = .undetermined) ∧
    (((f.pathway = .illegalActivity ∧ 300_000_000 ≤ f.amountFen) ∨
      (f.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ f.amountFen)) →
      f.cannotReturnBeforeProsecutionObjective = .undetermined →
      art10HugeUnreturnedStatus.expected f = (.undetermined, false)) := by
  rcases f with ⟨p, amt, obj, recov, elect⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold art10HugeUnreturnedStatus; dsimp only; cases p
    · by_cases h300 : amt < 300_000_000
      · simp [h300]; omega
      · have hGe : 300_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h300, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
  · unfold art10HugeUnreturnedStatus; dsimp only; cases p
    · by_cases h300 : amt < 300_000_000
      · simp [h300]; omega
      · have hGe : 300_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h300, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
  · unfold art10HugeUnreturnedStatus; dsimp only; cases p
    · by_cases h300 : amt < 300_000_000
      · simp [h300]; omega
      · have hGe : 300_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h300, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
  · unfold art10HugeUnreturnedStatus; dsimp only; cases p
    · by_cases h300 : amt < 300_000_000
      · simp [h300]; omega
      · have hGe : 300_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h300, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
    · by_cases h500 : amt < 500_000_000
      · simp [h500]; omega
      · have hGe : 500_000_000 ≤ amt := by omega
        cases obj <;> cases recov <;> cases elect <;> simp [h500, hGe]
  · intro hHuge hObj
    unfold art10HugeUnreturnedStatus; dsimp only at hHuge hObj ⊢; subst hObj; cases p
    · have : ¬ amt < 300_000_000 := by rcases hHuge with ⟨_, h⟩ | ⟨hne, _⟩; omega; exact absurd rfl hne
      simp [this]
    · have : ¬ amt < 500_000_000 := by rcases hHuge with ⟨h, _⟩ | ⟨_, h⟩; cases h; omega
      simp [this]
    · have : ¬ amt < 500_000_000 := by rcases hHuge with ⟨h, _⟩ | ⟨_, h⟩; cases h; omega
      simp [this]

/-- 《法释〔2016〕9号》第5、6条联读《贪污贿赂解释（二）》第10条三通道三档完整充要刻画与全部八个数额分界点 ±1 分边界定理。 -/
theorem art384SinglePathwayTier_iff_and_fen_boundaries (inp : Art384PathwayInput) :
    (art384SinglePathwayTier.expected inp = some .tenYearsUpOrLifeForHugeUnreturned ↔
      ((inp.pathway = .illegalActivity ∧ 300_000_000 ≤ inp.amountFen) ∨
       (inp.pathway ≠ .illegalActivity ∧ 500_000_000 ≤ inp.amountFen)) ∧
      inp.cannotReturnBeforeProsecutionObjective = .established ∧
      (inp.recoveredExOfficioBeforeProsecution = .negated ∨
       (inp.recoveredExOfficioBeforeProsecution = .established ∧
        inp.courtElectsNonRecognitionOnExOfficioRecovery = .negated))) ∧
    (art384SinglePathwayTier.expected inp = some .fiveYearsOrMoreFixedTerm ↔
      (art10HugeUnreturnedStatus.expected
        ⟨inp.pathway, inp.amountFen, inp.cannotReturnBeforeProsecutionObjective,
         inp.recoveredExOfficioBeforeProsecution, inp.courtElectsNonRecognitionOnExOfficioRecovery⟩).1 = .negated ∧
      ((inp.pathway = .illegalActivity ∧ 3_000_000 ≤ inp.amountFen ∧
        (100_000_000 ≤ inp.amountFen ∨
         (50_000_000 ≤ inp.amountFen ∧
          (inp.involvesArt384SpecificRelief = .established ∨
           inp.unreturnedAtAssessment = .established)) ∨
         inp.otherSeriousCircumstances = .established)) ∨
       (inp.pathway ≠ .illegalActivity ∧ 5_000_000 ≤ inp.amountFen ∧
        (200_000_000 ≤ inp.amountFen ∨
         (100_000_000 ≤ inp.amountFen ∧
          (inp.involvesArt384SpecificRelief = .established ∨
           inp.unreturnedAtAssessment = .established)) ∨
         inp.otherSeriousCircumstances = .established)))) ∧
    -- 非法活动：3万、50万（特定款物／不退还）、100万（纯数额）、300万（巨大不退还 vs 依职权追回三态裁量与前提待核）±1 分
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 2_999_999, .negated, .negated, .negated, .negated, .negated, .negated⟩ = none ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 3_000_000, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 49_999_999, .established, .negated, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 50_000_000, .established, .negated, .negated, .negated, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 99_999_999, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 100_000_000, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 299_999_999, .negated, .established, .negated, .established, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 300_000_000, .negated, .established, .negated, .established, .negated, .negated⟩ =
      some .tenYearsUpOrLifeForHugeUnreturned ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 300_000_000, .negated, .established, .negated, .established, .established, .established⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 300_000_000, .negated, .established, .negated, .established, .established, .negated⟩ =
      some .tenYearsUpOrLifeForHugeUnreturned ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 300_000_000, .negated, .established, .negated, .established, .established, .undetermined⟩ =
      none ∧
    art384SinglePathwayTier.expected
      ⟨.illegalActivity, 300_000_000, .negated, .established, .negated, .undetermined, .established, .established⟩ =
      none ∧
    -- 营利活动／超过三个月未还：5万、100万（特定款物／不退还）、200万（纯数额）、500万（巨大不退还 vs 依职权追回裁量）±1 分
    art384SinglePathwayTier.expected
      ⟨.forProfitActivity, 4_999_999, .negated, .negated, .negated, .negated, .negated, .negated⟩ = none ∧
    art384SinglePathwayTier.expected
      ⟨.forProfitActivity, 5_000_000, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.overdueThreeMonthsUnreturned, 99_999_999, .negated, .established, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.overdueThreeMonthsUnreturned, 100_000_000, .negated, .established, .negated, .negated, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.forProfitActivity, 199_999_999, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .upToFiveYearsOrDetention ∧
    art384SinglePathwayTier.expected
      ⟨.forProfitActivity, 200_000_000, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.overdueThreeMonthsUnreturned, 499_999_999, .negated, .established, .negated, .established, .negated, .negated⟩ =
      some .fiveYearsOrMoreFixedTerm ∧
    art384SinglePathwayTier.expected
      ⟨.overdueThreeMonthsUnreturned, 500_000_000, .negated, .established, .negated, .established, .negated, .negated⟩ =
      some .tenYearsUpOrLifeForHugeUnreturned ∧
    art384SinglePathwayTier.expected
      ⟨.overdueThreeMonthsUnreturned, 500_000_000, .negated, .established, .negated, .established, .established, .established⟩ =
      some .fiveYearsOrMoreFixedTerm := by
  refine ⟨?_, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rcases inp with ⟨p, amt, spec, unret, oth, obj, recov, elect⟩
    unfold art384SinglePathwayTier art10HugeUnreturnedStatus
    dsimp only
    cases p
    · by_cases h3 : amt < 3_000_000
      · simp [h3]; omega
      · by_cases h300 : amt < 300_000_000
        · simp [h3, h300]
          constructor
          · intro h
            split at h <;> simp at h
          · omega
        · have hGe : 300_000_000 ≤ amt := by omega
          cases obj <;> cases recov <;> cases elect <;> simp [h3, h300, hGe]
          all_goals (try split <;> simp)
    · by_cases h5 : amt < 5_000_000
      · simp [h5]; omega
      · by_cases h500 : amt < 500_000_000
        · simp [h5, h500]
          constructor
          · intro h
            split at h <;> simp at h
          · omega
        · have hGe : 500_000_000 ≤ amt := by omega
          cases obj <;> cases recov <;> cases elect <;> simp [h5, h500, hGe]
          all_goals (try split <;> simp)
    · by_cases h5 : amt < 5_000_000
      · simp [h5]; omega
      · by_cases h500 : amt < 500_000_000
        · simp [h5, h500]
          constructor
          · intro h
            split at h <;> simp at h
          · omega
        · have hGe : 500_000_000 ≤ amt := by omega
          cases obj <;> cases recov <;> cases elect <;> simp [h5, h500, hGe]
          all_goals (try split <;> simp)
  · rcases inp with ⟨p, amt, spec, unret, oth, obj, recov, elect⟩
    unfold art384SinglePathwayTier
    dsimp only
    cases p
    · by_cases h3 : amt < 3_000_000
      · simp [h3]; omega
      · have hGe3 : 3_000_000 ≤ amt := by omega
        cases (art10HugeUnreturnedStatus.expected ⟨.illegalActivity, amt, obj, recov, elect⟩).1
        · simp [h3]
        · by_cases h100 : 100_000_000 ≤ amt <;>
            by_cases h50 : 50_000_000 ≤ amt <;>
            cases spec <;> cases unret <;> cases oth <;>
            simp [h3, hGe3, h100, h50, FactStatus.or]
        · simp [h3]
    · by_cases h5 : amt < 5_000_000
      · simp [h5]; omega
      · have hGe5 : 5_000_000 ≤ amt := by omega
        cases (art10HugeUnreturnedStatus.expected ⟨.forProfitActivity, amt, obj, recov, elect⟩).1
        · simp [h5]
        · by_cases h200 : 200_000_000 ≤ amt <;>
            by_cases h100 : 100_000_000 ≤ amt <;>
            cases spec <;> cases unret <;> cases oth <;>
            simp [h5, hGe5, h200, h100, FactStatus.or]
        · simp [h5]
    · by_cases h5 : amt < 5_000_000
      · simp [h5]; omega
      · have hGe5 : 5_000_000 ≤ amt := by omega
        cases (art10HugeUnreturnedStatus.expected ⟨.overdueThreeMonthsUnreturned, amt, obj, recov, elect⟩).1
        · simp [h5]
        · by_cases h200 : 200_000_000 ≤ amt <;>
            by_cases h100 : 100_000_000 ≤ amt <;>
            cases spec <;> cases unret <;> cases oth <;>
            simp [h5, hGe5, h200, h100, FactStatus.or]
        · simp [h5]

/-- 第384条全案评估综合定理：主体限定（排除非第93条国家工作人员）、第2款七类特定款物从重处罚与贪污特定款物外延差异（`9 + 5 > 7`）、
第9条账外逃避监管个人名义拟制、第10条依职权追回阻断十年以上档及多通道未决升档失败关闭。 -/
theorem art384Evaluation_subject_specific_relief_and_graft_scope_contrast :
    let stateFunc : Art93SubjectFacts :=
      ⟨fun c => if c = .stateUnitPublicService then .established else .negated⟩
    let nonState : Art93SubjectFacts := ⟨fun _ => .negated⟩
    let evasionUse : Art9PersonalUseFacts :=
      ⟨20260501, .negated, .established,
       fun m => if m = .fabricatedPaymentGrounds then .established else .negated⟩
    let base : Art384Facts := {
      art93Subject := stateFunc
      usedOfficeConvenience := .established
      personalUse := evasionUse
      forIllegalActivity := .negated
      forProfitActivity := .established
      exceededThreeMonthsUnreturned := .negated
      specificReliefStatus := fun _ => .negated
      unreturnedAtAssessment := .negated
      otherSeriousCircumstances := .negated
      cannotReturnBeforeProsecutionObjective := .negated
      recoveredExOfficioBeforeProsecution := .negated
      courtElectsNonRecognitionOnExOfficioRecovery := .negated
      amountFen := 5_000_000
    }
    -- 1. 贪污罪特定款物外延（9类明列＋5类社保基金）严格宽于第384条第2款挪用公款罪封闭七类特定款物
    graftSpecificFundKinds.expected.length = 9 ∧
    spp2017SocialInsuranceFundKinds.expected.length = 5 ∧
    art384SpecificReliefCategories.expected.length = 7 ∧
    -- 2. 非第93条国家工作人员一律不构成第384条挪用公款罪
    art384Evaluation.expected { base with art93Subject := nonState } =
      ⟨.negated, none, .negated, false⟩ ∧
    -- 3. 《解释（二）》第9条虚构付款事由向其他单位提供5万元营利 → 成立第一档五年以下
    art384Evaluation.expected base =
      ⟨.established, some .upToFiveYearsOrDetention, .negated, false⟩ ∧
    -- 4. 第384条第2款挪用救灾款100万元营利 → 触发从重处罚标记且折半升入五年以上第二档
    art384Evaluation.expected
      { base with
        amountFen := 100_000_000
        specificReliefStatus := fun k => if k = .disasterRelief then .established else .negated } =
      ⟨.established, some .fiveYearsOrMoreFixedTerm, .established, false⟩ ∧
    -- 5. 《解释（二）》第10条挪用500万元营利因客观原因诉前不能退还，办案机关依职权诉前追回：
    --    (a) 司法机关裁量不认定 → 退回五年以上档并置区分标记 true；
    --    (b) 司法机关裁量仍予认定 → 保留十年以上／无期档并置区分标记 true；
    --    (c) 客观不能退还前提待核时即使依职权追回亦保持刑档待定（none）
    art384Evaluation.expected
      { base with
        amountFen := 500_000_000
        unreturnedAtAssessment := .established
        cannotReturnBeforeProsecutionObjective := .established
        recoveredExOfficioBeforeProsecution := .established
        courtElectsNonRecognitionOnExOfficioRecovery := .established } =
      ⟨.established, some .fiveYearsOrMoreFixedTerm, .negated, true⟩ ∧
    art384Evaluation.expected
      { base with
        amountFen := 500_000_000
        unreturnedAtAssessment := .established
        cannotReturnBeforeProsecutionObjective := .established
        recoveredExOfficioBeforeProsecution := .established
        courtElectsNonRecognitionOnExOfficioRecovery := .negated } =
      ⟨.established, some .tenYearsUpOrLifeForHugeUnreturned, .negated, true⟩ ∧
    art384Evaluation.expected
      { base with
        amountFen := 500_000_000
        unreturnedAtAssessment := .established
        cannotReturnBeforeProsecutionObjective := .undetermined
        recoveredExOfficioBeforeProsecution := .established
        courtElectsNonRecognitionOnExOfficioRecovery := .established } =
      ⟨.established, none, .negated, false⟩ ∧
    -- 6. 挪用150万元已查明进行营利活动（基础档），是否同时进行非法活动尚未查明（潜在第二档） → 定罪成立但刑档保持 none（失败关闭）
    art384Evaluation.expected
      { base with
        amountFen := 150_000_000
        forIllegalActivity := .undetermined } =
      ⟨.established, none, .negated, false⟩ := by
  decide

/-! ## 五、辅助归并函数全分支核验与全部 LegalModel 法源条号及完备性编译期锁定 -/

-- 锁定 maxArt384Tier 全部模式分支，防止任一枚举归并臂省略或错位。
example :
    maxArt384Tier none none = none ∧
    maxArt384Tier (some .upToFiveYearsOrDetention) none = some .upToFiveYearsOrDetention ∧
    maxArt384Tier none (some .upToFiveYearsOrDetention) = some .upToFiveYearsOrDetention ∧
    maxArt384Tier (some .upToFiveYearsOrDetention) (some .fiveYearsOrMoreFixedTerm) =
      some .fiveYearsOrMoreFixedTerm ∧
    maxArt384Tier (some .fiveYearsOrMoreFixedTerm) (some .upToFiveYearsOrDetention) =
      some .fiveYearsOrMoreFixedTerm ∧
    maxArt384Tier (some .fiveYearsOrMoreFixedTerm) (some .tenYearsUpOrLifeForHugeUnreturned) =
      some .tenYearsUpOrLifeForHugeUnreturned ∧
    maxArt384Tier (some .tenYearsUpOrLifeForHugeUnreturned) (some .upToFiveYearsOrDetention) =
      some .tenYearsUpOrLifeForHugeUnreturned := by
  decide

-- 锁定 art382AnyMeansEstablished 四类取财手段全分支与 art383AggravatingPlotStatus 六类情节全分支。
example :
    (∀ m : Art382AppropriationMeans,
      art382AnyMeansEstablished
        ⟨⟨fun _ => .negated⟩, .negated, .negated,
         fun x => if x = m then .established else .negated,
         .negated, .negated, .negated⟩ = .established) ∧
    (∀ k : GraftSpecificFundKind,
      art383AggravatingPlotStatus
        ⟨.established, 1_000_000,
         fun x => if x = k then .established else .negated,
         fun _ => .negated, fun _ => .negated, .negated⟩ = .established) ∧
    (∀ p : GraftAggravatingPlot,
      art383AggravatingPlotStatus
        ⟨.established, 1_000_000,
         fun _ => .negated, fun _ => .negated,
         fun x => if x = p then .established else .negated, .negated⟩ = .established) ∧
    (∀ r : Art384SpecificReliefCategory,
      art384SpecificReliefAny
        ⟨⟨fun _ => .negated⟩, .negated, ⟨20260501, .negated, .negated, fun _ => .negated⟩,
         .negated, .negated, .negated,
         fun x => if x = r then .established else .negated,
         .negated, .negated, .negated, .negated, .negated, 0⟩ = .established) ∧
    (∀ e : Art9EvasionMethod,
      art9PersonalUseQualification.expected
        ⟨20260501, .negated, .established,
         fun x => if x = e then .established else .negated⟩ = .established) ∧
    (∀ rp : Art22RestitutionProng,
      art22ActiveRestitution.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated,
         .established, .negated, .established,
         fun x => if x = rp then .established else .negated⟩ = .established) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; cases m <;> decide
  · intro k; cases k <;> decide
  · intro p; cases p <;> decide
  · intro r; cases r <;> decide
  · intro e; cases e <;> decide
  · intro rp; cases rp <;> decide

-- 锁定全部 LegalModel 主法源与支持法源的条号及款项定位，防止任何条号字面量漂移。
example :
    ([withinMonthBounds.reading.source] ++ withinMonthBounds.supporting ++
     [art93StateFunctionaryCategories.reading.source] ++ art93StateFunctionaryCategories.supporting ++
     [art93QualifiesAsStateFunctionary.reading.source] ++ art93QualifiesAsStateFunctionary.supporting ++
     [art382GraftSubjectRoutes.reading.source] ++ art382GraftSubjectRoutes.supporting ++
     [art382AppropriationMeansList.reading.source] ++ art382AppropriationMeansList.supporting ++
     [art382GraftLiability.reading.source] ++ art382GraftLiability.supporting ++
     [art394GiftContexts.reading.source] ++ art394GiftContexts.supporting ++
     [art394GiftGraftConversion.reading.source] ++ art394GiftGraftConversion.supporting ++
     [art383SentencingTiers.reading.source] ++ art383SentencingTiers.supporting ++
     [art383CustodialBoundsAndExtremes.reading.source] ++ art383CustodialBoundsAndExtremes.supporting ++
     [art383CumulativeUnprocessedFen.reading.source] ++ art383CumulativeUnprocessedFen.supporting ++
     [graftAggravatingPlots.reading.source] ++ graftAggravatingPlots.supporting ++
     [graftSpecificFundKinds.reading.source] ++ graftSpecificFundKinds.supporting ++
     [spp2017SocialInsuranceFundKinds.reading.source] ++ spp2017SocialInsuranceFundKinds.supporting ++
     [spp2017QualifiesAsGraftItem1Plot.reading.source] ++ spp2017QualifiesAsGraftItem1Plot.supporting ++
     [art383GraftSentencing.reading.source] ++ art383GraftSentencing.supporting ++
     [art383ConcurrentFineValid.reading.source] ++ art383ConcurrentFineValid.supporting ++
     [art383HeavySentenceModalities.reading.source] ++ art383HeavySentenceModalities.supporting ++
     [art383LifeImprisonmentLock.reading.source] ++ art383LifeImprisonmentLock.supporting ++
     [art383PostReprieveExecutionPolicy.reading.source] ++ art383PostReprieveExecutionPolicy.supporting ++
     [art21SupervisoryDeemedSurrender.reading.source] ++ art21SupervisoryDeemedSurrender.supporting ++
     [art22RestitutionProngs.reading.source] ++ art22RestitutionProngs.supporting ++
     [art22ActiveRestitution.reading.source] ++ art22ActiveRestitution.supporting ++
     [art383ThirdParaLeniencies.reading.source] ++ art383ThirdParaLeniencies.supporting ++
     [art383ThirdParaLeniencyGate.reading.source] ++ art383ThirdParaLeniencyGate.supporting ++
     [art23RecoveryModes.reading.source] ++ art23RecoveryModes.supporting ++
     [art23DetermineRecoveryMode.reading.source] ++ art23DetermineRecoveryMode.supporting ++
     [art384MisappropriationPathways.reading.source] ++ art384MisappropriationPathways.supporting ++
     [art384SentencingTiers.reading.source] ++ art384SentencingTiers.supporting ++
     [art384MonthBoundsAndLife.reading.source] ++ art384MonthBoundsAndLife.supporting ++
     [art384SpecificReliefCategories.reading.source] ++ art384SpecificReliefCategories.supporting ++
     [art9EvasionMethods.reading.source] ++ art9EvasionMethods.supporting ++
     [art9PersonalUseQualification.reading.source] ++ art9PersonalUseQualification.supporting ++
     [art10HugeUnreturnedStatus.reading.source] ++ art10HugeUnreturnedStatus.supporting ++
     [art384SinglePathwayTier.reading.source] ++ art384SinglePathwayTier.supporting ++
     [art384Evaluation.reading.source] ++ art384Evaluation.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(99, "1"),
     (93, "1"), (93, "2"),
     (93, "2"), (93, "1"),
     (382, "1"), (382, "2"), (382, "3"),
     (382, "1"),
     (382, "2"), (382, "1"), (382, "3"), (93, "1"), (93, "2"),
     (394, "1"),
     (394, "1"), (382, "1"), (383, "1"), (1, "1"), (93, "1"), (93, "2"),
     (383, "1"), (383, "1.1"), (383, "1.2"), (383, "1.3"),
     (383, "1.3"), (383, "1.1"), (383, "1.2"), (99, "1"),
     (383, "2"),
     (1, "2"), (1, "2.1"), (1, "2.2"), (1, "2.3"), (1, "2.4"), (1, "2.5"), (1, "2.6"),
     (1, "2.1"),
     (.body, "1"), (.body, "2"), (1, "2.1"),
     (.body, "1"), (1, "2.1"),
     (1, "1"), (1, "2"), (2, "1"), (2, "2"), (3, "1"), (3, "2"), (4, "1"), (.body, "1"), (383, "1"), (383, "1.3"),
     (19, "1"), (383, "1.3"), (99, "1"),
     (4, "2"), (3, "1"), (4, "1"), (4, "3"),
     (383, "4"), (4, "1"), (4, "3"),
     (4, "3"), (383, "4"),
     (21, "1"), (24, "1"), (1, "1"),
     (22, "1"), (22, "1.1"), (22, "1.2"), (22, "1.3"),
     (22, "2"), (22, "1"), (22, "1.1"), (22, "1.2"), (22, "1.3"), (383, "3"),
     (383, "3"),
     (383, "3"), (22, "2"), (22, "1"),
     (23, "2"), (23, "1"), (23, "3"),
     (23, "1"), (23, "2"), (23, "3"), (18, "1"),
     (384, "1"),
     (384, "1"),
     (384, "1"), (99, "1"),
     (384, "2"),
     (9, "1"),
     (9, "1"), (24, "1"), (384, "1"),
     (10, "1"), (5, "1"), (6, "1"), (384, "1"),
     (5, "1"), (5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4"), (6, "1"), (6, "1.1"), (6, "1.2"), (6, "1.3"), (6, "1.4"), (10, "1"), (384, "1"),
     (6, "1"), (384, "1"), (384, "2"), (5, "1"), (9, "1"), (10, "1"), (93, "1"), (93, "2")] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.GraftAndPublicFunds
