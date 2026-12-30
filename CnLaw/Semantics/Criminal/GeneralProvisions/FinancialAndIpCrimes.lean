import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》分则第三章金融集资、洗钱与侵犯知识产权犯罪及两高司法解释边界

主法依据：《中华人民共和国刑法》（2024-03-01 施行版，`cn_08_001`）第 176、191、192、
213、214、215、217、219 条。
配套有权司法解释（均按逐字核对原文就近关联）：
- 《最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释》（法释〔2024〕10号，2024-08-20 施行，待登记键 `fashi-2024-10`）
- 《最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释》（法释〔2022〕5号，2022-03-01 施行，待登记键 `fashi-2022-5`）
- 《最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释》（法释〔2025〕5号，2025-04-26 施行，待登记键 `fashi-2025-5`）

统一货币计量单位：人民币整数“分”（`1 元 = 100 分`，`1 万元 = 1_000_000 分`），全程无浮点与无近似除法。
三值事实 `FactStatus` 中 `.negated` 仅表示所核定的该项要件经查否定，`.undetermined` 保留证据未决；
模型输出仅核对法定构成要件与法定刑档位触发条件，不替代具体个案量刑与自由裁量。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.FinancialAndIpCrimes

open CnLaw CnLaw.Organization

@[legal_auxiliary "复用三值析取的确证等价条件，供各条充要定理化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "复用三值否定的确证等价条件，供消极要件与除外条款化简"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取与析取的吸收律辅助引理"]
private theorem fact_absorb (a : FactStatus) :
    a.and .negated = .negated ∧ (.negated : FactStatus).and a = .negated ∧
    a.or .established = .established ∧ (.established : FactStatus).or a = .established ∧
    (.established : FactStatus).and a = a ∧ a.and .established = a := by
  cases a <;> decide

@[legal_auxiliary "定罪与高档位分层输出的投影辅助引理"]
private theorem layered_fst {α : Type} (liab high : FactStatus) (hi lo : α) :
    (match liab with
     | .established =>
       match high with
       | .established => (FactStatus.established, some hi)
       | .negated => (.established, some lo)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)).1 = liab := by
  cases liab <;> cases high <;> rfl

@[legal_auxiliary "定罪与高档位分层输出命中高档的充要辅助引理"]
private theorem layered_high_iff {α : Type} [DecidableEq α] (liab high : FactStatus) (hi lo : α)
    (hne : hi ≠ lo) :
    (match liab with
     | .established =>
       match high with
       | .established => (FactStatus.established, some hi)
       | .negated => (.established, some lo)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)) = (.established, some hi) ↔
      liab = .established ∧ high = .established := by
  cases liab <;> cases high <;> simp [hne.symm]

@[legal_auxiliary "将已查明自然数与法定下限比较映射为三值确证或否定"]
private def atLeastStatus (threshold actual : Nat) : FactStatus :=
  if threshold ≤ actual then .established else .negated

@[legal_auxiliary "自然数下限三值判定的充要条件与反面判定"]
private theorem atLeastStatus_iff (threshold actual : Nat) :
    (atLeastStatus threshold actual = .established ↔ threshold ≤ actual) ∧
    (atLeastStatus threshold actual = .negated ↔ actual < threshold) := by
  unfold atLeastStatus
  by_cases h : threshold ≤ actual
  · simp [h]
  · simp [h]
    omega

/-! ## 第一部分：第 191 条洗钱罪 × 法释〔2024〕10号（2024-08-20 施行） -/

/-- 刑法第 191 条第 1 款明列的七类洗钱罪法定上游犯罪类别。 -/
@[legal_model, legal_non_action] inductive UpstreamPredicateCrime where
  | drug
  | mafiaOrganization
  | terroristActivity
  | smuggling
  | graftBribery
  | financialManagementOrder
  | financialFraud
  deriving DecidableEq, Repr

@[legal_model] def upstreamPredicateCrimes : LegalModel (List UpstreamPredicateCrime) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1"⟩,
        "为掩饰、隐瞒毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪的所得及其产生的收益的来源和性质，有下列行为之一的，没收实施以上犯罪的所得及其产生的收益，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 12, "1"⟩,
        "本解释所称“上游犯罪”，是指刑法第一百九十一条规定的毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪。"⟩,
        .authoritativeInterpretation, "两高2024年洗钱解释第12条确认上游犯罪封闭限定于该七类。"⟩]
     conclusion := "洗钱罪上游犯罪严格限定为刑法第191条第1款明列的七类犯罪。"
     scopeNote := "仅界定洗钱罪上游犯罪法定类别，具体上游犯罪事实由外部证据核定。" },
   [.drug, .mafiaOrganization, .terroristActivity, .smuggling,
    .graftBribery, .financialManagementOrder, .financialFraud]⟩

@[legal_model] def upstreamPredicateCrimeTerms :
    LegalModel.EnumerationMapping upstreamPredicateCrimes where
  entries := [
    ("毒品犯罪", [.drug]),
    ("黑社会性质的组织犯罪", [.mafiaOrganization]),
    ("恐怖活动犯罪", [.terroristActivity]),
    ("走私犯罪", [.smuggling]),
    ("贪污贿赂犯罪", [.graftBribery]),
    ("破坏金融管理秩序犯罪", [.financialManagementOrder]),
    ("金融诈骗犯罪", [.financialFraud])]

/-- 刑法第 191 条第 1 款第 1 至 5 项明列的五类洗钱行为方式。 -/
@[legal_model, legal_non_action] inductive LaunderingAct where
  | provideAccount
  | convertProperty
  | transferViaSettlement
  | crossBorderTransfer
  | otherConcealmentMethod
  deriving DecidableEq, Repr

@[legal_model] def launderingActs : LegalModel (List LaunderingAct) :=
  ⟨{ source := upstreamPredicateCrimes.reading.source
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.1"⟩,
        "（一）提供资金帐户的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.2"⟩,
        "（二）将财产转换为现金、金融票据、有价证券的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.3"⟩,
        "（三）通过转帐或者其他支付结算方式转移资金的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.4"⟩,
        "（四）跨境转移资产的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.5"⟩,
        "（五）以其他方法掩饰、隐瞒犯罪所得及其收益的来源和性质的。"⟩, .relatedProvision, "第5项。"⟩]
     conclusion := "五项法定洗钱行为任一成立均满足客观行为方式要件。"
     scopeNote := "第5项其他方法可结合法释〔2024〕10号第5条列举方式进一步核定。" },
   [.provideAccount, .convertProperty, .transferViaSettlement,
    .crossBorderTransfer, .otherConcealmentMethod]⟩

@[legal_model] def launderingActTerms : LegalModel.EnumerationMapping launderingActs where
  entries := [
    ("提供资金帐户", [.provideAccount]),
    ("将财产转换为现金、金融票据、有价证券", [.convertProperty]),
    ("通过转帐或者其他支付结算方式转移资金", [.transferViaSettlement]),
    ("跨境转移资产", [.crossBorderTransfer]),
    ("以其他方法掩饰、隐瞒犯罪所得及其收益的来源和性质", [.otherConcealmentMethod])]

/-- 法释〔2024〕10号第 5 条归入刑法第 191 条第 1 款第 5 项“其他方法”的七种方式（含第 6 项“虚拟资产”交易、金融资产兑换）。 -/
@[legal_model, legal_non_action] inductive OtherLaunderingMode where
  | pawnLeaseTradeInvest
  | cashIntensiveMixing
  | fictitiousTransactionDebt
  | lotteryCardPreciousMetal
  | gamblingConversion
  | virtualOrFinancialAssetExchange
  | otherTransferConversion
  deriving DecidableEq, Repr

@[legal_model] def otherLaunderingModes : LegalModel (List OtherLaunderingMode) :=
  ⟨{ source := ⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1"⟩,
        "为掩饰、隐瞒实施刑法第一百九十一条规定的上游犯罪的所得及其产生的收益的来源和性质，实施下列行为之一的，可以认定为刑法第一百九十一条第一款第五项规定的“以其他方法掩饰、隐瞒犯罪所得及其收益的来源和性质”："⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.1"⟩,
        "（一）通过典当、租赁、买卖、投资、拍卖、购买金融产品等方式，转移、转换犯罪所得及其收益的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.2"⟩,
        "（二）通过与商场、饭店、娱乐场所等现金密集型场所的经营收入相混合的方式，转移、转换犯罪所得及其收益的；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.3"⟩,
        "（三）通过虚构交易、虚设债权债务、虚假担保、虚报收入等方式，转移、转换犯罪所得及其收益的；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.4"⟩,
        "（四）通过买卖彩票、奖券、储值卡、黄金等贵金属等方式，转换犯罪所得及其收益的；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.5"⟩,
        "（五）通过赌博方式，将犯罪所得及其收益转换为赌博收益的；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.6"⟩,
        "（六）通过“虚拟资产”交易、金融资产兑换方式，转移、转换犯罪所得及其收益的；"⟩, .relatedProvision, "第6项虚拟资产交易兑换。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 5, "1.7"⟩,
        "（七）以其他方式转移、转换犯罪所得及其收益的。"⟩, .relatedProvision, "第7项。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 191, "1.5"⟩,
        "（五）以其他方法掩饰、隐瞒犯罪所得及其收益的来源和性质的。"⟩, .relatedProvision, "所解释的刑法第191条第1款第5项。"⟩]
     conclusion := "通过“虚拟资产”交易、金融资产兑换等七项方式转移、转换上游犯罪所得及其收益，均归入刑法第191条第1款第5项。"
     scopeNote := "第7项保留开放兜底事实判断，不离开掩饰、隐瞒来源和性质要件单独认定。" },
   [.pawnLeaseTradeInvest, .cashIntensiveMixing, .fictitiousTransactionDebt,
    .lotteryCardPreciousMetal, .gamblingConversion, .virtualOrFinancialAssetExchange,
    .otherTransferConversion]⟩

@[legal_model] def otherLaunderingModeTerms :
    LegalModel.EnumerationMapping otherLaunderingModes where
  entries := [
    ("典当、租赁、买卖、投资、拍卖、购买金融产品", [.pawnLeaseTradeInvest]),
    ("现金密集型场所的经营收入相混合", [.cashIntensiveMixing]),
    ("虚构交易、虚设债权债务、虚假担保、虚报收入", [.fictitiousTransactionDebt]),
    ("买卖彩票、奖券、储值卡、黄金等贵金属", [.lotteryCardPreciousMetal]),
    ("将犯罪所得及其收益转换为赌博收益", [.gamblingConversion]),
    ("“虚拟资产”交易、金融资产兑换", [.virtualOrFinancialAssetExchange]),
    ("以其他方式转移、转换犯罪所得及其收益", [.otherTransferConversion])]

/-- 刑法第 191 条第 1 款的两档法定主刑幅度。 -/
@[legal_model, legal_non_action] inductive MoneyLaunderingTier where
  | upToFiveYears
  | fiveToTenYears
  deriving DecidableEq, Repr

@[legal_model] def moneyLaunderingTiers : LegalModel (List MoneyLaunderingTier) :=
  ⟨{ source := upstreamPredicateCrimes.reading.source
     methods := [.literal]
     conclusion := "洗钱罪基本档为五年以下有期徒刑或者拘役，情节严重升格为五年以上十年以下有期徒刑。"
     scopeNote := "仅划分法定自由刑档位，罚金起点及没收违法所得另依刑法第191条及解释第9条执行。" },
   [.upToFiveYears, .fiveToTenYears]⟩

@[legal_model] def moneyLaunderingTierTerms :
    LegalModel.EnumerationMapping moneyLaunderingTiers where
  entries := [
    ("处五年以下有期徒刑或者拘役，并处或者单处罚金", [.upToFiveYears]),
    ("处五年以上十年以下有期徒刑，并处罚金", [.fiveToTenYears])]

/-- 洗钱案件核验事实：区分自洗钱（`isSelfPerpetrator = .established`）与他洗钱（`isSelfPerpetrator = .negated`），
以及法释〔2024〕10号第 4 条的洗钱数额（分）与四项加重情形。 -/
@[legal_model] structure MoneyLaunderingCase where
  upstreamFact : UpstreamPredicateCrime → FactStatus
  concealOriginAndNaturePurpose : FactStatus
  directAct : LaunderingAct → FactStatus
  art5OtherMode : OtherLaunderingMode → FactStatus
  isSelfPerpetrator : FactStatus
  thirdPartyKnewOrShouldKnow : FactStatus
  provenActuallyUnaware : FactStatus
  launderingAmountFen : Nat
  repeatedLaundering : FactStatus
  refusedRecoveryUnrecoverable : FactStatus
  lossAmountFen : Nat
  otherSeriousConsequence : FactStatus

/-- 结合刑法第 191 条与法释〔2024〕10号第 1、2、3、5、7 条核定洗钱罪构成要件：
自洗钱无须第三人“知道或者应当知道”推定门槛；他洗钱须核实“知道或者应当知道”且排除“有证据证明确实不知道”。 -/
@[legal_model] def moneyLaunderingLiability : LegalModel (MoneyLaunderingCase → FactStatus) :=
  ⟨{ source := upstreamPredicateCrimes.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 1, "1"⟩,
        "为掩饰、隐瞒本人实施刑法第一百九十一条规定的上游犯罪的所得及其产生的收益的来源和性质，实施该条第一款规定的洗钱行为的，依照刑法第一百九十一条的规定定罪处罚。"⟩,
        .authoritativeInterpretation, "第1条自洗钱入罪规则。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 2, "1"⟩,
        "知道或者应当知道是他人实施刑法第一百九十一条规定的上游犯罪的所得及其产生的收益，为掩饰、隐瞒其来源和性质，实施该条第一款规定的洗钱行为的，依照刑法第一百九十一条的规定定罪处罚。"⟩,
        .authoritativeInterpretation, "第2条他洗钱主观明知规则。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 3, "1"⟩,
        "认定“知道或者应当知道”，应当根据行为人所接触、接收的信息，经手他人犯罪所得及其收益的情况，犯罪所得及其收益的种类、数额，犯罪所得及其收益的转移、转换方式，交易行为、资金账户等异常情况，结合行为人职业经历、与上游犯罪人员之间的关系以及其供述和辩解，同案人指证和证人证言等情况综合审查判断。有证据证明行为人确实不知道的除外。"⟩,
        .authoritativeInterpretation, "第3条第1款他洗钱综合判断及确实不知道除外。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 7, "1"⟩,
        "认定洗钱罪应当以上游犯罪事实成立为前提。有下列情形的，不影响洗钱罪的认定："⟩,
        .authoritativeInterpretation, "第7条上游犯罪事实成立前提。"⟩,
       ⟨otherLaunderingModes.reading.source, .authoritativeInterpretation, "第5条第1款第5项其他方法认定。"⟩]
     conclusion := "上游七类犯罪事实之一成立、具备五类直接行为或解释第5条七类方式之一、具备掩饰隐瞒来源和性质目的，且自洗钱直接成立主观要件、他洗钱满足知道或应当知道并排除确实不知道时，构成洗钱罪。"
     scopeNote := "不处理解释第6条与第312条等罪名的竞合择一，单位犯罪按第191条第2款及解释第11条同标准适用。"
     externalFacts := ["七类上游犯罪事实、行为人系上游本人抑或他人、他洗钱综合审查与反证、具体洗钱行为方式。"] },
   fun c =>
     let upstream :=
       (c.upstreamFact .drug).or ((c.upstreamFact .mafiaOrganization).or
         ((c.upstreamFact .terroristActivity).or ((c.upstreamFact .smuggling).or
           ((c.upstreamFact .graftBribery).or ((c.upstreamFact .financialManagementOrder).or
             (c.upstreamFact .financialFraud))))))
     let viaArt5 :=
       (c.art5OtherMode .pawnLeaseTradeInvest).or ((c.art5OtherMode .cashIntensiveMixing).or
         ((c.art5OtherMode .fictitiousTransactionDebt).or ((c.art5OtherMode .lotteryCardPreciousMetal).or
           ((c.art5OtherMode .gamblingConversion).or ((c.art5OtherMode .virtualOrFinancialAssetExchange).or
             (c.art5OtherMode .otherTransferConversion))))))
     let act :=
       (c.directAct .provideAccount).or ((c.directAct .convertProperty).or
         ((c.directAct .transferViaSettlement).or ((c.directAct .crossBorderTransfer).or
           ((c.directAct .otherConcealmentMethod).or viaArt5))))
     let subjective :=
       match c.isSelfPerpetrator with
       | .established => c.concealOriginAndNaturePurpose
       | .negated => FactStatus.all [c.concealOriginAndNaturePurpose,
           c.thirdPartyKnewOrShouldKnow, c.provenActuallyUnaware.not]
       | .undetermined => c.concealOriginAndNaturePurpose.and .undetermined
     FactStatus.all [upstream, act, subjective]⟩

/-- 结合刑法第 191 条第 1 款与法释〔2024〕10号第 4 条第 1 款核定洗钱罪量刑档位：
“情节严重”（5—10 年有期徒刑）须洗钱数额在 500 万元（`500_000_000` 分）以上，且具备多次实施、拒不配合追缴致无法追缴、造成损失 250 万元（`250_000_000` 分）以上或其他严重后果之一。 -/
@[legal_model] def moneyLaunderingSentencing :
    LegalModel (MoneyLaunderingCase → FactStatus × Option MoneyLaunderingTier) :=
  ⟨{ source := upstreamPredicateCrimes.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 4, "1"⟩,
        "洗钱数额在五百万元以上的，且具有下列情形之一的，应当认定为刑法第一百九十一条规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第4条第1款500万元数额门槛与加重情节合取结构。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 4, "1.1"⟩,
        "（一）多次实施洗钱行为的；"⟩, .authoritativeInterpretation, "第4条第1款第1项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 4, "1.2"⟩,
        "（二）拒不配合财物追缴，致使赃款赃物无法追缴的；"⟩, .authoritativeInterpretation, "第4条第1款第2项。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 4, "1.3"⟩,
        "（三）造成损失二百五十万元以上的；"⟩, .authoritativeInterpretation, "第4条第1款第3项250万元损失门槛。"⟩,
       ⟨⟨⟨.pending "fashi-2024-10" "最高人民法院、最高人民检察院关于办理洗钱刑事案件适用法律若干问题的解释", "2024-08-20", 4, "1.4"⟩,
        "（四）造成其他严重后果的。"⟩, .authoritativeInterpretation, "第4条第1款第4项。"⟩]
     conclusion := "构成洗钱罪且洗钱数额满500_000_000分并具四项加重情形之一时升入5至10年档；情节严重经否定后落入5年以下或拘役档。"
     scopeNote := "洗钱数额按解释第4条第2款对未经刑事处理的多次行为累计计算后再输入本模型。"
     assumptions := ["launderingAmountFen 与 lossAmountFen 均以人民币整数分计（1万元 = 1_000_000分）。"]
     externalFacts := ["已核定的累计洗钱数额（分）、损失数额（分）、多次洗钱、拒不配合追缴致无法追缴及其他严重后果。"] },
   fun c =>
     let liab := moneyLaunderingLiability.expected c
     let aggTrigger :=
       c.repeatedLaundering.or (c.refusedRecoveryUnrecoverable.or
         ((atLeastStatus 250_000_000 c.lossAmountFen).or c.otherSeriousConsequence))
     let serious := (atLeastStatus 500_000_000 c.launderingAmountFen).and aggTrigger
     match liab with
     | .established =>
       match serious with
       | .established => (.established, some .fiveToTenYears)
       | .negated => (.established, some .upToFiveYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem moneyLaunderingLiability_iff (c : MoneyLaunderingCase) :
    moneyLaunderingLiability.expected c = .established ↔
      (∃ u ∈ upstreamPredicateCrimes.expected, c.upstreamFact u = .established) ∧
      ((∃ a ∈ launderingActs.expected, c.directAct a = .established) ∨
        (∃ m ∈ otherLaunderingModes.expected, c.art5OtherMode m = .established)) ∧
      ((c.isSelfPerpetrator = .established ∧ c.concealOriginAndNaturePurpose = .established) ∨
        (c.isSelfPerpetrator = .negated ∧ c.concealOriginAndNaturePurpose = .established ∧
          c.thirdPartyKnewOrShouldKnow = .established ∧ c.provenActuallyUnaware = .negated)) := by
  simp only [moneyLaunderingLiability, upstreamPredicateCrimes, launderingActs, otherLaunderingModes,
    FactStatus.all, FactStatus.and_eq_established_iff, either]
  cases hself : c.isSelfPerpetrator
  · simp
    grind
  · simp [FactStatus.and_eq_established_iff, negative]
    grind
  · have hUndet : (c.concealOriginAndNaturePurpose.and .undetermined) ≠ .established := by
      cases c.concealOriginAndNaturePurpose <;> decide
    simp [hUndet]

/-- 自洗钱与他洗钱主观要件分流定理：第三人欠缺“知道或者应当知道”或有证据证明“确实不知道”时阻却入罪，但上游犯罪本人自洗钱不受第三人明知门槛限制。 -/
theorem self_vs_thirdParty_laundering_bifurcation (c : MoneyLaunderingCase)
    (hUp : c.upstreamFact .financialFraud = .established)
    (hPurp : c.concealOriginAndNaturePurpose = .established)
    (hVirt : c.art5OtherMode .virtualOrFinancialAssetExchange = .established) :
    moneyLaunderingLiability.expected
      { c with isSelfPerpetrator := .established, thirdPartyKnewOrShouldKnow := .negated } = .established ∧
    moneyLaunderingLiability.expected
      { c with isSelfPerpetrator := .negated, thirdPartyKnewOrShouldKnow := .negated } = .negated ∧
    moneyLaunderingLiability.expected
      { c with isSelfPerpetrator := .negated, thirdPartyKnewOrShouldKnow := .established,
               provenActuallyUnaware := .established } = .negated ∧
    moneyLaunderingLiability.expected
      { c with isSelfPerpetrator := .negated, thirdPartyKnewOrShouldKnow := .established,
               provenActuallyUnaware := .negated } = .established ∧
    moneyLaunderingLiability.expected
      { c with isSelfPerpetrator := .undetermined } = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (moneyLaunderingLiability_iff _).2
    exact ⟨⟨.financialFraud, by decide, hUp⟩,
      .inr ⟨.virtualOrFinancialAssetExchange, by decide, hVirt⟩, .inl ⟨rfl, hPurp⟩⟩
  · simp [moneyLaunderingLiability, FactStatus.all, fact_absorb]
  · simp [moneyLaunderingLiability, FactStatus.all, FactStatus.not, fact_absorb]
  · apply (moneyLaunderingLiability_iff _).2
    exact ⟨⟨.financialFraud, by decide, hUp⟩,
      .inr ⟨.virtualOrFinancialAssetExchange, by decide, hVirt⟩, .inr ⟨rfl, hPurp, rfl, rfl⟩⟩
  · simp [moneyLaunderingLiability, FactStatus.all, hUp, hVirt, hPurp, fact_absorb]

theorem moneyLaunderingSerious_iff (c : MoneyLaunderingCase) :
    moneyLaunderingSentencing.expected c = (.established, some .fiveToTenYears) ↔
      moneyLaunderingLiability.expected c = .established ∧
      500_000_000 ≤ c.launderingAmountFen ∧
      (c.repeatedLaundering = .established ∨
        c.refusedRecoveryUnrecoverable = .established ∨
        250_000_000 ≤ c.lossAmountFen ∨
        c.otherSeriousConsequence = .established) := by
  simp only [moneyLaunderingSentencing]
  rw [layered_high_iff _ _ _ _ (by decide)]
  simp [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1]

/-- 法释〔2024〕10号第 4 条“500万元 + 四项加重之一”及第 3 项“250万元损失”的 ±1 分精确边界定理。 -/
theorem moneyLaundering_fen_boundaries :
    let base : MoneyLaunderingCase := {
      upstreamFact := fun | .graftBribery => .established | _ => .negated
      concealOriginAndNaturePurpose := .established
      directAct := fun | .crossBorderTransfer => .established | _ => .negated
      art5OtherMode := fun _ => .negated
      isSelfPerpetrator := .established
      thirdPartyKnewOrShouldKnow := .negated
      provenActuallyUnaware := .negated
      launderingAmountFen := 500_000_000
      repeatedLaundering := .negated
      refusedRecoveryUnrecoverable := .negated
      lossAmountFen := 0
      otherSeriousConsequence := .negated
    }
    -- 满 500 万元但无任何四项加重情节：仍处基本档（5 年以下）
    moneyLaunderingSentencing.expected base = (.established, some .upToFiveYears) ∧
    -- 差 1 分未满 500 万元（499_999_999 分），即使多次实施也仍处基本档
    moneyLaunderingSentencing.expected
      { base with launderingAmountFen := 499_999_999, repeatedLaundering := .established } =
      (.established, some .upToFiveYears) ∧
    -- 恰好 500 万元（500_000_000 分）且多次实施：升入 5—10 年档
    moneyLaunderingSentencing.expected
      { base with launderingAmountFen := 500_000_000, repeatedLaundering := .established } =
      (.established, some .fiveToTenYears) ∧
    -- 满 500 万元但损失差 1 分未满 250 万元（249_999_999 分）：仍处基本档
    moneyLaunderingSentencing.expected { base with lossAmountFen := 249_999_999 } =
      (.established, some .upToFiveYears) ∧
    -- 满 500 万元且损失恰好 250 万元（250_000_000 分）：升入 5—10 年档
    moneyLaunderingSentencing.expected { base with lossAmountFen := 250_000_000 } =
      (.established, some .fiveToTenYears) ∧
    -- 满 500 万元但加重情节待查时：构成犯罪确定，档位待核
    moneyLaunderingSentencing.expected { base with otherSeriousConsequence := .undetermined } =
      (.established, none) ∧
    -- 上游犯罪全部否定时：洗钱罪不成立
    moneyLaunderingSentencing.expected { base with upstreamFact := fun _ => .negated } =
      (.negated, none) ∧
    -- 上游犯罪待查时：洗钱罪待核
    moneyLaunderingSentencing.expected { base with upstreamFact := fun _ => .undetermined } =
      (.undetermined, none) := by
  decide

/-! ## 第二部分：第 176 条非法吸收公众存款罪与第 192 条集资诈骗罪 × 法释〔2022〕5号（2022-03-01 施行） -/

/-- 法释〔2022〕5号第 1 条第 1 款认定非法吸收或者变相吸收公众存款须同时具备的四项要件（非法性、公开性、利诱性、社会性）。 -/
@[legal_model, legal_non_action] inductive PublicDepositElement where
  | illegality
  | publicPromotion
  | promisedRepaymentOrReturn
  | unspecificSocialPublic
  deriving DecidableEq, Repr

@[legal_model] def publicDepositElements : LegalModel (List PublicDepositElement) :=
  ⟨{ source := ⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "1"⟩,
        "违反国家金融管理法律规定，向社会公众（包括单位和个人）吸收资金的行为，同时具备下列四个条件的，除刑法另有规定的以外，应当认定为刑法第一百七十六条规定的“非法吸收公众存款或者变相吸收公众存款”："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "1.1"⟩,
        "（一）未经有关部门依法许可或者借用合法经营的形式吸收资金；"⟩, .relatedProvision, "第1项非法性。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "1.2"⟩,
        "（二）通过网络、媒体、推介会、传单、手机信息等途径向社会公开宣传；"⟩, .relatedProvision, "第2项公开性。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "1.3"⟩,
        "（三）承诺在一定期限内以货币、实物、股权等方式还本付息或者给付回报；"⟩, .relatedProvision, "第3项利诱性。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "1.4"⟩,
        "（四）向社会公众即社会不特定对象吸收资金。"⟩, .relatedProvision, "第4项社会性。"⟩]
     conclusion := "非法吸收或者变相吸收公众存款须同时具备非法性、公开性、利诱性、社会性四项累积条件。"
     scopeNote := "刑法另有规定（如第179条擅自发行股票债券、第192条集资诈骗）时按专门条款处理。" },
   [.illegality, .publicPromotion, .promisedRepaymentOrReturn, .unspecificSocialPublic]⟩

@[legal_model] def publicDepositElementTerms :
    LegalModel.EnumerationMapping publicDepositElements where
  entries := [
    ("未经有关部门依法许可或者借用合法经营的形式吸收资金", [.illegality]),
    ("通过网络、媒体、推介会、传单、手机信息等途径向社会公开宣传", [.publicPromotion]),
    ("承诺在一定期限内以货币、实物、股权等方式还本付息或者给付回报", [.promisedRepaymentOrReturn]),
    ("向社会公众即社会不特定对象吸收资金", [.unspecificSocialPublic])]

/-- 刑法第 176 条第 1 款非法吸收公众存款罪的三档法定自由刑幅度（刑法修正案（十一）增设十年以上有期徒刑第三档）。 -/
@[legal_model, legal_non_action] inductive DepositAbsorptionTier where
  | upToThreeYears
  | threeToTenYears
  | tenYearsOrMore
  deriving DecidableEq, Repr

@[legal_model] def depositAbsorptionTiers : LegalModel (List DepositAbsorptionTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 176, "1"⟩,
        "非法吸收公众存款或者变相吸收公众存款，扰乱金融秩序的，处三年以下有期徒刑或者拘役，并处或者单处罚金；数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑，并处罚金。"⟩
     methods := [.literal]
     conclusion := "非法吸收公众存款罪依次划分为三年以下有期徒刑或者拘役、三年以上十年以下有期徒刑、十年以上有期徒刑三档。"
     scopeNote := "各档对应罚金幅度另依解释第9条第1款（5万—100万元、10万—500万元、50万元以上）执行。" },
   [.upToThreeYears, .threeToTenYears, .tenYearsOrMore]⟩

@[legal_model] def depositAbsorptionTierTerms :
    LegalModel.EnumerationMapping depositAbsorptionTiers where
  entries := [
    ("处三年以下有期徒刑或者拘役，并处或者单处罚金", [.upToThreeYears]),
    ("处三年以上十年以下有期徒刑，并处罚金", [.threeToTenYears]),
    ("处十年以上有期徒刑，并处罚金", [.tenYearsOrMore])]

/-- 刑法第 192 条第 1 款集资诈骗罪的两档法定主刑幅度（刑法修正案（十一）合并调整为 3—7 年与 7 年以上或无期两档）。 -/
@[legal_model, legal_non_action] inductive FundraisingFraudTier where
  | threeToSevenYears
  | sevenYearsOrMoreOrLife
  deriving DecidableEq, Repr

@[legal_model] def fundraisingFraudTiers : LegalModel (List FundraisingFraudTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 192, "1"⟩,
        "以非法占有为目的，使用诈骗方法非法集资，数额较大的，处三年以上七年以下有期徒刑，并处罚金；数额巨大或者有其他严重情节的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "集资诈骗罪数额较大处三年以上七年以下有期徒刑，数额巨大或有其他严重情节处七年以上有期徒刑或者无期徒刑。"
     scopeNote := "罚金及没收财产另依刑法第192条第1款及解释第9条第2款执行。" },
   [.threeToSevenYears, .sevenYearsOrMoreOrLife]⟩

@[legal_model] def fundraisingFraudTierTerms :
    LegalModel.EnumerationMapping fundraisingFraudTiers where
  entries := [
    ("处三年以上七年以下有期徒刑，并处罚金", [.threeToSevenYears]),
    ("处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产", [.sevenYearsOrMoreOrLife])]

/-- 非法集资案件统一核验事实：涵盖法释〔2022〕5号第 1 条四要件与亲友/单位内部排除、第 3—5 条数额/人数/损失门槛、
刑法第 176 条第 3 款提起公诉前积极退赃退赔减损情节，以及第 192 条非法占有目的与诈骗方法分流要件。 -/
@[legal_model] structure IllegalFundraisingCase where
  violatesFinancialManagementLaw : FactStatus
  element : PublicDepositElement → FactStatus
  relativesOrUnitSpecificTargetOnly : FactStatus
  disruptsFinancialOrder : FactStatus
  absorbedAmountFen : Nat
  depositorCount : Nat
  directLossFen : Nat
  priorFundraisingCriminalPursuit : FactStatus
  priorAdminPenaltyWithinTwoYears : FactStatus
  adverseSocialImpactOrSeriousConsequence : FactStatus
  beforePublicProsecution : FactStatus
  activeRestitution : FactStatus
  reducedHarmResult : FactStatus
  illegalPossessionPurpose : FactStatus
  fraudulentMethod : FactStatus
  actualFraudAmountFen : Nat

/-- 法释〔2022〕5号第 1 条第 2 款亲友或者单位内部特定对象非公开吸收资金除外认定：
仅在“未向社会公开宣传”且“在亲友或者单位内部针对特定对象吸收资金”两项同时具备时成立。 -/
@[legal_model] def relativesOrUnitSafeHarbor : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 1, "2"⟩,
        "未向社会公开宣传，在亲友或者单位内部针对特定对象吸收资金的，不属于非法吸收或者变相吸收公众存款。"⟩
     methods := [.literal]
     conclusion := "未向社会公开宣传（公开宣传经查否定）与仅在亲友或单位内部针对特定对象吸收资金同时成立时，触发第1条第2款排除规则。"
     scopeNote := "若已向社会公开宣传或向社会不特定对象扩散，则不满足本款排除前提。"
     externalFacts := ["是否向社会公开宣传、吸收资金范围是否严格限于亲友或者单位内部特定对象。"] },
   fun publicPromotion relativesOrUnitSpecific =>
     publicPromotion.not.and relativesOrUnitSpecific⟩

/-- 法释〔2022〕5号第 1 条第 1、2 款非法吸收或者变相吸收公众存款行为定性：
同时核对四项累积条件，且排除第 1 条第 2 款亲友或单位内部针对特定对象非公开吸收资金情形。 -/
@[legal_model] def illegalPublicDepositQualifies :
    LegalModel (IllegalFundraisingCase → FactStatus) :=
  ⟨{ source := publicDepositElements.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨relativesOrUnitSafeHarbor.reading.source,
        .relatedProvision, "第1条第2款亲友或单位内部特定对象排除条款。"⟩,
       ⟨depositAbsorptionTiers.reading.source, .relatedProvision, "所解释的刑法第176条第1款行为。"⟩]
     conclusion := "违反国家金融管理法律规定、四项要件全部成立且不属于亲友或单位内部针对特定对象非公开集资的，认定为非法吸收或者变相吸收公众存款。"
     scopeNote := "仅判定是否具备非法吸收或变相吸收公众存款的基础行为属性，是否构成犯罪及适用第176条抑或第192条另核。"
     externalFacts := ["违反国家金融管理法律规定依据、四要件取证及是否限于亲友或单位内部特定对象。"] },
   fun c =>
     FactStatus.all [c.violatesFinancialManagementLaw, c.element .illegality,
       c.element .publicPromotion, c.element .promisedRepaymentOrReturn,
       c.element .unspecificSocialPublic, c.relativesOrUnitSpecificTargetOnly.not,
       (relativesOrUnitSafeHarbor.expected (c.element .publicPromotion)
         c.relativesOrUnitSpecificTargetOnly).not]⟩

/-- 刑法第 176 条第 1 款 × 法释〔2022〕5号第 3、4、5 条三档定罪量刑模型：
- 入罪档（`≤ 36` 个月）：吸收数额 `≥ 100万元`（`100_000_000` 分）或对象 `≥ 150` 人或直接经济损失 `≥ 50万元`（`50_000_000` 分），
  或者（数额 `≥ 50万元` 或损失 `≥ 25万元`）且具备曾受非法集资刑事追究、二年内受过行政处罚或造成恶劣社会影响/其他严重后果之一；
- 巨大/严重档（`36—120` 个月）：数额 `≥ 500万元`（`500_000_000` 分）或对象 `≥ 500` 人或损失 `≥ 250万元`（`250_000_000` 分），
  或者（数额 `≥ 250万元` 或损失 `≥ 150万元`）且具第 3 条第 2 款第 3 项情节；
- 特别巨大/特别严重档（`≥ 120` 个月）：数额 `≥ 5000万元`（`5_000_000_000` 分）或对象 `≥ 5000` 人或损失 `≥ 2500万元`（`2_500_000_000` 分），
  或者（数额 `≥ 2500万元` 或损失 `≥ 1500万元`）且具第 3 条第 2 款第 3 项情节；
- 若同时具备非法占有目的与诈骗方法，依解释第 1 条第 1 款“除刑法另有规定的以外”及第 7 条转入第 192 条集资诈骗罪评价。 -/
@[legal_model] def art176Sentencing :
    LegalModel (IllegalFundraisingCase → FactStatus × Option DepositAbsorptionTier) :=
  ⟨{ source := depositAbsorptionTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 3, "1"⟩,
        "非法吸收或者变相吸收公众存款，具有下列情形之一的，应当依法追究刑事责任："⟩,
        .authoritativeInterpretation, "第3条第1款100万元/150人/50万元入罪标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 3, "2"⟩,
        "非法吸收或者变相吸收公众存款数额在50万元以上或者给存款人造成直接经济损失数额在25万元以上，同时具有下列情节之一的，应当依法追究刑事责任："⟩,
        .authoritativeInterpretation, "第3条第2款50万元/25万元叠加情节入罪标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 4, "1"⟩,
        "非法吸收或者变相吸收公众存款，具有下列情形之一的，应当认定为刑法第一百七十六条规定的“数额巨大或者有其他严重情节”："⟩,
        .authoritativeInterpretation, "第4条第1款500万元/500人/250万元升档标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 4, "2"⟩,
        "非法吸收或者变相吸收公众存款数额在250万元以上或者给存款人造成直接经济损失数额在150万元以上，同时具有本解释第三条第二款第三项情节的，应当认定为“其他严重情节”。"⟩,
        .authoritativeInterpretation, "第4条第2款250万元/150万元叠加情节升档标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 5, "1"⟩,
        "非法吸收或者变相吸收公众存款，具有下列情形之一的，应当认定为刑法第一百七十六条规定的“数额特别巨大或者有其他特别严重情节”："⟩,
        .authoritativeInterpretation, "第5条第1款5000万元/5000人/2500万元十年以上升档标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 5, "2"⟩,
        "非法吸收或者变相吸收公众存款数额在2500万元以上或者给存款人造成直接经济损失数额在1500万元以上，同时具有本解释第三条第二款第三项情节的，应当认定为“其他特别严重情节”。"⟩,
        .authoritativeInterpretation, "第5条第2款2500万元/1500万元叠加情节十年以上升档标准。"⟩]
     conclusion := "基础非吸行为与扰乱金融秩序成立、排除集资诈骗升级要件且达到解释第3至5条任一档门槛时，按最高触发档位定第176条刑档。"
     scopeNote := "单位犯罪按第176条第2款及解释第14条适用同一自然人标准；解释第6条第2款正常生产经营且公诉前全部清退免罚另核。"
     assumptions := ["absorbedAmountFen 与 directLossFen 以人民币整数分计，depositorCount 为吸收对象自然数人数。"]
     externalFacts := ["全额吸收资金数额（分）、对象人数、直接经济损失（分）、前科行政处罚、社会影响及是否具非法占有目的与诈骗方法。"] },
   fun c =>
     let baseConduct := FactStatus.all [illegalPublicDepositQualifies.expected c,
       c.disruptsFinancialOrder, (c.illegalPossessionPurpose.and c.fraudulentMethod).not]
     let anyEntryPlot :=
       c.priorFundraisingCriminalPursuit.or
         (c.priorAdminPenaltyWithinTwoYears.or c.adverseSocialImpactOrSeriousConsequence)
     let tier1 :=
       (atLeastStatus 100_000_000 c.absorbedAmountFen).or
         ((atLeastStatus 150 c.depositorCount).or
           ((atLeastStatus 50_000_000 c.directLossFen).or
             (((atLeastStatus 50_000_000 c.absorbedAmountFen).or
               (atLeastStatus 25_000_000 c.directLossFen)).and anyEntryPlot)))
     let tier2 :=
       (atLeastStatus 500_000_000 c.absorbedAmountFen).or
         ((atLeastStatus 500 c.depositorCount).or
           ((atLeastStatus 250_000_000 c.directLossFen).or
             (((atLeastStatus 250_000_000 c.absorbedAmountFen).or
               (atLeastStatus 150_000_000 c.directLossFen)).and c.adverseSocialImpactOrSeriousConsequence)))
     let tier3 :=
       (atLeastStatus 5_000_000_000 c.absorbedAmountFen).or
         ((atLeastStatus 5000 c.depositorCount).or
           ((atLeastStatus 2_500_000_000 c.directLossFen).or
             (((atLeastStatus 2_500_000_000 c.absorbedAmountFen).or
               (atLeastStatus 1_500_000_000 c.directLossFen)).and c.adverseSocialImpactOrSeriousConsequence)))
     let liab := baseConduct.and tier1
     match liab with
     | .established =>
       match tier3, tier2 with
       | .established, _ => (.established, some .tenYearsOrMore)
       | .negated, .established => (.established, some .threeToTenYears)
       | .negated, .negated => (.established, some .upToThreeYears)
       | _, _ => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

/-- 刑法第 176 条第 3 款提起公诉前积极退赃退赔从宽门禁：
须构成第 176 条前两款行为，且在“提起公诉前”积极退赃退赔并减少损害结果发生（提起公诉后退赃退赔依解释第 6 条第 1 款仅作酌情量刑情节，不满足本款法定从轻减轻条件）。 -/
@[legal_model] def art176PreProsecutionMitigation :
    LegalModel (IllegalFundraisingCase → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 176, "3"⟩,
        "有前两款行为，在提起公诉前积极退赃退赔，减少损害结果发生的，可以从轻或者减轻处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 6, "1"⟩,
        "非法吸收或者变相吸收公众存款的数额，以行为人所吸收的资金全额计算。在提起公诉前积极退赃退赔，减少损害结果发生的，可以从轻或者减轻处罚；在提起公诉后退赃退赔的，可以作为量刑情节酌情考虑。"⟩,
        .authoritativeInterpretation, "解释第6条第1款严格区分提起公诉前法定可以从轻减轻与提起公诉后酌情考虑。"⟩]
     conclusion := "第176条行为成立，且同时满足提起公诉前、积极退赃退赔、减少损害结果发生三项要件时，触发可以从轻或者减轻处罚资格。"
     scopeNote := "本模型核定法定“可以”从轻或减轻处罚的法定前提，不代替法院是否予以从宽及幅度的裁量。"
     externalFacts := ["退赃退赔完成时点是否在提起公诉前、退赃退赔积极性及损害结果是否实际减少。"] },
   fun c =>
     FactStatus.all [(art176Sentencing.expected c).1, c.beforePublicProsecution,
       c.activeRestitution, c.reducedHarmResult]⟩

/-- 刑法第 192 条第 1 款 × 法释〔2022〕5号第 7、8 条集资诈骗罪定罪量刑模型：
以非法占有为目的，使用诈骗方法非法集资：
- 数额较大（`36—84` 个月，即 3—7 年）：实际骗取数额 `≥ 10万元`（`10_000_000` 分）；
- 数额巨大或者有其他严重情节（`≥ 84` 个月或无期，即 7 年以上或无期）：实际骗取数额 `≥ 100万元`（`100_000_000` 分），
  或者实际骗取数额 `≥ 50万元`（`50_000_000` 分）且具第 3 条第 2 款第 3 项恶劣社会影响/严重后果情节。 -/
@[legal_model] def art192FundraisingFraudSentencing :
    LegalModel (IllegalFundraisingCase → FactStatus × Option FundraisingFraudTier) :=
  ⟨{ source := fundraisingFraudTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 7, "1"⟩,
        "以非法占有为目的，使用诈骗方法实施本解释第二条规定所列行为的，应当依照刑法第一百九十二条的规定，以集资诈骗罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第7条第1款具备非法占有目的与诈骗方法时升格适用刑法第192条。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 8, "1"⟩,
        "集资诈骗数额在10万元以上的，应当认定为“数额较大”；数额在100万元以上的，应当认定为“数额巨大”。"⟩,
        .authoritativeInterpretation, "第8条第1款10万元数额较大、100万元数额巨大标准。"⟩,
       ⟨⟨⟨.pending "fashi-2022-5" "最高人民法院关于审理非法集资刑事案件具体应用法律若干问题的解释", "2022-03-01", 8, "2"⟩,
        "集资诈骗数额在50万元以上，同时具有本解释第三条第二款第三项情节的，应当认定为刑法第一百九十二条规定的“其他严重情节”。"⟩,
        .authoritativeInterpretation, "第8条第2款50万元叠加恶劣影响/严重后果认定其他严重情节。"⟩]
     conclusion := "具备非法集资属性、非法占有目的与诈骗方法且实际骗取数额满10_000_000分时构成集资诈骗罪；满100_000_000分或满50_000_000分并具严重情节时升入7年以上有期徒刑或无期徒刑档。"
     scopeNote := "actualFraudAmountFen 须按解释第8条第3款扣除案发前已归还数额（广告费、中介费、回扣等不予扣除）后输入。"
     assumptions := ["actualFraudAmountFen 以人民币整数分计（10万元 = 10_000_000分，100万元 = 100_000_000分）。"]
     externalFacts := ["非法占有目的（可结合解释第7条第2款八类情形核定）、诈骗方法、扣除案发前归还额后的实际骗取数额（分）及严重后果。"] },
   fun c =>
     let base := FactStatus.all [illegalPublicDepositQualifies.expected c,
       c.illegalPossessionPurpose, c.fraudulentMethod]
     let large := atLeastStatus 10_000_000 c.actualFraudAmountFen
     let hugeOrSerious :=
       (atLeastStatus 100_000_000 c.actualFraudAmountFen).or
         ((atLeastStatus 50_000_000 c.actualFraudAmountFen).and c.adverseSocialImpactOrSeriousConsequence)
     let liab := base.and large
     match liab with
     | .established =>
       match hugeOrSerious with
       | .established => (.established, some .sevenYearsOrMoreOrLife)
       | .negated => (.established, some .threeToSevenYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem relativesOrUnitSafeHarbor_iff (pub internal : FactStatus) :
    relativesOrUnitSafeHarbor.expected pub internal = .established ↔
      pub = .negated ∧ internal = .established := by
  simp [relativesOrUnitSafeHarbor, FactStatus.and_eq_established_iff, negative]

theorem illegalPublicDepositQualifies_iff (c : IllegalFundraisingCase) :
    illegalPublicDepositQualifies.expected c = .established ↔
      c.violatesFinancialManagementLaw = .established ∧
      c.element .illegality = .established ∧
      c.element .publicPromotion = .established ∧
      c.element .promisedRepaymentOrReturn = .established ∧
      c.element .unspecificSocialPublic = .established ∧
      c.relativesOrUnitSpecificTargetOnly = .negated := by
  simp [illegalPublicDepositQualifies, relativesOrUnitSafeHarbor,
    FactStatus.all, FactStatus.and_eq_established_iff, negative]
  intro _ _ hPub _ _ hNotRel
  rw [hPub, hNotRel]
  rfl

/-- 法释〔2022〕5号第 1 条第 2 款亲友或者单位内部特定对象非公开吸收资金排除定理。 -/
theorem relatives_or_unit_internal_excluded (c : IllegalFundraisingCase)
    (hNoPub : c.element .publicPromotion = .negated)
    (hInternal : c.relativesOrUnitSpecificTargetOnly = .established) :
    relativesOrUnitSafeHarbor.expected (c.element .publicPromotion)
      c.relativesOrUnitSpecificTargetOnly = .established ∧
    illegalPublicDepositQualifies.expected c = .negated ∧
    art176Sentencing.expected c = (.negated, none) ∧
    art192FundraisingFraudSentencing.expected c = (.negated, none) := by
  have hS : relativesOrUnitSafeHarbor.expected (c.element .publicPromotion)
      c.relativesOrUnitSpecificTargetOnly = .established := by
    simp [relativesOrUnitSafeHarbor, hNoPub, hInternal, FactStatus.not, FactStatus.and]
  have hQ : illegalPublicDepositQualifies.expected c = .negated := by
    simp [illegalPublicDepositQualifies, hNoPub, hInternal, FactStatus.all, FactStatus.not, fact_absorb]
  refine ⟨hS, hQ, ?_, ?_⟩
  · simp [art176Sentencing, hQ, FactStatus.all, fact_absorb]
  · simp [art192FundraisingFraudSentencing, hQ, FactStatus.all, fact_absorb]

theorem art176PreProsecutionMitigation_iff (c : IllegalFundraisingCase) :
    art176PreProsecutionMitigation.expected c = .established ↔
      (art176Sentencing.expected c).1 = .established ∧
      c.beforePublicProsecution = .established ∧
      c.activeRestitution = .established ∧
      c.reducedHarmResult = .established := by
  simp [art176PreProsecutionMitigation, FactStatus.all, FactStatus.and_eq_established_iff]

theorem art192FundraisingFraud_iff (c : IllegalFundraisingCase) :
    (art192FundraisingFraudSentencing.expected c).1 = .established ↔
      illegalPublicDepositQualifies.expected c = .established ∧
      c.illegalPossessionPurpose = .established ∧
      c.fraudulentMethod = .established ∧
      10_000_000 ≤ c.actualFraudAmountFen := by
  simp only [art192FundraisingFraudSentencing, layered_fst]
  simp [FactStatus.all, FactStatus.and_eq_established_iff, (atLeastStatus_iff _ _).1]
  grind

/-- 第 176 条与第 192 条按 `illegalPossessionPurpose`（非法占有目的）严格分流与刑档跃升定理：
同一 100 万元（`100_000_000` 分）使用欺诈手段的非法集资，无非法占有目的时仅入第 176 条第一档（`≤ 36` 个月），
具备非法占有目的时排斥第 176 条并直接跃升入第 192 条第二档最高刑（`≥ 84` 个月有期徒刑或无期徒刑）。 -/
theorem art176_vs_art192_possession_purpose_bifurcation :
    let base : IllegalFundraisingCase := {
      violatesFinancialManagementLaw := .established
      element := fun _ => .established
      relativesOrUnitSpecificTargetOnly := .negated
      disruptsFinancialOrder := .established
      absorbedAmountFen := 100_000_000
      depositorCount := 10
      directLossFen := 0
      priorFundraisingCriminalPursuit := .negated
      priorAdminPenaltyWithinTwoYears := .negated
      adverseSocialImpactOrSeriousConsequence := .negated
      beforePublicProsecution := .established
      activeRestitution := .established
      reducedHarmResult := .established
      illegalPossessionPurpose := .negated
      fraudulentMethod := .established
      actualFraudAmountFen := 100_000_000
    }
    -- 无非法占有目的：构成第176条基本档（≤ 36个月），不构成第192条，且满足公诉前退赃从宽
    art176Sentencing.expected base = (.established, some .upToThreeYears) ∧
    art192FundraisingFraudSentencing.expected base = (.negated, none) ∧
    art176PreProsecutionMitigation.expected base = .established ∧
    -- 提起公诉后退赃退赔（beforePublicProsecution = .negated）：不满足第176条第3款法定从宽门槛
    art176PreProsecutionMitigation.expected { base with beforePublicProsecution := .negated } = .negated ∧
    -- 具备非法占有目的：排斥第176条，且100万元在集资诈骗罪直接触发“数额巨大”（7年以上有期徒刑或无期徒刑）
    art176Sentencing.expected { base with illegalPossessionPurpose := .established } = (.negated, none) ∧
    art192FundraisingFraudSentencing.expected { base with illegalPossessionPurpose := .established } =
      (.established, some .sevenYearsOrMoreOrLife) := by
  decide

/-- 法释〔2022〕5号第 3、4、5、8 条全量数额（分）与人数 ±1 精确边界核验定理。 -/
theorem fundraising_all_tier_boundaries :
    let c0 : IllegalFundraisingCase := {
      violatesFinancialManagementLaw := .established
      element := fun _ => .established
      relativesOrUnitSpecificTargetOnly := .negated
      disruptsFinancialOrder := .established
      absorbedAmountFen := 0
      depositorCount := 0
      directLossFen := 0
      priorFundraisingCriminalPursuit := .negated
      priorAdminPenaltyWithinTwoYears := .negated
      adverseSocialImpactOrSeriousConsequence := .negated
      beforePublicProsecution := .negated
      activeRestitution := .negated
      reducedHarmResult := .negated
      illegalPossessionPurpose := .negated
      fraudulentMethod := .negated
      actualFraudAmountFen := 0
    }
    let cf : IllegalFundraisingCase :=
      { c0 with illegalPossessionPurpose := .established, fraudulentMethod := .established }
    -- 第176条第1档标准路径：100万元、150人、50万元损失 ±1 边界
    art176Sentencing.expected { c0 with absorbedAmountFen := 99_999_999 } = (.negated, none) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 100_000_000 } = (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with depositorCount := 149 } = (.negated, none) ∧
    art176Sentencing.expected { c0 with depositorCount := 150 } = (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 49_999_999 } = (.negated, none) ∧
    art176Sentencing.expected { c0 with directLossFen := 50_000_000 } = (.established, some .upToThreeYears) ∧
    -- 第176条第1档折半叠加路径：50万元吸收额或25万元损失 + 前科/二年内行政处罚/严重后果
    art176Sentencing.expected { c0 with absorbedAmountFen := 49_999_999, priorFundraisingCriminalPursuit := .established } =
      (.negated, none) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 50_000_000, priorFundraisingCriminalPursuit := .established } =
      (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 24_999_999, priorAdminPenaltyWithinTwoYears := .established } =
      (.negated, none) ∧
    art176Sentencing.expected { c0 with directLossFen := 25_000_000, priorAdminPenaltyWithinTwoYears := .established } =
      (.established, some .upToThreeYears) ∧
    -- 第176条第2档（3—10年）：500万元、500人、250万元损失，及250万元/150万元+恶劣影响 ±1 边界
    art176Sentencing.expected { c0 with absorbedAmountFen := 499_999_999 } = (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 500_000_000 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with depositorCount := 499 } = (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with depositorCount := 500 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 249_999_999 } = (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 250_000_000 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 249_999_999, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 250_000_000, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 149_999_999, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .upToThreeYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 150_000_000, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .threeToTenYears) ∧
    -- 第176条第3档（10年以上）：5000万元、5000人、2500万元损失，及2500万元/1500万元+恶劣影响 ±1 边界
    art176Sentencing.expected { c0 with absorbedAmountFen := 4_999_999_999 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 5_000_000_000 } = (.established, some .tenYearsOrMore) ∧
    art176Sentencing.expected { c0 with depositorCount := 4999 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with depositorCount := 5000 } = (.established, some .tenYearsOrMore) ∧
    art176Sentencing.expected { c0 with directLossFen := 2_499_999_999 } = (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 2_500_000_000 } = (.established, some .tenYearsOrMore) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 2_499_999_999, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 2_500_000_000, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .tenYearsOrMore) ∧
    art176Sentencing.expected { c0 with directLossFen := 1_499_999_999, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .threeToTenYears) ∧
    art176Sentencing.expected { c0 with directLossFen := 1_500_000_000, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .tenYearsOrMore) ∧
    -- 第176条高档情节待查与基础待查分支
    art176Sentencing.expected { c0 with absorbedAmountFen := 250_000_000, adverseSocialImpactOrSeriousConsequence := .undetermined } =
      (.established, none) ∧
    art176Sentencing.expected { c0 with absorbedAmountFen := 100_000_000, disruptsFinancialOrder := .undetermined } =
      (.undetermined, none) ∧
    -- 第192条集资诈骗罪：10万元入罪、50万元+恶劣影响升档、100万元升档 ±1 边界及待查分支
    art192FundraisingFraudSentencing.expected { cf with actualFraudAmountFen := 9_999_999 } = (.negated, none) ∧
    art192FundraisingFraudSentencing.expected { cf with actualFraudAmountFen := 10_000_000 } =
      (.established, some .threeToSevenYears) ∧
    art192FundraisingFraudSentencing.expected
      { cf with actualFraudAmountFen := 49_999_999, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .threeToSevenYears) ∧
    art192FundraisingFraudSentencing.expected
      { cf with actualFraudAmountFen := 50_000_000, adverseSocialImpactOrSeriousConsequence := .established } =
      (.established, some .sevenYearsOrMoreOrLife) ∧
    art192FundraisingFraudSentencing.expected { cf with actualFraudAmountFen := 99_999_999 } =
      (.established, some .threeToSevenYears) ∧
    art192FundraisingFraudSentencing.expected { cf with actualFraudAmountFen := 100_000_000 } =
      (.established, some .sevenYearsOrMoreOrLife) ∧
    art192FundraisingFraudSentencing.expected
      { cf with actualFraudAmountFen := 50_000_000, adverseSocialImpactOrSeriousConsequence := .undetermined } =
      (.established, none) ∧
    art192FundraisingFraudSentencing.expected
      { cf with actualFraudAmountFen := 10_000_000, fraudulentMethod := .undetermined } =
      (.undetermined, none) := by
  dsimp only
  and_intros <;> decide

/-! ## 第三部分：第 213、214、215、217、219 条侵犯知识产权犯罪 × 法释〔2025〕5号（2025-04-26 施行） -/

/-- 刑法修正案（十一）统一后的侵犯知识产权五罪（第 213、214、215、217、219 条）两档有期徒刑结构：
第一档三年以下有期徒刑（删去原拘役主刑），第二档由原三至七年统一提高为三年以上十年以下有期徒刑。 -/
@[legal_model, legal_non_action] inductive IpCustodialTier where
  | upToThreeYears
  | threeToTenYears
  deriving DecidableEq, Repr

@[legal_model] def ipCustodialTiers : LegalModel (List IpCustodialTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 213, "1"⟩,
        "未经注册商标所有人许可，在同一种商品、服务上使用与其注册商标相同的商标，情节严重的，处三年以下有期徒刑，并处或者单处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 214, "1"⟩,
        "销售明知是假冒注册商标的商品，违法所得数额较大或者有其他严重情节的，处三年以下有期徒刑，并处或者单处罚金；违法所得数额巨大或者有其他特别严重情节的，处三年以上十年以下有期徒刑，并处罚金。"⟩,
        .relatedProvision, "第214条同一两档法定刑结构。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 215, "1"⟩,
        "伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识，情节严重的，处三年以下有期徒刑，并处或者单处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金。"⟩,
        .relatedProvision, "第215条同一两档法定刑结构。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1"⟩,
        "以营利为目的，有下列侵犯著作权或者与著作权有关的权利的情形之一，违法所得数额较大或者有其他严重情节的，处三年以下有期徒刑，并处或者单处罚金；违法所得数额巨大或者有其他特别严重情节的，处三年以上十年以下有期徒刑，并处罚金："⟩,
        .relatedProvision, "第217条同一两档法定刑结构。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 219, "1"⟩,
        "有下列侵犯商业秘密行为之一，情节严重的，处三年以下有期徒刑，并处或者单处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金："⟩,
        .relatedProvision, "第219条同一两档法定刑结构。"⟩]
     conclusion := "第213、214、215、217、219条五罪共用三年以下有期徒刑与三年以上十年以下有期徒刑两档自由刑结构。"
     scopeNote := "罚金按法释〔2025〕5号第25条（违法所得1至10倍或非法经营额50%至1倍等）另行核定。" },
   [.upToThreeYears, .threeToTenYears]⟩

@[legal_model] def ipCustodialTierTerms :
    LegalModel.EnumerationMapping ipCustodialTiers where
  entries := [
    ("处三年以下有期徒刑，并处或者单处罚金", [.upToThreeYears]),
    ("处三年以上十年以下有期徒刑，并处罚金", [.threeToTenYears])]

/-- 刑法第 213 条假冒注册商标罪保护的两类核定使用对象（刑法修正案（十一）新增“服务”商标）。 -/
@[legal_model, legal_non_action] inductive TrademarkTargetKind where
  | goods
  | service
  deriving DecidableEq, Repr

@[legal_model] def trademarkTargetKinds : LegalModel (List TrademarkTargetKind) :=
  ⟨{ source := ipCustodialTiers.reading.source
     methods := [.literal]
     conclusion := "第213条假冒注册商标罪覆盖同一种商品与同一种服务两类注册商标。"
     scopeNote := "同一种商品、服务的认定标准按法释〔2025〕5号第1条比较核定使用与实际生产销售/提供范围。" },
   [.goods, .service]⟩

@[legal_model] def trademarkTargetKindTerms :
    LegalModel.EnumerationMapping trademarkTargetKinds where
  entries := [("商品", [.goods]), ("服务", [.service])]

/-- 法释〔2025〕5号第 3 条第 1 款假冒商品注册商标“情节严重”的单一商标与两种以上注册商标阈值（分，`1 万元 = 1_000_000 分`）：
- 单一商品商标：违法所得 `3_000_000` 分（3 万元）或非法经营数额 `5_000_000` 分（5 万元）；
- 两种以上不同来源商品商标（或二年内再犯）：违法所得 `2_000_000` 分（2 万元）或非法经营数额 `3_000_000` 分（3 万元）。 -/
@[legal_model] def art213GoodsThresholdsFen : LegalModel ((Nat × Nat) × (Nat × Nat)) :=
  ⟨{ source := ⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "1"⟩,
        "未经注册商标所有人许可，在同一种商品上使用与其注册商标相同的商标，具有下列情形之一的，应当认定为刑法第二百一十三条规定的“情节严重”："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "1.1"⟩,
        "（一）违法所得数额在三万元以上或者非法经营数额在五万元以上的；"⟩, .relatedProvision, "单一商品商标3万/5万元标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "1.2"⟩,
        "（二）假冒两种以上注册商标，违法所得数额在二万元以上或者非法经营数额在三万元以上的；"⟩, .relatedProvision, "两种以上商品商标2万/3万元标准。"⟩]
     conclusion := "假冒两种以上商品注册商标的违法所得门槛（2万元）与非法经营额门槛（3万元）均严格低于单一商标（3万元、5万元）。"
     scopeNote := "首对为单一商品商标（违法所得分, 非法经营分），次对为两种以上商品商标（违法所得分, 非法经营分）。"
     assumptions := ["金额统一折算为人民币整数分（1 元 = 100 分，1 万元 = 1_000_000 分）。"] },
   ((3_000_000, 5_000_000), (2_000_000, 3_000_000))⟩

/-- 假冒注册商标罪（第 213 条 × 法释〔2025〕5号第 3、7 条）核验事实：
区分商品注册商标与服务注册商标，并按解释第 7 条第 1 款核定“识别不同商品、服务来源”的注册商标种数。 -/
@[legal_model] structure Art213TrademarkCase where
  withoutOwnerPermission : FactStatus
  identicalTrademarkUsed : FactStatus
  sameTargetUsed : TrademarkTargetKind → FactStatus
  distinctSourceGoodsMarkCount : Nat
  distinctSourceServiceMarkCount : Nat
  distinctSourceTotalMarkCount : Nat
  recidivismWithinTwoYears : FactStatus
  goodsIllegalGainFen : Nat
  goodsIllegalBusinessFen : Nat
  serviceIllegalGainFen : Nat

/-- 刑法第 213 条 × 法释〔2025〕5号第 3 条第 1—4 款及第 7 条第 1 款定罪量刑模型：
涵盖商品商标（第 1 款）、服务商标（第 2 款：单一 5 万元 / 两种以上或二年内再犯 3 万元）、商品+服务混合累计（第 3 款），
以及“情节特别严重”按前三款相应标准十倍以上（第 4 款）升入 3—10 年有期徒刑。 -/
@[legal_model] def art213Sentencing :
    LegalModel (Art213TrademarkCase → FactStatus × Option IpCustodialTier) :=
  ⟨{ source := ipCustodialTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨art213GoodsThresholdsFen.reading.source, .authoritativeInterpretation, "第3条第1款商品商标情节严重标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "2"⟩,
        "未经注册商标所有人许可，在同一种服务上使用与其注册商标相同的商标，具有下列情形之一的，应当认定为刑法第二百一十三条规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第3条第2款服务商标5万元/3万元标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "3"⟩,
        "既假冒商品注册商标，又假冒服务注册商标，假冒商品注册商标的违法所得数额不足本条第一款规定标准，但与假冒服务注册商标的违法所得数额合计达到本条第二款规定标准的，应当认定为刑法第二百一十三条规定的“情节严重”。"⟩,
        .authoritativeInterpretation, "第3条第3款商品与服务商标违法所得合并计算规则。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 3, "4"⟩,
        "违法所得数额、非法经营数额达到本条前三款相应规定标准十倍以上的，应当认定为刑法第二百一十三条规定的“情节特别严重”。"⟩,
        .authoritativeInterpretation, "第3条第4款十倍升档标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 7, "1"⟩,
        "本解释所称“两种以上注册商标”，是指识别商品、服务不同来源的两种以上注册商标。虽然注册商标不同，但在同一种商品、服务上使用，均指向同一商品、服务来源的，不应当认定为“两种以上注册商标”。"⟩,
        .authoritativeInterpretation, "第7条第1款不同来源商标计数规则。"⟩]
     conclusion := "按商品、服务及混合路径分别核对1倍入罪门槛与10倍升档门槛；指向同一来源的多个商标不适用两种以上降档门槛。"
     scopeNote := "仅核定数额与商标来源种数路径，第3条第1、2款第4项其他情节严重情形由外部事实另核。"
     assumptions := ["违法所得数额与非法经营数额均以人民币整数分计。"]
     externalFacts := ["未经注册商标所有人许可、相同商标认定、同种商品/服务认定、指向不同来源的商标数量、二年内第213—215条受罚史及各项数额（分）。"] },
   fun c =>
     let authAndSameMark := c.withoutOwnerPermission.and c.identicalTrademarkUsed
     let goodsReduced := (atLeastStatus 2 c.distinctSourceGoodsMarkCount).or c.recidivismWithinTwoYears
     let serviceReduced := (atLeastStatus 2 c.distinctSourceServiceMarkCount).or c.recidivismWithinTwoYears
     let mixedReduced := (atLeastStatus 2 c.distinctSourceTotalMarkCount).or c.recidivismWithinTwoYears
     let goodsSerious :=
       (c.sameTargetUsed .goods).and
         ((atLeastStatus 3_000_000 c.goodsIllegalGainFen).or
           ((atLeastStatus 5_000_000 c.goodsIllegalBusinessFen).or
             (goodsReduced.and ((atLeastStatus 2_000_000 c.goodsIllegalGainFen).or
               (atLeastStatus 3_000_000 c.goodsIllegalBusinessFen)))))
     let serviceSerious :=
       (c.sameTargetUsed .service).and
         ((atLeastStatus 5_000_000 c.serviceIllegalGainFen).or
           (serviceReduced.and (atLeastStatus 3_000_000 c.serviceIllegalGainFen)))
     let combinedGain := c.goodsIllegalGainFen + c.serviceIllegalGainFen
     let mixedSerious :=
       ((c.sameTargetUsed .goods).and (c.sameTargetUsed .service)).and
         ((atLeastStatus 5_000_000 combinedGain).or
           (mixedReduced.and (atLeastStatus 3_000_000 combinedGain)))
     let anySerious := goodsSerious.or (serviceSerious.or mixedSerious)
     let goodsEsp :=
       (c.sameTargetUsed .goods).and
         ((atLeastStatus 30_000_000 c.goodsIllegalGainFen).or
           ((atLeastStatus 50_000_000 c.goodsIllegalBusinessFen).or
             (goodsReduced.and ((atLeastStatus 20_000_000 c.goodsIllegalGainFen).or
               (atLeastStatus 30_000_000 c.goodsIllegalBusinessFen)))))
     let serviceEsp :=
       (c.sameTargetUsed .service).and
         ((atLeastStatus 50_000_000 c.serviceIllegalGainFen).or
           (serviceReduced.and (atLeastStatus 30_000_000 c.serviceIllegalGainFen)))
     let mixedEsp :=
       ((c.sameTargetUsed .goods).and (c.sameTargetUsed .service)).and
         ((atLeastStatus 50_000_000 combinedGain).or
           (mixedReduced.and (atLeastStatus 30_000_000 combinedGain)))
     let anyEsp := goodsEsp.or (serviceEsp.or mixedEsp)
     let liab := authAndSameMark.and anySerious
     match liab with
     | .established =>
       match anyEsp with
       | .established => (.established, some .threeToTenYears)
       | .negated => (.established, some .upToThreeYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

/-- 第 213 条单一商标与两种以上不同来源商标门槛严格优超定理（`twoMarksThreshold < singleMarkThreshold`）及同源多标排除证明。 -/
theorem art213_twoMarks_strictly_dominates_singleMark :
    let base : Art213TrademarkCase := {
      withoutOwnerPermission := .established
      identicalTrademarkUsed := .established
      sameTargetUsed := fun | .goods => .established | .service => .negated
      distinctSourceGoodsMarkCount := 1
      distinctSourceServiceMarkCount := 0
      distinctSourceTotalMarkCount := 1
      recidivismWithinTwoYears := .negated
      goodsIllegalGainFen := 0
      goodsIllegalBusinessFen := 3_000_000
      serviceIllegalGainFen := 0
    }
    art213GoodsThresholdsFen.expected.2.1 < art213GoodsThresholdsFen.expected.1.1 ∧
    art213GoodsThresholdsFen.expected.2.2 < art213GoodsThresholdsFen.expected.1.2 ∧
    -- 非法经营额 3 万元（3_000_000 分）：单一商标（含虽多标但同源即 distinctSourceGoodsMarkCount = 1）不构罪，两种不同来源商标构罪
    art213Sentencing.expected base = (.negated, none) ∧
    art213Sentencing.expected { base with distinctSourceGoodsMarkCount := 2, distinctSourceTotalMarkCount := 2 } =
      (.established, some .upToThreeYears) ∧
    -- 单一商品商标 ±1 分入罪与 10 倍升档边界（3万/5万 与 30万/50万；含 3.5万元 = 3_500_000 分正例回归）
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 4_999_999 } = (.negated, none) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 5_000_000 } = (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 2_999_999 } = (.negated, none) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 3_000_000 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 3_500_000 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 49_999_999 } = (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 50_000_000 } = (.established, some .threeToTenYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 29_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 30_000_000 } =
      (.established, some .threeToTenYears) ∧
    -- 两种不同来源商品商标 ±1 分入罪与 10 倍升档边界（2万/3万 与 20万/30万）
    art213Sentencing.expected { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 2_999_999 } =
      (.negated, none) ∧
    art213Sentencing.expected
      { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 1_999_999 } =
      (.negated, none) ∧
    art213Sentencing.expected
      { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 2_000_000 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 29_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 30_000_000 } =
      (.established, some .threeToTenYears) ∧
    art213Sentencing.expected
      { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 19_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected
      { base with distinctSourceGoodsMarkCount := 2, goodsIllegalBusinessFen := 0, goodsIllegalGainFen := 20_000_000 } =
      (.established, some .threeToTenYears) := by
  decide

/-- 第 213 条服务注册商标与商品+服务混合累计（法释〔2025〕5号第 3 条第 2—4 款）±1 分边界定理。 -/
theorem art213_service_and_mixed_boundaries :
    let svc : Art213TrademarkCase := {
      withoutOwnerPermission := .established
      identicalTrademarkUsed := .established
      sameTargetUsed := fun | .goods => .negated | .service => .established
      distinctSourceGoodsMarkCount := 0
      distinctSourceServiceMarkCount := 1
      distinctSourceTotalMarkCount := 1
      recidivismWithinTwoYears := .negated
      goodsIllegalGainFen := 0
      goodsIllegalBusinessFen := 0
      serviceIllegalGainFen := 0
    }
    let mix : Art213TrademarkCase := {
      svc with
      sameTargetUsed := fun _ => .established
      distinctSourceGoodsMarkCount := 1
      distinctSourceServiceMarkCount := 1
      distinctSourceTotalMarkCount := 2
      goodsIllegalGainFen := 1_500_000
      serviceIllegalGainFen := 1_499_999
    }
    -- 单一服务商标：5万元（5_000_000分）入罪，50万元（50_000_000分）十倍升档
    art213Sentencing.expected { svc with serviceIllegalGainFen := 4_999_999 } = (.negated, none) ∧
    art213Sentencing.expected { svc with serviceIllegalGainFen := 5_000_000 } = (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { svc with serviceIllegalGainFen := 49_999_999 } = (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { svc with serviceIllegalGainFen := 50_000_000 } = (.established, some .threeToTenYears) ∧
    -- 两种不同来源服务商标（或二年内再犯）：3万元入罪，30万元十倍升档
    art213Sentencing.expected { svc with distinctSourceServiceMarkCount := 2, serviceIllegalGainFen := 2_999_999 } =
      (.negated, none) ∧
    art213Sentencing.expected { svc with distinctSourceServiceMarkCount := 2, serviceIllegalGainFen := 3_000_000 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { svc with distinctSourceServiceMarkCount := 2, serviceIllegalGainFen := 29_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { svc with distinctSourceServiceMarkCount := 2, serviceIllegalGainFen := 30_000_000 } =
      (.established, some .threeToTenYears) ∧
    -- 商品+服务混合累计（第3款）：商品获利 1_500_000 + 服务获利 1_500_000 = 3_000_000（跨类两种来源商标）入罪，十倍升档
    art213Sentencing.expected mix = (.negated, none) ∧
    art213Sentencing.expected { mix with serviceIllegalGainFen := 1_500_000 } = (.established, some .upToThreeYears) ∧
    art213Sentencing.expected
      { mix with distinctSourceTotalMarkCount := 1, goodsIllegalGainFen := 2_000_000, serviceIllegalGainFen := 2_999_999 } =
      (.negated, none) ∧
    art213Sentencing.expected
      { mix with distinctSourceTotalMarkCount := 1, goodsIllegalGainFen := 2_000_000, serviceIllegalGainFen := 3_000_000 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected
      { mix with distinctSourceTotalMarkCount := 1, goodsIllegalGainFen := 20_000_000, serviceIllegalGainFen := 29_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected
      { mix with distinctSourceTotalMarkCount := 1, goodsIllegalGainFen := 20_000_000, serviceIllegalGainFen := 30_000_000 } =
      (.established, some .threeToTenYears) ∧
    art213Sentencing.expected { mix with goodsIllegalGainFen := 15_000_000, serviceIllegalGainFen := 14_999_999 } =
      (.established, some .upToThreeYears) ∧
    art213Sentencing.expected { mix with goodsIllegalGainFen := 15_000_000, serviceIllegalGainFen := 15_000_000 } =
      (.established, some .threeToTenYears) ∧
    art213Sentencing.expected
      { mix with
        goodsIllegalGainFen := 15_000_000
        serviceIllegalGainFen := 15_000_000
        recidivismWithinTwoYears := .undetermined
        distinctSourceTotalMarkCount := 1
        goodsIllegalBusinessFen := 5_000_000 } = (.established, none) ∧
    art213Sentencing.expected
      { mix with withoutOwnerPermission := .undetermined, serviceIllegalGainFen := 1_500_000 } =
      (.undetermined, none) := by
  decide

/-- 销售假冒注册商标的商品罪（第 214 条 × 法释〔2025〕5号第 5 条）核验事实：
涵盖违法所得数额、已销售金额、尚未销售商品的货值金额及二年内第 213—215 条受罚史。 -/
@[legal_model] structure Art214CounterfeitSaleCase where
  sellsOrHoldsForSaleCounterfeitGoods : FactStatus
  knowsCounterfeitTrademark : FactStatus
  recidivismWithinTwoYears : FactStatus
  illegalGainFen : Nat
  salesAmountFen : Nat
  unsoldGoodsValueFen : Nat

/-- 刑法第 214 条 × 法释〔2025〕5号第 5 条第 1、2 款定罪量刑模型：
- 第一档（`≤ 36` 个月）：
  - 一般情形：违法所得 `≥ 3万元`（`3_000_000` 分），或销售金额 `≥ 5万元`（`5_000_000` 分），
    或尚未销售货值金额 / 已销金额与未销货值合计达到销售金额标准 **3 倍**以上（`15万元` = `15_000_000` 分）；
  - 二年内再犯：违法所得 `≥ 2万元`（`2_000_000` 分），或销售金额 `≥ 3万元`（`3_000_000` 分），
    或未销货值 / 已销与未销合计达到 **3 倍**以上（`9万元` = `9_000_000` 分）；
- 第二档（`36—120` 个月）：上述相应标准 **10 倍**以上（`30万`/`50万`/`150万元`，再犯 `20万`/`30万`/`90万元`）。 -/
@[legal_model] def art214Sentencing :
    LegalModel (Art214CounterfeitSaleCase → FactStatus × Option IpCustodialTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 214, "1"⟩,
        "销售明知是假冒注册商标的商品，违法所得数额较大或者有其他严重情节的，处三年以下有期徒刑，并处或者单处罚金；违法所得数额巨大或者有其他特别严重情节的，处三年以上十年以下有期徒刑，并处罚金。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 5, "1"⟩,
        "销售明知是假冒注册商标的商品，违法所得数额在三万元以上的，应当认定为刑法第二百一十四条规定的“违法所得数额较大”；具有下列情形之一的，应当认定为刑法第二百一十四条规定的“其他严重情节”："⟩,
        .authoritativeInterpretation, "第5条第1款3万元违法所得与5万元销售金额标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 5, "1.2"⟩,
        "（二）二年内因实施刑法第二百一十三条至第二百一十五条规定的行为受过刑事处罚或者行政处罚后再次实施，违法所得数额在二万元以上或者销售金额在三万元以上的；"⟩,
        .authoritativeInterpretation, "第5条第1款第2项二年内再犯2万/3万元标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 5, "1.3"⟩,
        "（三）假冒注册商标的商品尚未销售，货值金额达到本款前两项规定的销售金额标准三倍以上，或者已销售商品的销售金额不足本款前两项标准，但与尚未销售商品的货值金额合计达到本款前两项规定的销售金额标准三倍以上的。"⟩,
        .authoritativeInterpretation, "第5条第1款第3项未销售货值及已销未销合计三倍未遂入罪规则。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 5, "2"⟩,
        "违法所得数额、销售金额、货值金额或者销售金额与货值金额合计达到本条前款相应规定标准十倍以上的，应当认定为刑法第二百一十四条规定的“违法所得数额巨大或者有其他特别严重情节”。"⟩,
        .authoritativeInterpretation, "第5条第2款十倍升档标准。"⟩]
     conclusion := "明知是假冒注册商标的商品而销售（含待售），按一般或二年内再犯路径分别核验违法所得、销售金额、未销或合计货值3倍入罪线及其10倍升档线。"
     scopeNote := "第213条假冒注册商标犯罪人又销售本人假冒商品的，按解释第8条第1款以第213条一罪论处，不重复适用本条。"
     assumptions := ["illegalGainFen、salesAmountFen、unsoldGoodsValueFen 均以人民币整数分计。"]
     externalFacts := ["销售或待售行为、明知事实（可结合解释第4条核定）、二年内受罚史及违法所得、销售金额、未销货值（分）。"] },
   fun c =>
     let base := c.sellsOrHoldsForSaleCounterfeitGoods.and c.knowsCounterfeitTrademark
     let totalValue := c.salesAmountFen + c.unsoldGoodsValueFen
     let stdTier1 :=
       (atLeastStatus 3_000_000 c.illegalGainFen).or
         ((atLeastStatus 5_000_000 c.salesAmountFen).or (atLeastStatus 15_000_000 totalValue))
     let recTier1 :=
       c.recidivismWithinTwoYears.and
         ((atLeastStatus 2_000_000 c.illegalGainFen).or
           ((atLeastStatus 3_000_000 c.salesAmountFen).or (atLeastStatus 9_000_000 totalValue)))
     let stdTier2 :=
       (atLeastStatus 30_000_000 c.illegalGainFen).or
         ((atLeastStatus 50_000_000 c.salesAmountFen).or (atLeastStatus 150_000_000 totalValue))
     let recTier2 :=
       c.recidivismWithinTwoYears.and
         ((atLeastStatus 20_000_000 c.illegalGainFen).or
           ((atLeastStatus 30_000_000 c.salesAmountFen).or (atLeastStatus 90_000_000 totalValue)))
     let liab := base.and (stdTier1.or recTier1)
     let huge := stdTier2.or recTier2
     match liab with
     | .established =>
       match huge with
       | .established => (.established, some .threeToTenYears)
       | .negated => (.established, some .upToThreeYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem art214Sentencing_iff (c : Art214CounterfeitSaleCase) :
    (art214Sentencing.expected c).1 = .established ↔
      c.sellsOrHoldsForSaleCounterfeitGoods = .established ∧
      c.knowsCounterfeitTrademark = .established ∧
      (3_000_000 ≤ c.illegalGainFen ∨ 5_000_000 ≤ c.salesAmountFen ∨
        15_000_000 ≤ c.salesAmountFen + c.unsoldGoodsValueFen ∨
        (c.recidivismWithinTwoYears = .established ∧
          (2_000_000 ≤ c.illegalGainFen ∨ 3_000_000 ≤ c.salesAmountFen ∨
            9_000_000 ≤ c.salesAmountFen + c.unsoldGoodsValueFen))) := by
  simp only [art214Sentencing, layered_fst]
  simp [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1]
  grind

/-- 第 214 条违法所得、销售金额、未销售 3 倍货值未遂规则及 10 倍升档 ±1 分边界定理。 -/
theorem art214_unsold_threefold_and_tenfold_boundaries :
    let c0 : Art214CounterfeitSaleCase := {
      sellsOrHoldsForSaleCounterfeitGoods := .established
      knowsCounterfeitTrademark := .established
      recidivismWithinTwoYears := .negated
      illegalGainFen := 0
      salesAmountFen := 0
      unsoldGoodsValueFen := 0
    }
    let cr : Art214CounterfeitSaleCase := { c0 with recidivismWithinTwoYears := .established }
    -- 一般情形：3万违法所得、5万销售金额、15万（3倍）未销/合计货值 ±1 分入罪边界
    art214Sentencing.expected { c0 with illegalGainFen := 2_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { c0 with illegalGainFen := 3_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 4_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 5_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with unsoldGoodsValueFen := 14_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { c0 with unsoldGoodsValueFen := 15_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 4_000_000, unsoldGoodsValueFen := 10_999_999 } =
      (.negated, none) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 4_000_000, unsoldGoodsValueFen := 11_000_000 } =
      (.established, some .upToThreeYears) ∧
    -- 一般情形 10 倍升档：30万违法所得、50万销售金额、150万未销/合计货值 ±1 分边界
    art214Sentencing.expected { c0 with illegalGainFen := 29_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with illegalGainFen := 30_000_000 } = (.established, some .threeToTenYears) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 49_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with salesAmountFen := 50_000_000 } = (.established, some .threeToTenYears) ∧
    art214Sentencing.expected { c0 with unsoldGoodsValueFen := 149_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { c0 with unsoldGoodsValueFen := 150_000_000 } = (.established, some .threeToTenYears) ∧
    -- 二年内再犯：2万违法所得、3万销售金额、9万（3倍）未销货值及其 10 倍（20万、30万、90万）±1 分边界
    art214Sentencing.expected { cr with illegalGainFen := 1_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { cr with illegalGainFen := 2_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with salesAmountFen := 2_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { cr with salesAmountFen := 3_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with unsoldGoodsValueFen := 8_999_999 } = (.negated, none) ∧
    art214Sentencing.expected { cr with unsoldGoodsValueFen := 9_000_000 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with illegalGainFen := 19_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with illegalGainFen := 20_000_000 } = (.established, some .threeToTenYears) ∧
    art214Sentencing.expected { cr with salesAmountFen := 29_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with salesAmountFen := 30_000_000 } = (.established, some .threeToTenYears) ∧
    art214Sentencing.expected { cr with unsoldGoodsValueFen := 89_999_999 } = (.established, some .upToThreeYears) ∧
    art214Sentencing.expected { cr with unsoldGoodsValueFen := 90_000_000 } = (.established, some .threeToTenYears) ∧
    art214Sentencing.expected { c0 with illegalGainFen := 20_000_000, recidivismWithinTwoYears := .undetermined } =
      (.established, none) ∧
    art214Sentencing.expected { c0 with illegalGainFen := 3_000_000, knowsCounterfeitTrademark := .undetermined } =
      (.undetermined, none) := by
  dsimp only
  and_intros <;> decide

/-- 非法制造、销售非法制造的注册商标标识罪（第 215 条 × 法释〔2025〕5号第 6 条）核验事实。 -/
@[legal_model] structure Art215TrademarkBadgeCase where
  manufacturesOrSellsIllegalBadges : FactStatus
  sellingOthersIllegalBadges : FactStatus
  distinctSourceMarkCount : Nat
  recidivismWithinTwoYears : FactStatus
  completedOrSoldBadgeCount : Nat
  unsoldOthersBadgeCount : Nat
  illegalGainFen : Nat
  illegalBusinessFen : Nat

/-- 刑法第 215 条 × 法释〔2025〕5号第 6 条第 1、2 款定罪量刑模型：
- 第一档“情节严重”（`≤ 36` 个月）：
  - 单一商标：标识 `≥ 10_000` 件，或违法所得 `≥ 2万元`（`2_000_000` 分），或非法经营额 `≥ 3万元`（`3_000_000` 分）；
  - 两种以上不同来源商标或二年内再犯：标识 `≥ 5_000` 件，或违法所得 `≥ 1万元`（`1_000_000` 分），或非法经营额 `≥ 2万元`（`2_000_000` 分）；
  - 销售他人非法制造的注册商标标识尚未销售或部分销售的，未销或合计标识件数达上述标准 **3 倍**以上（`30_000` 件或 `15_000` 件）；
- 第二档“情节特别严重”（`36—120` 个月）：法释〔2025〕5号第 6 条第 2 款明定为前款相应标准的 **五倍以上**（`5×`，区别于第 213、214、217、219 条的十倍）。 -/
@[legal_model] def art215Sentencing :
    LegalModel (Art215TrademarkBadgeCase → FactStatus × Option IpCustodialTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 215, "1"⟩,
        "伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识，情节严重的，处三年以下有期徒刑，并处或者单处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 6, "1"⟩,
        "伪造、擅自制造他人注册商标标识或者销售伪造、擅自制造的注册商标标识，具有下列情形之一的，应当认定为刑法第二百一十五条规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第6条第1款1万件/2万元/3万元及多标或再犯5千件/1万元/2万元标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 6, "1.4"⟩,
        "（四）销售他人非法制造的注册商标标识，尚未销售的标识数量达到本款前三项规定标准三倍以上，或者已销售的标识数量不足本款前三项标准，但与尚未销售的标识数量合计达到本款前三项规定标准三倍以上的；"⟩,
        .authoritativeInterpretation, "第6条第1款第4项销售他人非法制造标识未销或合计三倍件数标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 6, "2"⟩,
        "标识数量、违法所得数额、非法经营数额达到本条前款相应规定标准五倍以上的，应当认定为刑法第二百一十五条规定的“情节特别严重”。"⟩,
        .authoritativeInterpretation, "第6条第2款五倍（5×）升档标准。"⟩]
     conclusion := "第215条按单一商标与多标/再犯两条线核定件数、违法所得、非法经营额及销售他人非法制造标识3倍未销件数，满相应标准5倍时升入3至10年档。"
     scopeNote := "标识“件”依解释第7条第2款按标有完整商标图样且可独立使用的一份标识计算。"
     assumptions := ["金额以人民币整数分计，标识数量以整数件计。"]
     externalFacts := ["伪造擅自制造或销售行为、是否属销售他人非法制造标识、不同来源商标数、二年内受罚史、件数及金额（分）。"] },
   fun c =>
     let reduced := (atLeastStatus 2 c.distinctSourceMarkCount).or c.recidivismWithinTwoYears
     let totalOthersBadges := c.completedOrSoldBadgeCount + c.unsoldOthersBadgeCount
     let stdTier1 :=
       (atLeastStatus 10_000 c.completedOrSoldBadgeCount).or
         ((atLeastStatus 2_000_000 c.illegalGainFen).or
           ((atLeastStatus 3_000_000 c.illegalBusinessFen).or
             (c.sellingOthersIllegalBadges.and (atLeastStatus 30_000 totalOthersBadges))))
     let redTier1 :=
       reduced.and
         ((atLeastStatus 5_000 c.completedOrSoldBadgeCount).or
           ((atLeastStatus 1_000_000 c.illegalGainFen).or
             ((atLeastStatus 2_000_000 c.illegalBusinessFen).or
               (c.sellingOthersIllegalBadges.and (atLeastStatus 15_000 totalOthersBadges)))))
     let stdTier2 :=
       (atLeastStatus 50_000 c.completedOrSoldBadgeCount).or
         ((atLeastStatus 10_000_000 c.illegalGainFen).or
           ((atLeastStatus 15_000_000 c.illegalBusinessFen).or
             (c.sellingOthersIllegalBadges.and (atLeastStatus 150_000 totalOthersBadges))))
     let redTier2 :=
       reduced.and
         ((atLeastStatus 25_000 c.completedOrSoldBadgeCount).or
           ((atLeastStatus 5_000_000 c.illegalGainFen).or
             ((atLeastStatus 10_000_000 c.illegalBusinessFen).or
               (c.sellingOthersIllegalBadges.and (atLeastStatus 75_000 totalOthersBadges)))))
     let liab := c.manufacturesOrSellsIllegalBadges.and (stdTier1.or redTier1)
     let esp := stdTier2.or redTier2
     match liab with
     | .established =>
       match esp with
       | .established => (.established, some .threeToTenYears)
       | .negated => (.established, some .upToThreeYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

/-- 第 215 条标识件数、金额、未销 3 倍件数及 5 倍升档（法释〔2025〕5号第 6 条）±1 边界核验定理。 -/
theorem art215_fivefold_and_badge_boundaries :
    let c0 : Art215TrademarkBadgeCase := {
      manufacturesOrSellsIllegalBadges := .established
      sellingOthersIllegalBadges := .negated
      distinctSourceMarkCount := 1
      recidivismWithinTwoYears := .negated
      completedOrSoldBadgeCount := 0
      unsoldOthersBadgeCount := 0
      illegalGainFen := 0
      illegalBusinessFen := 0
    }
    let cm : Art215TrademarkBadgeCase := { c0 with distinctSourceMarkCount := 2 }
    -- 单一商标 1倍（10_000件 / 2万获利 / 3万经营）与 5倍（50_000件 / 10万获利 / 15万经营）±1 边界
    art215Sentencing.expected { c0 with completedOrSoldBadgeCount := 9_999 } = (.negated, none) ∧
    art215Sentencing.expected { c0 with completedOrSoldBadgeCount := 10_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with completedOrSoldBadgeCount := 49_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with completedOrSoldBadgeCount := 50_000 } = (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { c0 with illegalGainFen := 1_999_999 } = (.negated, none) ∧
    art215Sentencing.expected { c0 with illegalGainFen := 2_000_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with illegalGainFen := 9_999_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with illegalGainFen := 10_000_000 } = (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { c0 with illegalBusinessFen := 2_999_999 } = (.negated, none) ∧
    art215Sentencing.expected { c0 with illegalBusinessFen := 3_000_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with illegalBusinessFen := 14_999_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with illegalBusinessFen := 15_000_000 } = (.established, some .threeToTenYears) ∧
    -- 销售他人非法制造标识 3倍未销（30_000件）及 5×3倍（150_000件）±1 边界
    art215Sentencing.expected { c0 with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 29_999 } =
      (.negated, none) ∧
    art215Sentencing.expected { c0 with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 30_000 } =
      (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 149_999 } =
      (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { c0 with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 150_000 } =
      (.established, some .threeToTenYears) ∧
    -- 两种以上商标（或二年内再犯）：5_000件/1万/2万、未销15_000件及其 5倍（25_000件/5万/10万、75_000件）±1 边界
    art215Sentencing.expected { cm with completedOrSoldBadgeCount := 4_999 } = (.negated, none) ∧
    art215Sentencing.expected { cm with completedOrSoldBadgeCount := 5_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with completedOrSoldBadgeCount := 24_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with completedOrSoldBadgeCount := 25_000 } = (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { cm with illegalGainFen := 999_999 } = (.negated, none) ∧
    art215Sentencing.expected { cm with illegalGainFen := 1_000_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with illegalGainFen := 4_999_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with illegalGainFen := 5_000_000 } = (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { cm with illegalBusinessFen := 1_999_999 } = (.negated, none) ∧
    art215Sentencing.expected { cm with illegalBusinessFen := 2_000_000 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with illegalBusinessFen := 9_999_999 } = (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with illegalBusinessFen := 10_000_000 } = (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { cm with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 14_999 } =
      (.negated, none) ∧
    art215Sentencing.expected { cm with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 15_000 } =
      (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 74_999 } =
      (.established, some .upToThreeYears) ∧
    art215Sentencing.expected { cm with sellingOthersIllegalBadges := .established, unsoldOthersBadgeCount := 75_000 } =
      (.established, some .threeToTenYears) ∧
    art215Sentencing.expected { c0 with completedOrSoldBadgeCount := 25_000, recidivismWithinTwoYears := .undetermined } =
      (.established, none) ∧
    art215Sentencing.expected
      { c0 with completedOrSoldBadgeCount := 10_000, manufacturesOrSellsIllegalBadges := .undetermined } =
      (.undetermined, none) := by
  dsimp only
  and_intros <;> decide

/-- 刑法第 217 条第 1 款明列的六类侵犯著作权或者与著作权有关的权利的行为。 -/
@[legal_model, legal_non_action] inductive CopyrightInfringementAct where
  | reproduceDistributeOrNetworkWork
  | publishExclusiveBook
  | reproduceDistributeOrNetworkRecording
  | reproduceDistributeOrNetworkPerformance
  | makeOrSellCounterfeitSignedArt
  | circumventOrDestroyTechnicalMeasures
  deriving DecidableEq, Repr

@[legal_model] def copyrightInfringementActs : LegalModel (List CopyrightInfringementAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1"⟩,
        "以营利为目的，有下列侵犯著作权或者与著作权有关的权利的情形之一，违法所得数额较大或者有其他严重情节的，处三年以下有期徒刑，并处或者单处罚金；违法所得数额巨大或者有其他特别严重情节的，处三年以上十年以下有期徒刑，并处罚金："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.1"⟩,
        "（一）未经著作权人许可，复制发行、通过信息网络向公众传播其文字作品、音乐、美术、视听作品、计算机软件及法律、行政法规规定的其他作品的；"⟩,
        .relatedProvision, "第1项作品复制发行或信息网络传播。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.2"⟩,
        "（二）出版他人享有专有出版权的图书的；"⟩, .relatedProvision, "第2项专有出版权图书。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.3"⟩,
        "（三）未经录音录像制作者许可，复制发行、通过信息网络向公众传播其制作的录音录像的；"⟩,
        .relatedProvision, "第3项录音录像制品。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.4"⟩,
        "（四）未经表演者许可，复制发行录有其表演的录音录像制品，或者通过信息网络向公众传播其表演的；"⟩,
        .relatedProvision, "第4项表演者权利。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.5"⟩,
        "（五）制作、出售假冒他人署名的美术作品的；"⟩, .relatedProvision, "第5项假冒他人署名美术作品。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 217, "1.6"⟩,
        "（六）未经著作权人或者与著作权有关的权利人许可，故意避开或者破坏权利人为其作品、录音录像制品等采取的保护著作权或者与著作权有关的权利的技术措施的。"⟩,
        .relatedProvision, "第6项避开或破坏技术措施。"⟩]
     conclusion := "刑法修正案（十一）扩充后的第217条涵盖视听作品、信息网络传播、表演者权及避开破坏技术措施等六项法定情形。"
     scopeNote := "解释第13条第2款提供主要用于避开破坏技术措施的装置部件或技术服务达标的，亦按侵犯著作权罪追责。" },
   [.reproduceDistributeOrNetworkWork, .publishExclusiveBook,
    .reproduceDistributeOrNetworkRecording, .reproduceDistributeOrNetworkPerformance,
    .makeOrSellCounterfeitSignedArt, .circumventOrDestroyTechnicalMeasures]⟩

@[legal_model] def copyrightInfringementActTerms :
    LegalModel.EnumerationMapping copyrightInfringementActs where
  entries := [
    ("文字作品、音乐、美术、视听作品、计算机软件", [.reproduceDistributeOrNetworkWork]),
    ("出版他人享有专有出版权的图书", [.publishExclusiveBook]),
    ("未经录音录像制作者许可", [.reproduceDistributeOrNetworkRecording]),
    ("未经表演者许可", [.reproduceDistributeOrNetworkPerformance]),
    ("制作、出售假冒他人署名的美术作品", [.makeOrSellCounterfeitSignedArt]),
    ("保护著作权或者与著作权有关的权利的技术措施", [.circumventOrDestroyTechnicalMeasures])]

/-- 侵犯著作权罪（第 217 条 × 法释〔2025〕5号第 13 条）核验事实。 -/
@[legal_model] structure Art217CopyrightCase where
  forProfitPurpose : FactStatus
  infringingAct : CopyrightInfringementAct → FactStatus
  providesCircumventionDeviceOrService : FactStatus
  recidivismWithinTwoYears : FactStatus
  illegalGainFen : Nat
  illegalBusinessFen : Nat
  reproducedCopyCount : Nat
  networkWorkCount : Nat
  downloadCount : Nat
  clickCount : Nat
  registeredMemberCount : Nat

/-- 刑法第 217 条 × 法释〔2025〕5号第 13 条第 1—3 款定罪量刑模型：
- 第一档（`≤ 36` 个月）：
  - 违法所得 `≥ 3万元`（`3_000_000` 分）；或
  - 非法经营额 `≥ 5万元`（`5_000_000` 分）；或
  - 二年内因第 217、218 条受罚后再犯，违法所得 `≥ 2万元`（`2_000_000` 分）或非法经营额 `≥ 3万元`（`3_000_000` 分）；或
  - 复制发行复制件合计 `≥ 500` 份（张）；或
  - 信息网络传播作品/制品/表演 `≥ 500` 件（部），或下载 `≥ 10_000` 次，或点击 `≥ 100_000` 次，或会员制注册会员 `≥ 1_000` 人；
  （注：解释第 13 条第 2 款明知他人犯罪而提供避开/破坏技术措施装置部件或服务的，仅按违法所得或非法经营额核定标准）；
- 第二档（`36—120` 个月）：数额或数量达到相应标准 **10 倍**以上（第 13 条第 3 款）。 -/
@[legal_model] def art217Sentencing :
    LegalModel (Art217CopyrightCase → FactStatus × Option IpCustodialTier) :=
  ⟨{ source := copyrightInfringementActs.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 13, "1"⟩,
        "实施刑法第二百一十七条规定的侵犯著作权或者与著作权有关的权利的行为，违法所得数额在三万元以上的，应当认定为刑法第二百一十七条规定的“违法所得数额较大”；具有下列情形之一的，应当认定为刑法第二百一十七条规定的“其他严重情节”："⟩,
        .authoritativeInterpretation, "第13条第1款3万元违法所得及五类其他严重情节标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 13, "1.3"⟩,
        "（三）复制发行他人作品或者录音录像制品，复制件数量合计在五百份（张）以上的；"⟩,
        .authoritativeInterpretation, "第13条第1款第3项500份复制件标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 13, "1.4"⟩,
        "（四）通过信息网络向公众传播他人作品、录音录像制品或者表演，数量合计在五百件（部）以上的，或者下载数量达到一万次以上的，或者被点击数量达到十万次以上的，或者以会员制方式传播，注册会员数量达到一千人以上的；"⟩,
        .authoritativeInterpretation, "第13条第1款第4项网络传播500件/1万下载/10万点击/1千会员标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 13, "2"⟩,
        "明知他人实施侵犯著作权犯罪，而向他人提供主要用于避开、破坏技术措施的装置或者部件，或者为他人避开、破坏技术措施提供技术服务，违法所得数额、非法经营数额达到前款规定标准的，应当以侵犯著作权罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "第13条第2款技术措施帮助行为按违法所得或非法经营额标准入罪。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 13, "3"⟩,
        "数额、数量达到本条前两款相应规定标准十倍以上的，应当认定为刑法第二百一十七条规定的“违法所得数额巨大或者有其他特别严重情节”。"⟩,
        .authoritativeInterpretation, "第13条第3款十倍升档标准。"⟩]
     conclusion := "以营利为目的实施第217条六项直接侵权行为（含数额、份数及网络传播四指标）或实施解释第13条第2款技术措施提供行为（按数额指标）达1倍入罪、达10倍升入3至10年档。"
     scopeNote := "第13条第1款第5项两项以上各达一半以上的跨指标折算情形可由外部折算后核对，本模型直核各单项精确阈值。"
     assumptions := ["金额以人民币整数分计，复制件、作品件数、下载次数、点击次数、注册会员人数均以自然数计。"]
     externalFacts := ["以营利为目的、六项直接行为或技术措施装置/服务提供事实、二年内受罚史、各项金额（分）与传播数量。"] },
   fun c =>
     let directAct :=
       (c.infringingAct .reproduceDistributeOrNetworkWork).or
         ((c.infringingAct .publishExclusiveBook).or
           ((c.infringingAct .reproduceDistributeOrNetworkRecording).or
             ((c.infringingAct .reproduceDistributeOrNetworkPerformance).or
               ((c.infringingAct .makeOrSellCounterfeitSignedArt).or
                 (c.infringingAct .circumventOrDestroyTechnicalMeasures)))))
     let monetaryTier1 :=
       (atLeastStatus 3_000_000 c.illegalGainFen).or
         ((atLeastStatus 5_000_000 c.illegalBusinessFen).or
           (c.recidivismWithinTwoYears.and
             ((atLeastStatus 2_000_000 c.illegalGainFen).or (atLeastStatus 3_000_000 c.illegalBusinessFen))))
     let quantityTier1 :=
       (atLeastStatus 500 c.reproducedCopyCount).or
         ((atLeastStatus 500 c.networkWorkCount).or
           ((atLeastStatus 10_000 c.downloadCount).or
             ((atLeastStatus 100_000 c.clickCount).or (atLeastStatus 1_000 c.registeredMemberCount))))
     let monetaryTier2 :=
       (atLeastStatus 30_000_000 c.illegalGainFen).or
         ((atLeastStatus 50_000_000 c.illegalBusinessFen).or
           (c.recidivismWithinTwoYears.and
             ((atLeastStatus 20_000_000 c.illegalGainFen).or (atLeastStatus 30_000_000 c.illegalBusinessFen))))
     let quantityTier2 :=
       (atLeastStatus 5_000 c.reproducedCopyCount).or
         ((atLeastStatus 5_000 c.networkWorkCount).or
           ((atLeastStatus 100_000 c.downloadCount).or
             ((atLeastStatus 1_000_000 c.clickCount).or (atLeastStatus 10_000 c.registeredMemberCount))))
     let directRoute1 := (c.forProfitPurpose.and directAct).and (monetaryTier1.or quantityTier1)
     let deviceRoute1 := c.providesCircumventionDeviceOrService.and monetaryTier1
     let directRoute2 := (c.forProfitPurpose.and directAct).and (monetaryTier2.or quantityTier2)
     let deviceRoute2 := c.providesCircumventionDeviceOrService.and monetaryTier2
     let liab := directRoute1.or deviceRoute1
     let huge := directRoute2.or deviceRoute2
     match liab with
     | .established =>
       match huge with
       | .established => (.established, some .threeToTenYears)
       | .negated => (.established, some .upToThreeYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

/-- 第 217 条数额（分）、复制件份数、网络传播件数/下载/点击/会员人数及技术措施提供路径 ±1 边界定理。 -/
theorem art217_monetary_and_copy_boundaries :
    let c0 : Art217CopyrightCase := {
      forProfitPurpose := .established
      infringingAct := fun | .reproduceDistributeOrNetworkWork => .established | _ => .negated
      providesCircumventionDeviceOrService := .negated
      recidivismWithinTwoYears := .negated
      illegalGainFen := 0
      illegalBusinessFen := 0
      reproducedCopyCount := 0
      networkWorkCount := 0
      downloadCount := 0
      clickCount := 0
      registeredMemberCount := 0
    }
    -- 违法所得 3万/30万、非法经营额 5万/50万、再犯 2万/3万 及 20万/30万 ±1 分边界
    art217Sentencing.expected { c0 with illegalGainFen := 2_999_999 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with illegalGainFen := 3_000_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with illegalGainFen := 29_999_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with illegalGainFen := 30_000_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with illegalBusinessFen := 4_999_999 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with illegalBusinessFen := 5_000_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with illegalBusinessFen := 49_999_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with illegalBusinessFen := 50_000_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 1_999_999 } =
      (.negated, none) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 2_000_000 } =
      (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 19_999_999 } =
      (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 20_000_000 } =
      (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalBusinessFen := 2_999_999 } =
      (.negated, none) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalBusinessFen := 3_000_000 } =
      (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalBusinessFen := 29_999_999 } =
      (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalBusinessFen := 30_000_000 } =
      (.established, some .threeToTenYears) ∧
    -- 复制件 500/5000、网络传播 500/5000件、下载 1万/10万、点击 10万/100万、会员 1千/1万 ±1 边界
    art217Sentencing.expected { c0 with reproducedCopyCount := 499 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with reproducedCopyCount := 500 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with reproducedCopyCount := 4_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with reproducedCopyCount := 5_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with networkWorkCount := 499 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with networkWorkCount := 500 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with networkWorkCount := 4_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with networkWorkCount := 5_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with downloadCount := 9_999 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with downloadCount := 10_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with downloadCount := 99_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with downloadCount := 100_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with clickCount := 99_999 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with clickCount := 100_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with clickCount := 999_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with clickCount := 1_000_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected { c0 with registeredMemberCount := 999 } = (.negated, none) ∧
    art217Sentencing.expected { c0 with registeredMemberCount := 1_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with registeredMemberCount := 9_999 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with registeredMemberCount := 10_000 } = (.established, some .threeToTenYears) ∧
    -- 解释第13条第2款：仅提供避开技术措施装置/服务时，按数额达标入罪，仅凭点击量不入该款；及其余枚举项与待查分支
    art217Sentencing.expected
      { c0 with
        forProfitPurpose := .negated
        infringingAct := fun _ => .negated
        providesCircumventionDeviceOrService := .established
        clickCount := 100_000 } = (.negated, none) ∧
    art217Sentencing.expected
      { c0 with
        forProfitPurpose := .negated
        infringingAct := fun _ => .negated
        providesCircumventionDeviceOrService := .established
        illegalGainFen := 3_000_000 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected
      { c0 with
        forProfitPurpose := .negated
        infringingAct := fun _ => .negated
        providesCircumventionDeviceOrService := .established
        illegalGainFen := 30_000_000 } = (.established, some .threeToTenYears) ∧
    art217Sentencing.expected
      { c0 with
        infringingAct := fun | .circumventOrDestroyTechnicalMeasures => .established | _ => .negated
        reproducedCopyCount := 500 } = (.established, some .upToThreeYears) ∧
    art217Sentencing.expected { c0 with illegalGainFen := 20_000_000, recidivismWithinTwoYears := .undetermined } =
      (.established, none) ∧
    art217Sentencing.expected { c0 with reproducedCopyCount := 500, forProfitPurpose := .undetermined } =
      (.undetermined, none) := by
  dsimp only
  and_intros <;> decide

/-- 刑法第 219 条第 1 款明列的三类直接侵犯商业秘密行为。 -/
@[legal_model, legal_non_action] inductive TradeSecretAct where
  | improperAcquisition
  | discloseUseImproperlyAcquired
  | breachConfidentialityDiscloseUse
  deriving DecidableEq, Repr

@[legal_model] def tradeSecretActs : LegalModel (List TradeSecretAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 219, "1"⟩,
        "有下列侵犯商业秘密行为之一，情节严重的，处三年以下有期徒刑，并处或者单处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 219, "1.1"⟩,
        "（一）以盗窃、贿赂、欺诈、胁迫、电子侵入或者其他不正当手段获取权利人的商业秘密的；"⟩,
        .relatedProvision, "第1项不正当手段获取（含电子侵入）。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 219, "1.2"⟩,
        "（二）披露、使用或者允许他人使用以前项手段获取的权利人的商业秘密的；"⟩,
        .relatedProvision, "第2项披露、使用或允许使用不正当获取的商业秘密。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 219, "1.3"⟩,
        "（三）违反保密义务或者违反权利人有关保守商业秘密的要求，披露、使用或者允许他人使用其所掌握的商业秘密的。"⟩,
        .relatedProvision, "第3项违反保密义务或保密要求披露、使用或允许使用。"⟩]
     conclusion := "第219条第1款涵盖不正当获取（含电子侵入）、披露使用不正当获取秘密、违约披露使用所掌握秘密三项直接行为。"
     scopeNote := "第219条第2款明知前款行为而获取、披露、使用或允许他人使用的，以侵犯商业秘密论。" },
   [.improperAcquisition, .discloseUseImproperlyAcquired, .breachConfidentialityDiscloseUse]⟩

@[legal_model] def tradeSecretActTerms : LegalModel.EnumerationMapping tradeSecretActs where
  entries := [
    ("盗窃、贿赂、欺诈、胁迫、电子侵入", [.improperAcquisition]),
    ("以前项手段获取的权利人的商业秘密", [.discloseUseImproperlyAcquired]),
    ("违反保密义务或者违反权利人有关保守商业秘密的要求", [.breachConfidentialityDiscloseUse])]

/-- 侵犯商业秘密罪（第 219 条 × 法释〔2025〕5号第 17 条）核验事实。 -/
@[legal_model] structure Art219TradeSecretCase where
  primaryAct : TradeSecretAct → FactStatus
  secondaryKnowingAct : FactStatus
  recidivismWithinTwoYears : FactStatus
  lossAmountFen : Nat
  illegalGainFen : Nat
  directlyCausedBankruptcyOrClosure : FactStatus

/-- 刑法第 219 条第 1、2 款 × 法释〔2025〕5号第 17 条第 1、2 款定罪量刑模型：
- 第一档“情节严重”（`≤ 36` 个月）：
  - 造成损失数额 `≥ 30万元`（`30_000_000` 分）；或
  - 违法所得数额 `≥ 30万元`（`30_000_000` 分）；或
  - 二年内因实施第 219 条、第 219 条之一受过刑事或行政处罚后再次实施，损失数额或违法所得数额 `≥ 10万元`（`10_000_000` 分）；
- 第二档“情节特别严重”（`36—120` 个月）：
  - 直接导致商业秘密权利人因重大经营困难而破产、倒闭；或
  - 数额达到前款相应规定标准 **十倍以上**（法释〔2025〕5号第 17 条第 2 款自 2025-04-26 起统一为 10 倍，即一般情形 `300万元` = `300_000_000` 分、二年内再犯 `100万元` = `100_000_000` 分，废止法释〔2020〕10号原 250 万元旧标准）。 -/
@[legal_model] def art219Sentencing :
    LegalModel (Art219TradeSecretCase → FactStatus × Option IpCustodialTier) :=
  ⟨{ source := tradeSecretActs.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 219, "2"⟩,
        "明知前款所列行为，获取、披露、使用或者允许他人使用该商业秘密的，以侵犯商业秘密论。"⟩,
        .relatedProvision, "第219条第2款明知型第三人间接侵犯商业秘密。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 17, "1"⟩,
        "侵犯商业秘密，具有下列情形之一的，应当认定为刑法第二百一十九条规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第17条第1款30万元损失/违法所得及二年内再犯10万元入罪标准。"⟩,
       ⟨⟨⟨.pending "fashi-2025-5" "最高人民法院、最高人民检察院关于办理侵犯知识产权刑事案件适用法律若干问题的解释", "2025-04-26", 17, "2"⟩,
        "侵犯商业秘密，直接导致商业秘密的权利人因重大经营困难而破产、倒闭的，或者数额达到本条前款相应规定标准十倍以上的，应当认定为刑法第二百一十九条规定的“情节特别严重”。"⟩,
        .authoritativeInterpretation, "第17条第2款直接导致破产倒闭或前款标准十倍（300万元/再犯100万元）升档标准。"⟩]
     conclusion := "实施第219条第1、2款行为且损失或违法所得满30万元（二年内再犯满10万元）入3年以下档；直接导致权利人破产倒闭或满10倍（300万元，再犯100万元）升入3至10年档。"
     scopeNote := "损失数额与违法所得计算方式按法释〔2025〕5号第18、19条（许可费、利润损失、商业价值及补救费用）确定后输入。"
     assumptions := ["lossAmountFen 与 illegalGainFen 均以人民币整数分计。"]
     externalFacts := ["三类直接行为或第2款明知间接行为、二年内第219/219之一条受罚史、核定损失额（分）、违法所得（分）及是否直接导致权利人重大经营困难破产倒闭。"] },
   fun c =>
     let act :=
       (c.primaryAct .improperAcquisition).or
         ((c.primaryAct .discloseUseImproperlyAcquired).or
           ((c.primaryAct .breachConfidentialityDiscloseUse).or c.secondaryKnowingAct))
     let tier1 :=
       (atLeastStatus 30_000_000 c.lossAmountFen).or
         ((atLeastStatus 30_000_000 c.illegalGainFen).or
           (c.recidivismWithinTwoYears.and
             ((atLeastStatus 10_000_000 c.lossAmountFen).or (atLeastStatus 10_000_000 c.illegalGainFen))))
     let tier2 :=
       c.directlyCausedBankruptcyOrClosure.or
         ((atLeastStatus 300_000_000 c.lossAmountFen).or
           ((atLeastStatus 300_000_000 c.illegalGainFen).or
             (c.recidivismWithinTwoYears.and
               ((atLeastStatus 100_000_000 c.lossAmountFen).or (atLeastStatus 100_000_000 c.illegalGainFen)))))
     let liab := act.and tier1
     match liab with
     | .established =>
       match tier2 with
       | .established => (.established, some .threeToTenYears)
       | .negated => (.established, some .upToThreeYears)
       | .undetermined => (.established, none)
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)⟩

theorem art219Sentencing_iff (c : Art219TradeSecretCase) :
    (art219Sentencing.expected c).1 = .established ↔
      ((∃ a ∈ tradeSecretActs.expected, c.primaryAct a = .established) ∨
        c.secondaryKnowingAct = .established) ∧
      (30_000_000 ≤ c.lossAmountFen ∨ 30_000_000 ≤ c.illegalGainFen ∨
        (c.recidivismWithinTwoYears = .established ∧
          (10_000_000 ≤ c.lossAmountFen ∨ 10_000_000 ≤ c.illegalGainFen))) := by
  simp only [art219Sentencing, tradeSecretActs, layered_fst]
  simp [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1]
  grind

/-- 第 219 条 × 法释〔2025〕5号第 17 条 30 万元入罪、二年内再犯 10 万元入罪、破产倒闭升档及十倍（300 万元，对比已废止 2020 解释 250 万元）±1 分边界定理。 -/
theorem art219_fashi2025_loss_gain_boundaries :
    let c0 : Art219TradeSecretCase := {
      primaryAct := fun | .improperAcquisition => .established | _ => .negated
      secondaryKnowingAct := .negated
      recidivismWithinTwoYears := .negated
      lossAmountFen := 0
      illegalGainFen := 0
      directlyCausedBankruptcyOrClosure := .negated
    }
    -- 30万元（30_000_000分）损失与违法所得 ±1 分入罪边界
    art219Sentencing.expected { c0 with lossAmountFen := 29_999_999 } = (.negated, none) ∧
    art219Sentencing.expected { c0 with lossAmountFen := 30_000_000 } = (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with illegalGainFen := 29_999_999 } = (.negated, none) ∧
    art219Sentencing.expected { c0 with illegalGainFen := 30_000_000 } = (.established, some .upToThreeYears) ∧
    -- 已废止法释〔2020〕10号旧升档线 250万元（250_000_000分）在现行法释〔2025〕5号下（无破产倒闭且非再犯）仍处第一档（≤ 36个月），300万元才升入 3—10年档
    art219Sentencing.expected { c0 with lossAmountFen := 250_000_000 } = (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with lossAmountFen := 299_999_999 } = (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with lossAmountFen := 300_000_000 } = (.established, some .threeToTenYears) ∧
    art219Sentencing.expected { c0 with illegalGainFen := 299_999_999 } = (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with illegalGainFen := 300_000_000 } = (.established, some .threeToTenYears) ∧
    -- 直接导致权利人因重大经营困难破产倒闭：满 30 万元即直接升入 3—10 年档
    art219Sentencing.expected { c0 with lossAmountFen := 30_000_000, directlyCausedBankruptcyOrClosure := .established } =
      (.established, some .threeToTenYears) ∧
    -- 二年内再犯：10万元入罪、100万元（10倍）升档 ±1 分边界，以及第219条第2款明知间接侵权路径
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, lossAmountFen := 9_999_999 } =
      (.negated, none) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, lossAmountFen := 10_000_000 } =
      (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 9_999_999 } =
      (.negated, none) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 10_000_000 } =
      (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, lossAmountFen := 99_999_999 } =
      (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, lossAmountFen := 100_000_000 } =
      (.established, some .threeToTenYears) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 99_999_999 } =
      (.established, some .upToThreeYears) ∧
    art219Sentencing.expected { c0 with recidivismWithinTwoYears := .established, illegalGainFen := 100_000_000 } =
      (.established, some .threeToTenYears) ∧
    art219Sentencing.expected
      { c0 with primaryAct := fun _ => .negated, secondaryKnowingAct := .established, lossAmountFen := 30_000_000 } =
      (.established, some .upToThreeYears) ∧
    art219Sentencing.expected
      { c0 with lossAmountFen := 30_000_000, directlyCausedBankruptcyOrClosure := .undetermined } =
      (.established, none) ∧
    art219Sentencing.expected
      { c0 with primaryAct := fun _ => .negated, secondaryKnowingAct := .undetermined, lossAmountFen := 30_000_000 } =
      (.undetermined, none) := by
  decide

-- 锁定全部实质模型的主法源与辅助法源条号及款项定位，防止条号或款项漂移。
example :
    [upstreamPredicateCrimes.reading.source, launderingActs.reading.source,
     otherLaunderingModes.reading.source, moneyLaunderingTiers.reading.source,
     moneyLaunderingLiability.reading.source, moneyLaunderingSentencing.reading.source,
     publicDepositElements.reading.source, depositAbsorptionTiers.reading.source,
     fundraisingFraudTiers.reading.source, relativesOrUnitSafeHarbor.reading.source,
     illegalPublicDepositQualifies.reading.source,
     art176Sentencing.reading.source, art176PreProsecutionMitigation.reading.source,
     art192FundraisingFraudSentencing.reading.source, ipCustodialTiers.reading.source,
     trademarkTargetKinds.reading.source, art213GoodsThresholdsFen.reading.source,
     art213Sentencing.reading.source, art214Sentencing.reading.source,
     art215Sentencing.reading.source, copyrightInfringementActs.reading.source,
     art217Sentencing.reading.source, tradeSecretActs.reading.source,
     art219Sentencing.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(191, "1"), (191, "1"), (5, "1"), (191, "1"), (191, "1"), (191, "1"),
     (1, "1"), (176, "1"), (192, "1"), (1, "2"), (1, "1"), (176, "1"), (176, "3"),
     (192, "1"), (213, "1"), (213, "1"), (3, "1"), (213, "1"), (214, "1"),
     (215, "1"), (217, "1"), (217, "1"), (219, "1"), (219, "1")] ∧
    (upstreamPredicateCrimes.supporting ++ launderingActs.supporting ++
     otherLaunderingModes.supporting ++ moneyLaunderingLiability.supporting ++
     moneyLaunderingSentencing.supporting ++ publicDepositElements.supporting ++
     illegalPublicDepositQualifies.supporting ++ art176Sentencing.supporting ++
     art176PreProsecutionMitigation.supporting ++ art192FundraisingFraudSentencing.supporting ++
     ipCustodialTiers.supporting ++ art213GoodsThresholdsFen.supporting ++
     art213Sentencing.supporting ++ art214Sentencing.supporting ++
     art215Sentencing.supporting ++ copyrightInfringementActs.supporting ++
     art217Sentencing.supporting ++ tradeSecretActs.supporting ++
     art219Sentencing.supporting).map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(12, "1"),
     (191, "1.1"), (191, "1.2"), (191, "1.3"), (191, "1.4"), (191, "1.5"),
     (5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4"), (5, "1.5"), (5, "1.6"), (5, "1.7"), (191, "1.5"),
     (1, "1"), (2, "1"), (3, "1"), (7, "1"), (5, "1"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"),
     (1, "1.1"), (1, "1.2"), (1, "1.3"), (1, "1.4"),
     (1, "2"), (176, "1"),
     (3, "1"), (3, "2"), (4, "1"), (4, "2"), (5, "1"), (5, "2"),
     (6, "1"),
     (7, "1"), (8, "1"), (8, "2"),
     (214, "1"), (215, "1"), (217, "1"), (219, "1"),
     (3, "1.1"), (3, "1.2"),
     (3, "1"), (3, "2"), (3, "3"), (3, "4"), (7, "1"),
     (5, "1"), (5, "1.2"), (5, "1.3"), (5, "2"),
     (6, "1"), (6, "1.4"), (6, "2"),
     (217, "1.1"), (217, "1.2"), (217, "1.3"), (217, "1.4"), (217, "1.5"), (217, "1.6"),
     (13, "1"), (13, "1.3"), (13, "1.4"), (13, "2"), (13, "3"),
     (219, "1.1"), (219, "1.2"), (219, "1.3"),
     (219, "2"), (17, "1"), (17, "2")] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.FinancialAndIpCrimes
