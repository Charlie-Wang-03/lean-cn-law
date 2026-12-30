import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》侵犯公民个人信息罪、非法组织卖血与强迫卖血致伤转化及《法释〔2017〕10号》模型

主法源：《中华人民共和国刑法》（2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本，`cn_08_001`，版别 `"2024-03-01"`）第234条、第253条之一、第286条之一、第287条之一、第333条。
配套司法解释：《最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释》
（`法释〔2017〕10号`，2017-06-01 施行，待登记标识 `fashi_2017_10`，第1条至第12条）。

阅读与核验导航：
1. **共用主刑档位、整月边界与罚金配置**：统一刻画第234条、第253条之一、第286条之一、第287条之一、第333条涉及的七档自由刑幅度
   （`0..36` 含管制、`0..36` 拘役或有期、`0..60`、`36..84`、`36..120`、`60..120`、`120..∞`/无期/死刑）及无罚金、并处或单处罚金、必并处罚金三类财产刑规则。
2. **第253条之一与《法释〔2017〕10号》第1至4、11条（信息范围、国家有关规定、匿名化除外与条数去重累计）**：
   核验“单独识别、结合识别、反映活动情况”三类个人信息认定路径、违反部门规章即构成“违反国家有关规定”、
   第3条第2款“经过处理无法识别特定个人且不能复原的除外”双要件匿名化安全港（可复原去标识化信息不享受除外），
   以及第11条批量查获剔除不真实或重复信息、非法获取后向单一下家出售不重复计算与向多个不同对象分别出售累计计算规则。
3. **第253条之一与《法释〔2017〕10号》第5、7条（三档敏感度精确加权折算、履职服务内鬼折半入罪及档内从重、十倍升档与单位双罚）**：
   以整数加权单位 `100 * tierA + 10 * tierB + tierC` 无截断刻画50条/500条/5000条三档比例合计（`≥ 5,000` 为情节严重，`≥ 50,000` 为情节特别严重）、
   违法所得5000元（`500,000` 分）与5万元（`5,000,000` 分）门槛、第253条之一第2款结合第5条第1款第8项将履职或提供服务过程中获得的信息出售提供时的
   数量数额折半（`≥ 2,500` 加权单位或 `250,000` 分违法所得；十倍升档对应 `≥ 25,000` 或 `2,500,000` 分）及档内从重处罚，以及第253条之一第4款与第7条单位双罚制。
4. **《法释〔2017〕10号》第6、8、9、10、12条（合法经营购买普通信息五万元高门槛、涉网罪名竞合分流、初犯退赃从宽门禁与一至五倍罚金）**：
   核验为合法经营活动购买收受第三档普通信息的5万元获利高门槛及转售回落第5条规则、第8条与第9条同非法利用信息网络罪及拒不履行信息网络安全管理义务罪的罪名分流、
   第10条“非情节特别严重+初犯+全部退赃+确有悔罪表现”四要件不起诉/免罚与从宽门禁，以及第12条违法所得一倍以上五倍以下罚金区间。
5. **第333条与第234条卖血犯罪转化及反隐藏罚则倒挂全套证明（Issue #448 第1项）**：
   对比第333条第1款非法组织卖血（`≤ 60` 个月并处罚金）与暴力威胁强迫卖血（`60..120` 个月并处罚金）同第333条第2款致伤整体转致第234条故意伤害罪：
   纯内核证成强迫卖血未致伤（`[60, 120]` 个月+必并罚金）与致轻伤字面转致第234条第1款（`[0, 36]` 个月+无罚金）之间法定最高刑骤降84个月、法定最低刑骤降60个月、
   两自由刑区间完全不相交且必并罚金消失，证成致普通重伤字面转致（`[36, 120]` 个月+无罚金）仍使法定最低刑下降24个月并丢失罚金、组织卖血致轻伤亦使最高刑由60个月降至36个月，
   并列登记字面全量转致与“依照处罚较重的规定”保底解释/修法补丁两类 `Interpretation.Candidate`，证明 `Interpretation.DisagreeOn` 及补丁下跨行为与跨伤情全序单调性恢复。

模型边界：每次针对同一行为人与同一组信息处理或采血致伤事实做三值逻辑要件核验（`.established` / `.negated` / `.undetermined`）
及法定刑幅度路由；人体损伤程度鉴定标准细节、自首立功等总则量刑调节及第69条数罪并罚具体合并刑期由外部鉴定与刑法总则专题另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.PersonalInfoAndBodilyConversion
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取否定充要引理"]
private theorem or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定确证充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "布尔转三值确证充要引理"]
private theorem ofBool_established_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases hp : p <;> simp [FactStatus.ofBool, hp]

@[legal_auxiliary "布尔转三值否定充要引理"]
private theorem ofBool_negated_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .negated ↔ ¬p := by
  by_cases hp : p <;> simp [FactStatus.ofBool, hp]

@[legal_auxiliary "三值列表存在确证判定：任一确证即确证，全否定即否定，否则未决"]
private def anyStatus : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyStatus xs)

@[legal_auxiliary "三值列表存在确证充要引理"]
private theorem anyStatus_established_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, or_established_iff, List.mem_cons, exists_eq_or_imp]
    rw [anyStatus_established_iff xs]

@[legal_auxiliary "三值列表全否定充要引理"]
private theorem anyStatus_negated_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, or_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [anyStatus_negated_iff xs]

/-! ## 一、共用自由刑档位、整月上下限与罚金配置（第234条、第253条之一、第333条） -/

/-- 第234条、第253条之一、第286条之一、第287条之一及第333条涉及的七档自由刑幅度。 -/
@[legal_model, legal_non_action] inductive PersonalOrderCustodialTier where
  | upToThreeYearsDetentionOrSurveillance
  | upToThreeYearsOrDetention
  | upToFiveYearsFixedTerm
  | threeToSevenYearsFixedTerm
  | threeToTenYearsFixedTerm
  | fiveToTenYearsFixedTerm
  | tenYearsOrMoreLifeOrDeath
  deriving DecidableEq, Repr

@[legal_model] def personalOrderCustodialTiers :
    LegalModel (List PersonalOrderCustodialTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "1"
        "违反国家有关规定，向他人出售或者提供公民个人信息，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "1"
        "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。",
        .relatedProvision, "第234条第1款故意伤害基础档为三年以下有期徒刑、拘役或者管制。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "2"
        "犯前款罪，致人重伤的，处三年以上十年以下有期徒刑；致人死亡或者以特别残忍手段致人重伤造成严重残疾的，处十年以上有期徒刑、无期徒刑或者死刑。本法另有规定的，依照规定。",
        .relatedProvision, "第234条第2款分设三年以上十年以下有期徒刑与十年以上有期徒刑、无期徒刑或者死刑两档。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 333 "1"
        "非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第333条第1款分设五年以下有期徒刑与五年以上十年以下有期徒刑两档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "公民个人信息犯罪与非法组织卖血、强迫卖血、故意伤害犯罪共涉及七档主刑幅度。"
     scopeNote := "仅表征分则条文法定主刑区间；单罪有期徒刑六个月至十五年上下限及拘役、管制起止期限另依刑法总则核定。" },
   [.upToThreeYearsDetentionOrSurveillance,
    .upToThreeYearsOrDetention,
    .upToFiveYearsFixedTerm,
    .threeToSevenYearsFixedTerm,
    .threeToTenYearsFixedTerm,
    .fiveToTenYearsFixedTerm,
    .tenYearsOrMoreLifeOrDeath]⟩

@[legal_model] def personalOrderCustodialTierTerms :
    LegalModel.EnumerationMapping personalOrderCustodialTiers :=
  { entries := [
      ("处三年以下有期徒刑、拘役或者管制", [.upToThreeYearsDetentionOrSurveillance]),
      ("处三年以下有期徒刑或者拘役", [.upToThreeYearsOrDetention]),
      ("处五年以下有期徒刑", [.upToFiveYearsFixedTerm]),
      ("处三年以上七年以下有期徒刑", [.threeToSevenYearsFixedTerm]),
      ("处三年以上十年以下有期徒刑", [.threeToTenYearsFixedTerm]),
      ("处五年以上十年以下有期徒刑", [.fiveToTenYearsFixedTerm]),
      ("处十年以上有期徒刑、无期徒刑或者死刑", [.tenYearsOrMoreLifeOrDeath])] }

/-- 第234条、第253条之一与第333条的三类附加罚金刑配置。 -/
@[legal_model, legal_non_action] inductive PersonalOrderFineMode where
  | noFine
  | concurrentOrStandaloneFine
  | mandatoryConcurrentFine
  deriving DecidableEq, Repr

@[legal_model] def personalOrderFineModes :
    LegalModel (List PersonalOrderFineMode) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "1"
        "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。",
        .relatedProvision, "第234条故意伤害罪各档均未配置罚金刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 333 "1"
        "非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第333条第1款组织卖血与强迫卖血两档均必并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第253条之一分设并处或单处罚金与必并处罚金，第333条第1款一律必并处罚金，而第234条不设罚金刑。"
     scopeNote := "重罪档位涉及无期徒刑或死刑时的是否并处没收财产另依刑法总则第57条等核定，第234条本条无罚金规定。" },
   [.noFine, .concurrentOrStandaloneFine, .mandatoryConcurrentFine]⟩

@[legal_model] def personalOrderFineModeTerms :
    LegalModel.EnumerationMapping personalOrderFineModes :=
  { entries := [
      ("处三年以下有期徒刑、拘役或者管制。", [.noFine]),
      ("并处或者单处罚金", [.concurrentOrStandaloneFine]),
      ("并处罚金", [.mandatoryConcurrentFine])] }

/-- 七档自由刑对应的整月数上下限 `(下限整月, Option 上限整月)`；`none` 表示定期刑之上可至无期徒刑或死刑。 -/
@[legal_model] def personalOrderMonthBounds :
    LegalModel (PersonalOrderCustodialTier → Nat × Option Nat) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     supporting := personalOrderCustodialTiers.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "各档自由刑整月幅度分别为 0..36、0..36、0..60、36..84、36..120、60..120 及 120 以上（含无期徒刑、死刑）。"
     scopeNote := "按 1 年 = 12 个月换算分则条文法定刑起止边界；“以下”“以上”依刑法第99条均包含本数，未标明分则起刑年数的基础档下限记为 0。" },
   fun
   | .upToThreeYearsDetentionOrSurveillance => (0, some 36)
   | .upToThreeYearsOrDetention => (0, some 36)
   | .upToFiveYearsFixedTerm => (0, some 60)
   | .threeToSevenYearsFixedTerm => (36, some 84)
   | .threeToTenYearsFixedTerm => (36, some 120)
   | .fiveToTenYearsFixedTerm => (60, some 120)
   | .tenYearsOrMoreLifeOrDeath => (120, none)⟩

/-- 判断给定定期自由刑整月数是否落入对应分则档位区间。 -/
@[legal_model] def personalOrderMonthsWithinTier :
    LegalModel (PersonalOrderCustodialTier → Nat → Bool) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     supporting := personalOrderCustodialTiers.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "定期刑整月数须不低于档位下限，且在设有定期上限时不超过该上限。"
     scopeNote := "第99条“以上、以下”均含本数；无期徒刑与死刑由专门布尔谓词另行表征。" },
   fun tier months =>
     let (lo, hi?) := personalOrderMonthBounds.expected tier
     match hi? with
     | some hi => decide (lo ≤ months ∧ months ≤ hi)
     | none => decide (lo ≤ months)⟩

/-- 判断自由刑档位是否允许判处无期徒刑或者死刑。 -/
@[legal_model] def personalOrderAllowsLifeOrDeath :
    LegalModel (PersonalOrderCustodialTier → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "2"
        "犯前款罪，致人重伤的，处三年以上十年以下有期徒刑；致人死亡或者以特别残忍手段致人重伤造成严重残疾的，处十年以上有期徒刑、无期徒刑或者死刑。本法另有规定的，依照规定。"
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "第253条之一最高刑为七年有期徒刑，不含无期徒刑或死刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 333 "1"
        "非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第333条第1款最高刑为十年有期徒刑，不含无期徒刑或死刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "七档主刑中唯有第234条第2款后段（致人死亡或特别残忍手段致重伤严重残疾）允许判处无期徒刑或者死刑。"
     scopeNote := "死刑适用另受刑法总则第48、49条限制。" },
   fun
   | .upToThreeYearsDetentionOrSurveillance => false
   | .upToThreeYearsOrDetention => false
   | .upToFiveYearsFixedTerm => false
   | .threeToSevenYearsFixedTerm => false
   | .threeToTenYearsFixedTerm => false
   | .fiveToTenYearsFixedTerm => false
   | .tenYearsOrMoreLifeOrDeath => true⟩

/-- 法定刑幅度组合：自由刑档位、罚金刑配置、是否在对应档位内从重处罚、以及是否适用单位双罚判处罚金。 -/
@[legal_model] structure PersonalOrderSentenceBand where
  custodial : PersonalOrderCustodialTier
  fineMode : PersonalOrderFineMode
  heavierWithinTier : Bool
  unitDualFine : Bool
  deriving DecidableEq, Repr

theorem personalOrderCustodialBounds_and_fine_edges :
    personalOrderMonthBounds.expected .upToThreeYearsDetentionOrSurveillance = (0, some 36) ∧
    personalOrderMonthBounds.expected .upToThreeYearsOrDetention = (0, some 36) ∧
    personalOrderMonthBounds.expected .upToFiveYearsFixedTerm = (0, some 60) ∧
    personalOrderMonthBounds.expected .threeToSevenYearsFixedTerm = (36, some 84) ∧
    personalOrderMonthBounds.expected .threeToTenYearsFixedTerm = (36, some 120) ∧
    personalOrderMonthBounds.expected .fiveToTenYearsFixedTerm = (60, some 120) ∧
    personalOrderMonthBounds.expected .tenYearsOrMoreLifeOrDeath = (120, none) ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsDetentionOrSurveillance 0 = true ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsDetentionOrSurveillance 36 = true ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsDetentionOrSurveillance 37 = false ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsOrDetention 0 = true ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsOrDetention 36 = true ∧
    personalOrderMonthsWithinTier.expected .upToThreeYearsOrDetention 37 = false ∧
    personalOrderMonthsWithinTier.expected .upToFiveYearsFixedTerm 0 = true ∧
    personalOrderMonthsWithinTier.expected .upToFiveYearsFixedTerm 60 = true ∧
    personalOrderMonthsWithinTier.expected .upToFiveYearsFixedTerm 61 = false ∧
    personalOrderMonthsWithinTier.expected .threeToSevenYearsFixedTerm 35 = false ∧
    personalOrderMonthsWithinTier.expected .threeToSevenYearsFixedTerm 36 = true ∧
    personalOrderMonthsWithinTier.expected .threeToSevenYearsFixedTerm 84 = true ∧
    personalOrderMonthsWithinTier.expected .threeToSevenYearsFixedTerm 85 = false ∧
    personalOrderMonthsWithinTier.expected .threeToTenYearsFixedTerm 35 = false ∧
    personalOrderMonthsWithinTier.expected .threeToTenYearsFixedTerm 36 = true ∧
    personalOrderMonthsWithinTier.expected .threeToTenYearsFixedTerm 120 = true ∧
    personalOrderMonthsWithinTier.expected .threeToTenYearsFixedTerm 121 = false ∧
    personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm 59 = false ∧
    personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm 60 = true ∧
    personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm 120 = true ∧
    personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm 121 = false ∧
    personalOrderMonthsWithinTier.expected .tenYearsOrMoreLifeOrDeath 119 = false ∧
    personalOrderMonthsWithinTier.expected .tenYearsOrMoreLifeOrDeath 120 = true ∧
    personalOrderAllowsLifeOrDeath.expected .upToThreeYearsDetentionOrSurveillance = false ∧
    personalOrderAllowsLifeOrDeath.expected .upToThreeYearsOrDetention = false ∧
    personalOrderAllowsLifeOrDeath.expected .upToFiveYearsFixedTerm = false ∧
    personalOrderAllowsLifeOrDeath.expected .threeToSevenYearsFixedTerm = false ∧
    personalOrderAllowsLifeOrDeath.expected .threeToTenYearsFixedTerm = false ∧
    personalOrderAllowsLifeOrDeath.expected .fiveToTenYearsFixedTerm = false ∧
    personalOrderAllowsLifeOrDeath.expected .tenYearsOrMoreLifeOrDeath = true := by
  decide

theorem personalOrderMonthsWithinTier_iff (tier : PersonalOrderCustodialTier) (months : Nat) :
    personalOrderMonthsWithinTier.expected tier months = true ↔
      (personalOrderMonthBounds.expected tier).1 ≤ months ∧
      match (personalOrderMonthBounds.expected tier).2 with
      | some hi => months ≤ hi
      | none => True := by
  cases tier <;>
    dsimp only [personalOrderMonthsWithinTier, personalOrderMonthBounds] <;>
    simp

/-! ## 二、第253条之一与《法释〔2017〕10号》第1至4、11条：个人信息范围、违反国家有关规定、匿名化除外与条数核算 -/

/-- 《法释〔2017〕10号》第1条界定的三类“公民个人信息”识别或反映路径。 -/
@[legal_model, legal_non_action] inductive PersonalInfoRecognitionMode where
  | identifiesAlone
  | identifiesCombined
  | reflectsActivity
  deriving DecidableEq, Repr

@[legal_model] def personalInfoRecognitionModes :
    LegalModel (List PersonalInfoRecognitionMode) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 1, "1"⟩,
        "刑法第二百五十三条之一规定的“公民个人信息”,是指以电子或者其他方式记录的能够单独或者与其他信息结合识别特定自然人身份或者反映特定自然人活动情况的各种信息，包括姓名、身份证件号码、通信通讯联系方式、住址、账号密码、财产状况、行踪轨迹等。"⟩
     methods := [.literal]
     conclusion := "公民个人信息涵盖以电子或其他方式记录的能够单独识别特定自然人身份、与其他信息结合识别特定自然人身份、或者反映特定自然人活动情况三类信息。"
     scopeNote := "载体不限于电子数据，纸质等其他记录方式均包含在内。" },
   [.identifiesAlone, .identifiesCombined, .reflectsActivity]⟩

@[legal_model] def personalInfoRecognitionModeTerms :
    LegalModel.EnumerationMapping personalInfoRecognitionModes :=
  { entries := [
      ("单独", [.identifiesAlone]),
      ("与其他信息结合识别特定自然人身份", [.identifiesCombined]),
      ("反映特定自然人活动情况", [.reflectsActivity])] }

/-- 公民个人信息定性事实：是否以电子或其他方式记录，以及是否满足三类识别或反映功能之一。 -/
@[legal_model] structure PersonalInfoScopeFacts where
  recordedElectronicallyOrOtherwise : FactStatus
  identifiesAlone : FactStatus
  identifiesCombined : FactStatus
  reflectsActivity : FactStatus

/-- 《法释〔2017〕10号》第1条公民个人信息定性模型。 -/
@[legal_model] def qualifiesAsPersonalInfo :
    LegalModel (PersonalInfoScopeFacts → FactStatus) :=
  ⟨{ source := personalInfoRecognitionModes.reading.source
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "《刑法》第253条之一以“公民个人信息”为犯罪对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "信息须以电子或者其他方式记录，且满足单独识别特定自然人身份、结合识别特定自然人身份或反映特定自然人活动情况之一。"
     scopeNote := "匿名化信息除外规则由《法释〔2017〕10号》第3条第2款另行核定。"
     externalFacts := ["涉案信息记录方式及对特定自然人身份或活动情况的可识别性。"] },
   fun f =>
     f.recordedElectronicallyOrOtherwise.and
       (f.identifiesAlone.or (f.identifiesCombined.or f.reflectsActivity))⟩

/-- 《法释〔2017〕10号》第2条界定“违反国家有关规定”涵盖的三级规范层级。 -/
@[legal_model, legal_non_action] inductive StateRegulationLevel where
  | nationalLaw
  | administrativeRegulation
  | departmentalRule
  deriving DecidableEq, Repr

@[legal_model] def stateRegulationLevels :
    LegalModel (List StateRegulationLevel) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 2, "1"⟩,
        "违反法律、行政法规、部门规章有关公民个人信息保护的规定的，应当认定为刑法第二百五十三条之一规定的“违反国家有关规定”。"⟩
     methods := [.literal]
     conclusion := "第253条之一“违反国家有关规定”涵盖法律、行政法规、部门规章三个规范层级有关公民个人信息保护的规定。"
     scopeNote := "区别于《刑法》第96条“违反国家规定”（仅限法律和行政法规），本罪明文包含部门规章。" },
   [.nationalLaw, .administrativeRegulation, .departmentalRule]⟩

@[legal_model] def stateRegulationLevelTerms :
    LegalModel.EnumerationMapping stateRegulationLevels :=
  { entries := [
      ("法律", [.nationalLaw]),
      ("行政法规", [.administrativeRegulation]),
      ("部门规章", [.departmentalRule])] }

/-- 违反国家有关规定事实：分别记录违反法律、行政法规、部门规章中个人信息保护规定的状态。 -/
@[legal_model] structure StateRegulationViolationFacts where
  violatesNationalLaw : FactStatus
  violatesAdminRegulation : FactStatus
  violatesDepartmentalRule : FactStatus

/-- 《法释〔2017〕10号》第2条“违反国家有关规定”判定模型。 -/
@[legal_model] def qualifiesViolatingStateProvisions :
    LegalModel (StateRegulationViolationFacts → FactStatus) :=
  ⟨{ source := stateRegulationLevels.reading.source
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "《刑法》第253条之一第1、2款均以“违反国家有关规定”为前置违法性要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "违反法律、行政法规或者部门规章任一层级有关公民个人信息保护规定的，均满足“违反国家有关规定”。"
     scopeNote := "地方性法规或企业内部规章未列入第2条明文层级。"
     externalFacts := ["行为所违反的个人信息保护规范所属效力层级。"] },
   fun f =>
     f.violatesNationalLaw.or (f.violatesAdminRegulation.or f.violatesDepartmentalRule)⟩

/-- 《刑法》第253条之一第1、3款结合《法释〔2017〕10号》第3、4条的四类实行行为方式。 -/
@[legal_model, legal_non_action] inductive PersonalInfoConductKind where
  | sellToOthers
  | provideToOthers
  | stealPersonalInfo
  | otherIllegalAcquisition
  deriving DecidableEq, Repr

@[legal_model] def personalInfoConductKinds :
    LegalModel (List PersonalInfoConductKind) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "3"
        "窃取或者以其他方法非法获取公民个人信息的，依照第一款的规定处罚。",
        .relatedProvision, "第253条之一第3款将窃取或者以其他方法非法获取公民个人信息纳入第一款处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 3, "1"⟩,
        "向特定人提供公民个人信息，以及通过信息网络或者其他途径发布公民个人信息的，应当认定为刑法第二百五十三条之一规定的“提供公民个人信息”。"⟩,
        .authoritativeInterpretation, "《法释〔2017〕10号》第3条第1款明确向特定人提供及通过网络或其他途径发布均属提供。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 4, "1"⟩,
        "违反国家有关规定，通过购买、收受、交换等方式获取公民个人信息，或者在履行职责、提供服务过程中收集公民个人信息的，属于刑法第二百五十三条之一第三款规定的“以其他方法非法获取公民个人信息”。"⟩,
        .authoritativeInterpretation, "《法释〔2017〕10号》第4条明确违规购买、收受、交换及履职服务违规收集属以其他方法非法获取。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第253条之一的实行行为分为向他人出售、提供公民个人信息、窃取及以其他方法非法获取公民个人信息四类。"
     scopeNote := "未经被收集者同意提供合法收集信息的匿名化除外由第3条第2款专门核定。" },
   [.sellToOthers, .provideToOthers, .stealPersonalInfo, .otherIllegalAcquisition]⟩

@[legal_model] def personalInfoConductKindTerms :
    LegalModel.EnumerationMapping personalInfoConductKinds :=
  { entries := [
      ("向他人出售", [.sellToOthers]),
      ("提供公民个人信息", [.provideToOthers]),
      ("窃取", [.stealPersonalInfo]),
      ("以其他方法非法获取公民个人信息", [.otherIllegalAcquisition])] }

/-- 《法释〔2017〕10号》第3条第2款未经同意对外提供合法收集信息及匿名化除外事实。 -/
@[legal_model] structure AnonymizedProvisionFacts where
  lawfullyCollectedInitially : FactStatus
  providedWithoutSubjectConsent : FactStatus
  processedUnidentifiable : FactStatus
  irrecoverable : FactStatus

/-- 《法释〔2017〕10号》第3条第2款“提供公民个人信息”及“经过处理无法识别特定个人且不能复原的除外”模型。 -/
@[legal_model] def qualifiesArt3Para2Provision :
    LegalModel (AnonymizedProvisionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 3, "2"⟩,
        "未经被收集者同意，将合法收集的公民个人信息向他人提供的，属于刑法第二百五十三条之一规定的“提供公民个人信息”，但是经过处理无法识别特定个人且不能复原的除外。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 3, "1"⟩,
        "向特定人提供公民个人信息，以及通过信息网络或者其他途径发布公民个人信息的，应当认定为刑法第二百五十三条之一规定的“提供公民个人信息”。"⟩,
        .relatedProvision, "第3条第1款界定一般提供与网络发布行为。"⟩]
     methods := [.literal, .systematic]
     conclusion := "将合法收集的公民个人信息未经被收集者同意向他人提供的，唯有同时满足“经过处理无法识别特定个人”且“不能复原”两项条件方可除外；仅去标识化但可复原的仍属提供公民个人信息。"
     scopeNote := "已获被收集者有效同意的不构成未经同意提供。"
     externalFacts := ["初始收集的合法性、被收集者同意状态、脱敏处理后是否无法识别特定个人以及技术上是否不能复原。"] },
   fun f =>
     let anonymizedSafeHarbor := f.processedUnidentifiable.and f.irrecoverable
     FactStatus.all [
       f.lawfullyCollectedInitially,
       f.providedWithoutSubjectConsent,
       anonymizedSafeHarbor.not]⟩

/-- 《法释〔2017〕10号》第11条第3款批量查获信息条数核减输入：查获总条数、经查证不真实条数、经查证重复条数。 -/
@[legal_model] structure BatchSeizureFacts where
  seizedCount : Nat
  provenUnauthenticCount : Nat
  provenDuplicateCount : Nat
  deriving DecidableEq, Repr

/-- 《法释〔2017〕10号》第11条第3款批量公民个人信息有效条数认定模型。 -/
@[legal_model] def deduplicateBatchRecords :
    LegalModel (BatchSeizureFacts → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 11, "3"⟩,
        "对批量公民个人信息的条数，根据查获的数量直接认定，但是有证据证明信息不真实或者重复的除外。"⟩
     methods := [.literal]
     conclusion := "批量公民个人信息以查获数量为基准，扣减有证据证明不真实或者重复的条数（扣减上限为查获总数）。"
     scopeNote := "不真实与重复条数按已查证的不重叠无效记录计入扣减额。"
     assumptions := ["查获条数与经证据证明的不真实、重复条数均以非负整数条数（Nat）计量。"]
     externalFacts := ["查获批量信息总数及经证据查证属不真实或重复的条数。"] },
   fun b => b.seizedCount - (b.provenUnauthenticCount + b.provenDuplicateCount)⟩

/-- 《法释〔2017〕10号》第11条第1、2款获取后转售与多对象分别提供条数核算输入。 -/
@[legal_model] structure LifecycleCountFacts where
  acquiredValidCount : Nat
  resoldFromAcquiredCount : Nat
  distinctRecipientCount : Nat
  independentProvidedCount : Nat
  deriving DecidableEq, Repr

/-- 《法释〔2017〕10号》第11条第1、2款条数合并模型：
非法获取后又向单一下家出售或提供的部分不重复计算（`distinctRecipientCount ≤ 1` 时该池计 `acquiredValidCount`）；
同一批已获取信息向 `k ≥ 2` 个不同单位或个人分别出售、提供的，未转售余部计1次、转售部分按不同接收对象数 `k` 累计计算，再加上独立提供有效条数。 -/
@[legal_model] def aggregatePersonalInfoLifecycleCount :
    LegalModel (LifecycleCountFacts → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 11, "1"⟩,
        "非法获取公民个人信息后又出售或者提供的，公民个人信息的条数不重复计算。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 11, "2"⟩,
        "向不同单位或者个人分别出售、提供同一公民个人信息的，公民个人信息的条数累计计算。"⟩,
        .relatedProvision, "第11条第2款规定向不同单位或个人分别出售提供同一信息的条数累计计算。"⟩]
     methods := [.literal, .systematic]
     conclusion := "同一信息先非法获取后向单一对象出售的不重复累加获取与出售两次；向多个不同单位或个人分别出售或提供的，按接收对象人次累计条数。"
     scopeNote := "转售自同一非法获取池的条数上限受该池有效获取条数约束。"
     assumptions := ["各项有效信息条数与不同接收对象个数均为非负整数（Nat）。"]
     externalFacts := ["有效非法获取条数、其中对外转售条数、分别接收的不同单位或个人数量，以及独立直接出售提供条数。"] },
   fun c =>
     let overlap := min c.acquiredValidCount c.resoldFromAcquiredCount
     c.acquiredValidCount + overlap * (c.distinctRecipientCount - 1) + c.independentProvidedCount⟩

theorem personalInfoScope_and_stateProvisions_iff
    (sf : PersonalInfoScopeFacts) (vf : StateRegulationViolationFacts) :
    (qualifiesAsPersonalInfo.expected sf = .established ↔
      sf.recordedElectronicallyOrOtherwise = .established ∧
      (sf.identifiesAlone = .established ∨
       sf.identifiesCombined = .established ∨
       sf.reflectsActivity = .established)) ∧
    (qualifiesViolatingStateProvisions.expected vf = .established ↔
      vf.violatesNationalLaw = .established ∨
      vf.violatesAdminRegulation = .established ∨
      vf.violatesDepartmentalRule = .established) ∧
    qualifiesViolatingStateProvisions.expected ⟨.negated, .negated, .established⟩ = .established := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [qualifiesAsPersonalInfo, FactStatus.and_eq_established_iff, or_established_iff]
  · simp only [qualifiesViolatingStateProvisions, or_established_iff]

theorem art3Para2_anonymizedCarveOut_iff_and_reversible_boundary
    (f : AnonymizedProvisionFacts) :
    (qualifiesArt3Para2Provision.expected f = .established ↔
      f.lawfullyCollectedInitially = .established ∧
      f.providedWithoutSubjectConsent = .established ∧
      (f.processedUnidentifiable = .negated ∨ f.irrecoverable = .negated)) ∧
    qualifiesArt3Para2Provision.expected
      ⟨.established, .established, .established, .negated⟩ = .established ∧
    qualifiesArt3Para2Provision.expected
      ⟨.established, .established, .negated, .established⟩ = .established ∧
    qualifiesArt3Para2Provision.expected
      ⟨.established, .established, .established, .established⟩ = .negated := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [qualifiesArt3Para2Provision, FactStatus.all, FactStatus.and_eq_established_iff,
    not_established_iff, and_negated_iff, and_true]

theorem art11_recordCount_deduplication_nonDouble_and_multiRecipient
    (b : BatchSeizureFacts) (n k : Nat) :
    deduplicateBatchRecords.expected b +
      min b.seizedCount (b.provenUnauthenticCount + b.provenDuplicateCount) = b.seizedCount ∧
    deduplicateBatchRecords.expected ⟨6_000, 700, 400⟩ = 4_900 ∧
    aggregatePersonalInfoLifecycleCount.expected ⟨n, n, 1, 0⟩ = n ∧
    (0 < n → aggregatePersonalInfoLifecycleCount.expected ⟨n, n, 1, 0⟩ < n + n) ∧
    (1 ≤ k → aggregatePersonalInfoLifecycleCount.expected ⟨n, n, k, 0⟩ = n * k) ∧
    aggregatePersonalInfoLifecycleCount.expected ⟨3_000, 3_000, 2, 100⟩ = 6_100 := by
  refine ⟨?_, by decide, ?_, ?_, ?_, by decide⟩
  · dsimp only [deduplicateBatchRecords]
    omega
  · dsimp only [aggregatePersonalInfoLifecycleCount]
    have hmin : min n n = n := Nat.min_self n
    simp [hmin]
  · intro hn
    dsimp only [aggregatePersonalInfoLifecycleCount]
    have hmin : min n n = n := Nat.min_self n
    rw [hmin]
    omega
  · intro hk
    dsimp only [aggregatePersonalInfoLifecycleCount]
    have hmin : min n n = n := Nat.min_self n
    rw [hmin]
    calc
      n + n * (k - 1) + 0 = n * 1 + n * (k - 1) := by simp
      _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
      _ = n * k := by congr 1; omega

/-! ## 三、第253条之一与《法释〔2017〕10号》第5、7条：三档敏感度加权折算、履职内鬼折半与十倍升档 -/

/-- 《法释〔2017〕10号》第5条第1款第3至5项划分的三档公民个人信息敏感度类别。 -/
@[legal_model, legal_non_action] inductive PersonalInfoSensitivityTier where
  | tierA_trackCommContentCreditProperty
  | tierB_accommCommRecordHealthTransaction
  | tierC_otherGeneralPersonalInfo
  deriving DecidableEq, Repr

@[legal_model] def personalInfoSensitivityTiers :
    LegalModel (List PersonalInfoSensitivityTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 5, "1"⟩,
        "非法获取、出售或者提供公民个人信息，具有下列情形之一的，应当认定为刑法第二百五十三条之一规定的“情节严重”：\n（一）出售或者提供行踪轨迹信息，被他人用于犯罪的；\n（二）知道或者应当知道他人利用公民个人信息实施犯罪，向其出售或者提供的；\n（三）非法获取、出售或者提供行踪轨迹信息、通信内容、征信信息、财产信息五十条以上的；\n（四）非法获取、出售或者提供住宿信息、通信记录、健康生理信息、交易信息等其他可能影响人身、财产安全的公民个人信息五百条以上的；\n（五）非法获取、出售或者提供第三项、第四项规定以外的公民个人信息五千条以上的；\n（六）数量未达到第三项至第五项规定标准，但是按相应比例合计达到有关数量标准的；\n（七）违法所得五千元以上的；\n（八）将在履行职责或者提供服务过程中获得的公民个人信息出售或者提供给他人，数量或者数额达到第三项至第七项规定标准一半以上的；\n（九）曾因侵犯公民个人信息受过刑事处罚或者二年内受过行政处罚，又非法获取、出售或者提供公民个人信息的；\n（十）其他情节严重的情形。"⟩
     methods := [.literal, .systematic]
     conclusion := "第5条第1款第3至5项按50条、500条、5000条十倍递进梯度将公民个人信息划分为核心敏感（行踪轨迹、通信内容、征信、财产）、重要敏感（住宿、通信记录、健康生理、交易等）与普通信息三档。"
     scopeNote := "混合多档信息按第5条第1款第6项相应比例合计折算。" },
   [.tierA_trackCommContentCreditProperty,
    .tierB_accommCommRecordHealthTransaction,
    .tierC_otherGeneralPersonalInfo]⟩

@[legal_model] def personalInfoSensitivityTierTerms :
    LegalModel.EnumerationMapping personalInfoSensitivityTiers :=
  { entries := [
      ("行踪轨迹信息、通信内容", [.tierA_trackCommContentCreditProperty]),
      ("住宿信息、通信记录", [.tierB_accommCommRecordHealthTransaction]),
      ("五千条以上", [.tierC_otherGeneralPersonalInfo])] }

/-- 《法释〔2017〕10号》第5条第1款第3至6项精确整数加权折算模型（以第5项普通信息1条为1个基准单位）：
`1` 条第一档信息折合 `100` 单位（`50 × 100 = 5,000`），`1` 条第二档信息折合 `10` 单位（`500 × 10 = 5,000`），`1` 条第三档普通信息折合 `1` 单位（`5,000 × 1 = 5,000`）。 -/
@[legal_model] def personalInfoWeightedUnits :
    LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 5, "1.6"⟩,
        "（六）数量未达到第三项至第五项规定标准，但是按相应比例合计达到有关数量标准的；"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 5, "1.3"⟩,
        "（三）非法获取、出售或者提供行踪轨迹信息、通信内容、征信信息、财产信息五十条以上的；"⟩,
        .relatedProvision, "第一档信息入罪数量标准为50条（每条权重 5000 / 50 = 100）。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 5, "1.4"⟩,
        "（四）非法获取、出售或者提供住宿信息、通信记录、健康生理信息、交易信息等其他可能影响人身、财产安全的公民个人信息五百条以上的；"⟩,
        .relatedProvision, "第二档信息入罪数量标准为500条（每条权重 5000 / 500 = 10）。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 5, "1.5"⟩,
        "（五）非法获取、出售或者提供第三项、第四项规定以外的公民个人信息五千条以上的；"⟩,
        .relatedProvision, "第三档普通信息入罪数量标准为5000条（每条权重 5000 / 5000 = 1）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "三档信息按 `tierA / 50 + tierB / 500 + tierC / 5000` 比例合计，通分乘以公分母 5000 后等价于精确整数加权和 `100 * tierA + 10 * tierB + tierC`。"
     scopeNote := "采用公分母 5000 整数通分，完全消除整数除法截断与浮点舍入误差。"
     assumptions := ["三档有效信息条数均已按《法释〔2017〕10号》第11条完成去重与真实性核定。"] },
   fun tierACount tierBCount tierCCount =>
     100 * tierACount + 10 * tierBCount + tierCCount⟩

/-- 《刑法》第253条之一第1款的两档情节阶梯。 -/
@[legal_model, legal_non_action] inductive Art253_1SeverityTier where
  | serious
  | especiallySerious
  deriving DecidableEq, Repr

@[legal_model] def art253_1SeverityTiers :
    LegalModel (List Art253_1SeverityTier) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     methods := [.literal]
     conclusion := "侵犯公民个人信息罪按情节严重与情节特别严重划分为两档量刑阶梯。"
     scopeNote := "具体定罪量刑数量、数额与严重后果标准由《法释〔2017〕10号》第5、6条界定。" },
   [.serious, .especiallySerious]⟩

@[legal_model] def art253_1SeverityTierTerms :
    LegalModel.EnumerationMapping art253_1SeverityTiers :=
  { entries := [
      ("情节严重的", [.serious]),
      ("情节特别严重的", [.especiallySerious])] }

/-- 《刑法》第253条之一结合《法释〔2017〕10号》第5条第1、2款的通用定罪分档输入（金额单位为整数“分”，`1 元 = 100 分`）。 -/
@[legal_model] structure Art253_1GeneralFacts where
  violatesStateProvisions : FactStatus
  hasPersonalInfoConduct : FactStatus
  insiderDutyOrServiceSaleOrProvision : FactStatus
  tierACount : Nat
  tierBCount : Nat
  tierCCount : Nat
  illegalGainFen : Nat
  soldOrProvidedLocationUsedInCrime : FactStatus
  knewOrShouldKnowBuyerCrime : FactStatus
  priorCriminalOrTwoYearAdminPenalty : FactStatus
  otherSeriousPlot : FactStatus
  causedDeathSeriousInjuryInsanityOrKidnapping : FactStatus
  causedMajorEconomicLossOrAdverseImpact : FactStatus
  otherEspeciallySeriousPlot : FactStatus

/-- 《刑法》第253条之一第1至3款结合《法释〔2017〕10号》第5条第1、2款通用定罪与两档量刑判定模型。 -/
@[legal_model] def evaluateArt253_1General :
    LegalModel (Art253_1GeneralFacts → FactStatus × Option Art253_1SeverityTier) :=
  ⟨{ source := personalOrderCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "2"
        "违反国家有关规定，将在履行职责或者提供服务过程中获得的公民个人信息，出售或者提供给他人的，依照前款的规定从重处罚。",
        .relatedProvision, "第253条之一第2款规定履职或服务中获得信息出售提供的从重处罚。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "3"
        "窃取或者以其他方法非法获取公民个人信息的，依照第一款的规定处罚。",
        .relatedProvision, "第253条之一第3款将非法获取行为统一纳入第1款两档处罚。"⟩,
       ⟨personalInfoSensitivityTiers.reading.source, .authoritativeInterpretation,
        "《法释〔2017〕10号》第5条第1款界定十项“情节严重”情形（含第8项履职服务出售提供减半标准）。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 5, "2"⟩,
        "实施前款规定的行为，具有下列情形之一的，应当认定为刑法第二百五十三条之一第一款规定的“情节特别严重”：\n（一）造成被害人死亡、重伤、精神失常或者被绑架等严重后果的；\n（二）造成重大经济损失或者恶劣社会影响的；\n（三）数量或者数额达到前款第三项至第八项规定标准十倍以上的；\n（四）其他情节特别严重的情形。"⟩,
        .authoritativeInterpretation, "《法释〔2017〕10号》第5条第2款界定四项“情节特别严重”情形（含第3项第3至8项标准十倍以上）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "具备违反国家有关规定与个人信息实行行为前提下，满足第5条第1款任一情形入罪（情节严重），满足第5条第2款任一情形升入情节特别严重；特别严重事实未决时保持入罪确证而档位暂空。"
     scopeNote := "为合法经营活动仅购买、收受普通个人信息的特殊门槛由《法释〔2017〕10号》第6条模型单独处理。"
     assumptions := ["违法所得数额以整数分（1元 = 100分）精确计量。"]
     externalFacts := ["前置违法性、实行行为、是否系履职或提供服务中获得信息对外出售提供、三档有效条数、违法所得分值及各项定性危害后果。"] },
   fun f =>
     let prereq := f.violatesStateProvisions.and f.hasPersonalInfoConduct
     let w := personalInfoWeightedUnits.expected f.tierACount f.tierBCount f.tierCCount
     let quantSerious :=
       (FactStatus.ofBool (decide (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen))).or
         (f.insiderDutyOrServiceSaleOrProvision.and
           (FactStatus.ofBool (decide (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen))))
     let seriousReached :=
       anyStatus [
         f.soldOrProvidedLocationUsedInCrime,
         f.knewOrShouldKnowBuyerCrime,
         quantSerious,
         f.priorCriminalOrTwoYearAdminPenalty,
         f.otherSeriousPlot]
     let quantEsp :=
       (FactStatus.ofBool (decide (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen))).or
         (f.insiderDutyOrServiceSaleOrProvision.and
           (FactStatus.ofBool (decide (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen))))
     let espReached :=
       anyStatus [
         f.causedDeathSeriousInjuryInsanityOrKidnapping,
         f.causedMajorEconomicLossOrAdverseImpact,
         quantEsp,
         f.otherEspeciallySeriousPlot]
     let conv := prereq.and (seriousReached.or espReached)
     if conv = .established then
       match espReached with
       | .established => (.established, some .especiallySerious)
       | .negated => (.established, some .serious)
       | .undetermined => (.established, none)
     else
       (conv, none)⟩

/-- 《刑法》第253条之一第1、2、4款结合《法释〔2017〕10号》第7条的法定刑配置映射。 -/
@[legal_model] def art253_1SentenceBand :
    LegalModel (Art253_1SeverityTier → Bool → Bool → PersonalOrderSentenceBand) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "4"
        "单位犯前三款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该款的规定处罚。"
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "第1款规定情节严重处三年以下有期徒刑或拘役并处或单处罚金，情节特别严重处三年以上七年以下有期徒刑并处罚金。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 253 1) "2"
        "违反国家有关规定，将在履行职责或者提供服务过程中获得的公民个人信息，出售或者提供给他人的，依照前款的规定从重处罚。",
        .relatedProvision, "第2款规定履职或服务中获得信息出售提供的依照第1款从重处罚（档内从重）。"⟩,
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 7, "1"⟩,
        "单位犯刑法第二百五十三条之一规定之罪的，依照本解释规定的相应自然人犯罪的定罪量刑标准，对直接负责的主管人员和其他直接责任人员定罪处罚，并对单位判处罚金。"⟩,
        .authoritativeInterpretation, "《法释〔2017〕10号》第7条明确单位犯罪适用与自然人相同的定罪量刑标准并对单位判处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "情节严重适用三年以下或拘役并处或单处罚金，情节特别严重适用三至七年有期徒刑并处罚金；履职服务出售提供在对应档位内从重处罚；单位犯罪适用自然人标准并对单位双罚判处罚金。"
     scopeNote := "单位犯罪对直接负责的主管人员和其他直接责任人员的自由刑与罚金档位同自然人一致。" },
   fun tier insiderAggravated isUnitOffence =>
     match tier with
     | .serious =>
       ⟨.upToThreeYearsOrDetention, .concurrentOrStandaloneFine, insiderAggravated, isUnitOffence⟩
     | .especiallySerious =>
       ⟨.threeToSevenYearsFixedTerm, .mandatoryConcurrentFine, insiderAggravated, isUnitOffence⟩⟩

@[legal_auxiliary "第253条之一量刑档位单调序值（0=未定档，1=情节严重，2=情节特别严重）"]
private def art253_1TierRank : Option Art253_1SeverityTier → Nat
  | none => 0
  | some .serious => 1
  | some .especiallySerious => 2

theorem art5WeightedAggregation_iff_and_exact_proportion (a b c : Nat) :
    (5_000 ≤ personalInfoWeightedUnits.expected a b c ↔ 5_000 ≤ 100 * a + 10 * b + c) ∧
    (5_000 ≤ personalInfoWeightedUnits.expected a 0 0 ↔ 50 ≤ a) ∧
    (5_000 ≤ personalInfoWeightedUnits.expected 0 b 0 ↔ 500 ≤ b) ∧
    (5_000 ≤ personalInfoWeightedUnits.expected 0 0 c ↔ 5_000 ≤ c) ∧
    personalInfoWeightedUnits.expected 20 200 1_000 = 5_000 ∧
    personalInfoWeightedUnits.expected 19 200 1_000 = 4_900 ∧
    personalInfoWeightedUnits.expected 20 199 1_000 = 4_990 ∧
    personalInfoWeightedUnits.expected 20 200 999 = 4_999 := by
  dsimp only [personalInfoWeightedUnits]
  refine ⟨Iff.rfl, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · omega
  · omega
  · omega

theorem art253_1GeneralLadder_serious_and_especiallySerious_iff (f : Art253_1GeneralFacts) :
    let w := 100 * f.tierACount + 10 * f.tierBCount + f.tierCCount
    let espProp :=
      f.causedDeathSeriousInjuryInsanityOrKidnapping = .established ∨
      f.causedMajorEconomicLossOrAdverseImpact = .established ∨
      (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) ∨
      (f.insiderDutyOrServiceSaleOrProvision = .established ∧
        (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) ∨
      f.otherEspeciallySeriousPlot = .established
    let espNegProp :=
      f.causedDeathSeriousInjuryInsanityOrKidnapping = .negated ∧
      f.causedMajorEconomicLossOrAdverseImpact = .negated ∧
      ¬(50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) ∧
      (f.insiderDutyOrServiceSaleOrProvision = .negated ∨
        ¬(25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) ∧
      f.otherEspeciallySeriousPlot = .negated
    let serProp :=
      f.soldOrProvidedLocationUsedInCrime = .established ∨
      f.knewOrShouldKnowBuyerCrime = .established ∨
      (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen) ∨
      (f.insiderDutyOrServiceSaleOrProvision = .established ∧
        (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen)) ∨
      f.priorCriminalOrTwoYearAdminPenalty = .established ∨
      f.otherSeriousPlot = .established
    (evaluateArt253_1General.expected f = (.established, some .especiallySerious) ↔
      f.violatesStateProvisions = .established ∧
      f.hasPersonalInfoConduct = .established ∧
      espProp) ∧
    (evaluateArt253_1General.expected f = (.established, some .serious) ↔
      f.violatesStateProvisions = .established ∧
      f.hasPersonalInfoConduct = .established ∧
      serProp ∧
      espNegProp) := by
  dsimp only [evaluateArt253_1General, personalInfoWeightedUnits]
  let w := 100 * f.tierACount + 10 * f.tierBCount + f.tierCCount
  have hqS1_est :
      FactStatus.ofBool (decide (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen)) = .established ↔
        (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen) :=
    ofBool_established_iff _
  have hqS2_est :
      FactStatus.ofBool (decide (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen)) = .established ↔
        (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen) :=
    ofBool_established_iff _
  have hqE1_est :
      FactStatus.ofBool (decide (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen)) = .established ↔
        (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) :=
    ofBool_established_iff _
  have hqE2_est :
      FactStatus.ofBool (decide (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) = .established ↔
        (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen) :=
    ofBool_established_iff _
  have hqE1_neg :
      FactStatus.ofBool (decide (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen)) = .negated ↔
        ¬(50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) :=
    ofBool_negated_iff _
  have hqE2_neg :
      FactStatus.ofBool (decide (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) = .negated ↔
        ¬(25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen) :=
    ofBool_negated_iff _
  generalize hser : anyStatus [f.soldOrProvidedLocationUsedInCrime, f.knewOrShouldKnowBuyerCrime,
    (FactStatus.ofBool (decide (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen))).or
      (f.insiderDutyOrServiceSaleOrProvision.and
        (FactStatus.ofBool (decide (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen)))),
    f.priorCriminalOrTwoYearAdminPenalty, f.otherSeriousPlot] = ser
  generalize hesp : anyStatus [f.causedDeathSeriousInjuryInsanityOrKidnapping,
    f.causedMajorEconomicLossOrAdverseImpact,
    (FactStatus.ofBool (decide (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen))).or
      (f.insiderDutyOrServiceSaleOrProvision.and
        (FactStatus.ofBool (decide (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)))),
    f.otherEspeciallySeriousPlot] = esp
  have hser_est : ser = .established ↔
      f.soldOrProvidedLocationUsedInCrime = .established ∨
      f.knewOrShouldKnowBuyerCrime = .established ∨
      (5_000 ≤ w ∨ 500_000 ≤ f.illegalGainFen) ∨
      (f.insiderDutyOrServiceSaleOrProvision = .established ∧
        (2_500 ≤ w ∨ 250_000 ≤ f.illegalGainFen)) ∨
      f.priorCriminalOrTwoYearAdminPenalty = .established ∨
      f.otherSeriousPlot = .established := by
    rw [← hser, anyStatus_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      or_established_iff, FactStatus.and_eq_established_iff, hqS1_est, hqS2_est]
    grind
  have hesp_est : esp = .established ↔
      f.causedDeathSeriousInjuryInsanityOrKidnapping = .established ∨
      f.causedMajorEconomicLossOrAdverseImpact = .established ∨
      (50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) ∨
      (f.insiderDutyOrServiceSaleOrProvision = .established ∧
        (25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) ∨
      f.otherEspeciallySeriousPlot = .established := by
    rw [← hesp, anyStatus_established_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      or_established_iff, FactStatus.and_eq_established_iff, hqE1_est, hqE2_est]
    grind
  have hesp_neg : esp = .negated ↔
      f.causedDeathSeriousInjuryInsanityOrKidnapping = .negated ∧
      f.causedMajorEconomicLossOrAdverseImpact = .negated ∧
      ¬(50_000 ≤ w ∨ 5_000_000 ≤ f.illegalGainFen) ∧
      (f.insiderDutyOrServiceSaleOrProvision = .negated ∨
        ¬(25_000 ≤ w ∨ 2_500_000 ≤ f.illegalGainFen)) ∧
      f.otherEspeciallySeriousPlot = .negated := by
    rw [← hesp, anyStatus_negated_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, or_negated_iff, and_negated_iff, hqE1_neg, hqE2_neg]
    grind
  constructor
  · rw [← hesp_est]
    cases hv : f.violatesStateProvisions <;>
      cases hc : f.hasPersonalInfoConduct <;>
      cases hs : ser <;>
      cases he : esp <;>
      simp [FactStatus.and, FactStatus.or]
  · rw [← hser_est, ← hesp_neg]
    cases hv : f.violatesStateProvisions <;>
      cases hc : f.hasPersonalInfoConduct <;>
      cases hs : ser <;>
      cases he : esp <;>
      simp [FactStatus.and, FactStatus.or]

theorem art253_1General_all_thresholds_and_insider_halving_boundaries :
    let eval (insider : FactStatus) (a b c gain : Nat) :=
      evaluateArt253_1General.expected
        ⟨.established, .established, insider, a, b, c, gain,
         .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    eval .negated 49 0 0 0 = (.negated, none) ∧
    eval .negated 50 0 0 0 = (.established, some .serious) ∧
    eval .negated 0 499 0 0 = (.negated, none) ∧
    eval .negated 0 500 0 0 = (.established, some .serious) ∧
    eval .negated 0 0 4_999 0 = (.negated, none) ∧
    eval .negated 0 0 5_000 0 = (.established, some .serious) ∧
    eval .negated 20 200 999 0 = (.negated, none) ∧
    eval .negated 20 200 1_000 0 = (.established, some .serious) ∧
    eval .negated 0 0 0 499_999 = (.negated, none) ∧
    eval .negated 0 0 0 500_000 = (.established, some .serious) ∧
    eval .negated 25 0 0 0 = (.negated, none) ∧
    eval .established 24 0 0 0 = (.negated, none) ∧
    eval .established 25 0 0 0 = (.established, some .serious) ∧
    eval .established 0 249 0 0 = (.negated, none) ∧
    eval .established 0 250 0 0 = (.established, some .serious) ∧
    eval .established 0 0 2_499 0 = (.negated, none) ∧
    eval .established 0 0 2_500 0 = (.established, some .serious) ∧
    eval .negated 0 0 0 250_000 = (.negated, none) ∧
    eval .established 0 0 0 249_999 = (.negated, none) ∧
    eval .established 0 0 0 250_000 = (.established, some .serious) ∧
    eval .negated 499 0 0 0 = (.established, some .serious) ∧
    eval .negated 500 0 0 0 = (.established, some .especiallySerious) ∧
    eval .negated 0 4_999 0 0 = (.established, some .serious) ∧
    eval .negated 0 5_000 0 0 = (.established, some .especiallySerious) ∧
    eval .negated 0 0 49_999 0 = (.established, some .serious) ∧
    eval .negated 0 0 50_000 0 = (.established, some .especiallySerious) ∧
    eval .negated 0 0 0 4_999_999 = (.established, some .serious) ∧
    eval .negated 0 0 0 5_000_000 = (.established, some .especiallySerious) ∧
    eval .negated 250 0 0 0 = (.established, some .serious) ∧
    eval .established 249 0 0 0 = (.established, some .serious) ∧
    eval .established 250 0 0 0 = (.established, some .especiallySerious) ∧
    eval .established 0 2_499 0 0 = (.established, some .serious) ∧
    eval .established 0 2_500 0 0 = (.established, some .especiallySerious) ∧
    eval .established 0 0 24_999 0 = (.established, some .serious) ∧
    eval .established 0 0 25_000 0 = (.established, some .especiallySerious) ∧
    eval .negated 0 0 0 2_500_000 = (.established, some .serious) ∧
    eval .established 0 0 0 2_499_999 = (.established, some .serious) ∧
    eval .established 0 0 0 2_500_000 = (.established, some .especiallySerious) := by
  dsimp only
  repeat (first | exact ⟨by decide, by decide⟩ | refine ⟨by decide, ?_⟩)

theorem art253_1General_monotonic_in_counts_and_gain
    (f₁ f₂ : Art253_1GeneralFacts)
    (hSameQual :
      f₁.violatesStateProvisions = f₂.violatesStateProvisions ∧
      f₁.hasPersonalInfoConduct = f₂.hasPersonalInfoConduct ∧
      f₁.insiderDutyOrServiceSaleOrProvision = f₂.insiderDutyOrServiceSaleOrProvision ∧
      f₁.soldOrProvidedLocationUsedInCrime = f₂.soldOrProvidedLocationUsedInCrime ∧
      f₁.knewOrShouldKnowBuyerCrime = f₂.knewOrShouldKnowBuyerCrime ∧
      f₁.priorCriminalOrTwoYearAdminPenalty = f₂.priorCriminalOrTwoYearAdminPenalty ∧
      f₁.otherSeriousPlot = f₂.otherSeriousPlot ∧
      f₁.causedDeathSeriousInjuryInsanityOrKidnapping = f₂.causedDeathSeriousInjuryInsanityOrKidnapping ∧
      f₁.causedMajorEconomicLossOrAdverseImpact = f₂.causedMajorEconomicLossOrAdverseImpact ∧
      f₁.otherEspeciallySeriousPlot = f₂.otherEspeciallySeriousPlot)
    (hInsDet : f₂.insiderDutyOrServiceSaleOrProvision ≠ .undetermined)
    (hA : f₁.tierACount ≤ f₂.tierACount)
    (hB : f₁.tierBCount ≤ f₂.tierBCount)
    (hC : f₁.tierCCount ≤ f₂.tierCCount)
    (hGain : f₁.illegalGainFen ≤ f₂.illegalGainFen) :
    art253_1TierRank (evaluateArt253_1General.expected f₁).2 ≤
      art253_1TierRank (evaluateArt253_1General.expected f₂).2 := by
  rcases hSameQual with ⟨hV, hCond, hIns, hLoc, hKnew, hPrior, hOthS, hDeath, hLoss, hOthE⟩
  have hW : 100 * f₁.tierACount + 10 * f₁.tierBCount + f₁.tierCCount ≤
      100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount := by omega
  cases hTier1 : (evaluateArt253_1General.expected f₁).2 with
  | none => simp [art253_1TierRank]
  | some t1 =>
    cases t1 with
    | serious =>
      have hEst1 : evaluateArt253_1General.expected f₁ = (.established, some .serious) := by
        unfold evaluateArt253_1General at hTier1 ⊢
        dsimp only at hTier1 ⊢
        split at hTier1
        · next hConv => split at hTier1 <;> simp_all
        · simp at hTier1
      rcases (art253_1GeneralLadder_serious_and_especiallySerious_iff f₁).2.mp hEst1 with
        ⟨hV1, hC1, hSer1, hEspNeg1⟩
      rw [hV] at hV1; rw [hCond] at hC1
      rw [hLoc, hKnew, hIns, hPrior, hOthS] at hSer1
      have hSer2 :
          f₂.soldOrProvidedLocationUsedInCrime = .established ∨
          f₂.knewOrShouldKnowBuyerCrime = .established ∨
          (5_000 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
            500_000 ≤ f₂.illegalGainFen) ∨
          (f₂.insiderDutyOrServiceSaleOrProvision = .established ∧
            (2_500 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
              250_000 ≤ f₂.illegalGainFen)) ∨
          f₂.priorCriminalOrTwoYearAdminPenalty = .established ∨
          f₂.otherSeriousPlot = .established := by
        rcases hSer1 with h | h | h | ⟨hi, hq⟩ | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rcases hEspNeg1 with ⟨hD1, hL1, _, _, hOE1⟩
      rw [hDeath] at hD1; rw [hLoss] at hL1; rw [hOthE] at hOE1
      by_cases hE2 :
          50_000 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
          5_000_000 ≤ f₂.illegalGainFen ∨
          (f₂.insiderDutyOrServiceSaleOrProvision = .established ∧
            (25_000 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
              2_500_000 ≤ f₂.illegalGainFen))
      · have hEsp2 : evaluateArt253_1General.expected f₂ = (.established, some .especiallySerious) := by
          apply (art253_1GeneralLadder_serious_and_especiallySerious_iff f₂).1.mpr
          refine ⟨hV1, hC1, ?_⟩
          rcases hE2 with h1 | h2 | h3
          · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr h2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        rw [hEsp2]; decide
      · have hInsNeg2 : f₂.insiderDutyOrServiceSaleOrProvision = .negated ∨
            ¬(25_000 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
              2_500_000 ≤ f₂.illegalGainFen) := by
          cases hIns2 : f₂.insiderDutyOrServiceSaleOrProvision with
          | negated => exact Or.inl rfl
          | established =>
            right
            intro hq
            exact hE2 (Or.inr (Or.inr ⟨hIns2, hq⟩))
          | undetermined => exact False.elim (hInsDet hIns2)
        have hNot50 : ¬(50_000 ≤ 100 * f₂.tierACount + 10 * f₂.tierBCount + f₂.tierCCount ∨
            5_000_000 ≤ f₂.illegalGainFen) := by
          intro hq
          rcases hq with h1 | h2
          · exact hE2 (Or.inl h1)
          · exact hE2 (Or.inr (Or.inl h2))
        have hSerEq2 : evaluateArt253_1General.expected f₂ = (.established, some .serious) := by
          apply (art253_1GeneralLadder_serious_and_especiallySerious_iff f₂).2.mpr
          exact ⟨hV1, hC1, hSer2, ⟨hD1, hL1, hNot50, hInsNeg2, hOE1⟩⟩
        rw [hSerEq2]; decide
    | especiallySerious =>
      have hEst1 : evaluateArt253_1General.expected f₁ = (.established, some .especiallySerious) := by
        unfold evaluateArt253_1General at hTier1 ⊢
        dsimp only at hTier1 ⊢
        split at hTier1
        · next hConv => split at hTier1 <;> simp_all
        · simp at hTier1
      rcases (art253_1GeneralLadder_serious_and_especiallySerious_iff f₁).1.mp hEst1 with
        ⟨hV1, hC1, hEsp1⟩
      rw [hV] at hV1; rw [hCond] at hC1
      rw [hDeath, hLoss, hIns, hOthE] at hEsp1
      have hEsp2 : evaluateArt253_1General.expected f₂ = (.established, some .especiallySerious) := by
        apply (art253_1GeneralLadder_serious_and_especiallySerious_iff f₂).1.mpr
        refine ⟨hV1, hC1, ?_⟩
        rcases hEsp1 with h | h | h | ⟨hi, hq⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      rw [hEsp2]; decide

theorem art253_1SentenceBand_insider_and_unit_dualPunishment_iff
    (tier : Art253_1SeverityTier) (insider unit : Bool) :
    (art253_1SentenceBand.expected tier insider unit).heavierWithinTier = insider ∧
    (art253_1SentenceBand.expected tier insider unit).unitDualFine = unit ∧
    art253_1SentenceBand.expected .serious false false =
      ⟨.upToThreeYearsOrDetention, .concurrentOrStandaloneFine, false, false⟩ ∧
    art253_1SentenceBand.expected .serious true true =
      ⟨.upToThreeYearsOrDetention, .concurrentOrStandaloneFine, true, true⟩ ∧
    art253_1SentenceBand.expected .especiallySerious false false =
      ⟨.threeToSevenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩ ∧
    art253_1SentenceBand.expected .especiallySerious true true =
      ⟨.threeToSevenYearsFixedTerm, .mandatoryConcurrentFine, true, true⟩ := by
  cases tier <;> simp [art253_1SentenceBand]

/-! ## 四、《法释〔2017〕10号》第6、8、9、10、12条：合法经营购买高门槛、涉网罪名分流、初犯退赃从宽与一至五倍罚金 -/

/-- 《法释〔2017〕10号》第6条第1、2款合法经营购买普通信息案情输入。 -/
@[legal_model] structure Art6BusinessPurchaseFacts where
  general : Art253_1GeneralFacts
  forLegitimateBusiness : FactStatus
  onlyPurchasedOrReceived : FactStatus
  resoldOrProvidedToOthers : FactStatus
  businessProfitFen : Nat

/-- 《法释〔2017〕10号》第6条第1、2款合法经营购买普通信息特殊入罪标准及转售回落第5条模型：
同时满足（1）为合法经营活动、（2）仅系非法购买或收受、（3）未向他人非法出售或提供（第6条第2款反面）、（4）仅涉及第5条第1款第3、4项以外的第三档普通信息（`tierACount == 0 ∧ tierBCount == 0`）时，
不适用5000条数量入罪，而以利用该信息获利5万元以上（`5,000,000` 分）、前科/二年内行政处罚或其他严重情节认定“情节严重”；
一旦将该信息非法出售或提供，或包含第一、二档敏感信息，或非为合法经营活动，则依第6条第2款及体系规则适用第5条通用标准。 -/
@[legal_model] def evaluateArt6BusinessPurchase :
    LegalModel (Art6BusinessPurchaseFacts → FactStatus × Option Art253_1SeverityTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 6, "1"⟩,
        "为合法经营活动而非法购买、收受本解释第五条第一款第三项、第四项规定以外的公民个人信息，具有下列情形之一的，应当认定为刑法第二百五十三条之一规定的“情节严重”：\n（一）利用非法购买、收受的公民个人信息获利五万元以上的；\n（二）曾因侵犯公民个人信息受过刑事处罚或者二年内受过行政处罚，又非法购买、收受公民个人信息的；\n（三）其他情节严重的情形。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 6, "2"⟩,
        "实施前款规定的行为，将购买、收受的公民个人信息非法出售或者提供的，定罪量刑标准适用本解释第五条的规定。"⟩,
        .relatedProvision, "第6条第2款规定将购买、收受的信息非法出售或者提供的回落适用第5条。"⟩,
       ⟨personalInfoSensitivityTiers.reading.source, .relatedProvision,
        "涉及第5条第1款第3、4项敏感信息或非为合法经营活动的适用第5条标准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "为合法经营活动仅购买或收受第三档普通个人信息且未对外出售提供的，入罪数额门槛提高至利用信息获利5万元（5,000,000分）；转售提供或含敏感信息的回落第5条。"
     scopeNote := "第6条第1款专门规范合法经营自用购买第三档普通信息的“情节严重”入罪门槛。"
     assumptions := ["经营获利金额以整数分（1元 = 100分）计量。"]
     externalFacts := ["是否用于合法经营活动、是否仅购买收受、是否对外出售提供、信息敏感度档位及利用信息获利分值。"] },
   fun f =>
     let prereq := f.general.violatesStateProvisions.and f.general.hasPersonalInfoConduct
     let tierCOnly := FactStatus.ofBool (decide (f.general.tierACount == 0 ∧ f.general.tierBCount == 0))
     let privilegedScope :=
       FactStatus.all [
         f.forLegitimateBusiness,
         f.onlyPurchasedOrReceived,
         f.resoldOrProvidedToOthers.not,
         tierCOnly]
     match privilegedScope with
     | .established =>
       let art6Serious :=
         anyStatus [
           FactStatus.ofBool (decide (5_000_000 ≤ f.businessProfitFen)),
           f.general.priorCriminalOrTwoYearAdminPenalty,
           f.general.otherSeriousPlot]
       let conv := prereq.and art6Serious
       if conv = .established then (.established, some .serious) else (conv, none)
     | .negated =>
       evaluateArt253_1General.expected f.general
     | .undetermined =>
       if prereq = .negated then (.negated, none) else (.undetermined, none)⟩

/-- 《法释〔2017〕10号》第8、9条界定的涉公民个人信息网络犯罪三类定罪罪名归属。 -/
@[legal_model, legal_non_action] inductive PersonalInfoCyberCharge where
  | art287_1IllegalNetworkUse
  | art253_1PersonalInfoInfringement
  | art286_1RefusalCyberSecurityDuty
  deriving DecidableEq, Repr

@[legal_model] def personalInfoCyberCharges :
    LegalModel (List PersonalInfoCyberCharge) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 8, "1"⟩,
        "设立用于实施非法获取、出售或者提供公民个人信息违法犯罪活动的网站、通讯群组，情节严重的，应当依照刑法第二百八十七条之一的规定，以非法利用信息网络罪定罪处罚；同时构成侵犯公民个人信息罪的，依照侵犯公民个人信息罪定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 9, "1"⟩,
        "网络服务提供者拒不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，致使用户的公民个人信息泄露，造成严重后果的，应当依照刑法第二百八十六条之一的规定，以拒不履行信息网络安全管理义务罪定罪处罚。"⟩,
        .relatedProvision, "第9条规定网络服务提供者经责令改正拒不改正致用户信息泄露严重后果的定拒不履行信息网络安全管理义务罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "涉个人信息网络关联行为分流为非法利用信息网络罪（第287条之一）、侵犯公民个人信息罪（第253条之一，竞合时优先适用）与拒不履行信息网络安全管理义务罪（第286条之一）。"
     scopeNote := "第286条之一第3款另设同时构成其他犯罪时依照处罚较重规定定罪处罚的一般竞合条款。" },
   [.art287_1IllegalNetworkUse,
    .art253_1PersonalInfoInfringement,
    .art286_1RefusalCyberSecurityDuty]⟩

@[legal_model] def personalInfoCyberChargeTerms :
    LegalModel.EnumerationMapping personalInfoCyberCharges :=
  { entries := [
      ("以非法利用信息网络罪定罪处罚", [.art287_1IllegalNetworkUse]),
      ("依照侵犯公民个人信息罪定罪处罚", [.art253_1PersonalInfoInfringement]),
      ("以拒不履行信息网络安全管理义务罪定罪处罚", [.art286_1RefusalCyberSecurityDuty])] }

/-- 《法释〔2017〕10号》第8、9条涉网行为罪名分流案情。 -/
@[legal_model] structure Art8And9CyberFacts where
  setupSiteOrGroupSerious : FactStatus
  alsoConstitutesArt253_1 : FactStatus
  isNetworkServiceProvider : FactStatus
  refusedAfterRegulatoryCorrectionOrder : FactStatus
  userPersonalInfoLeakSeriousConsequence : FactStatus

/-- 《法释〔2017〕10号》第8、9条涉个人信息网络犯罪定罪分流模型。 -/
@[legal_model] def evaluateArt8And9CyberRouting :
    LegalModel (Art8And9CyberFacts → FactStatus × Option PersonalInfoCyberCharge) :=
  ⟨{ source := personalInfoCyberCharges.reading.source
     supporting := [
       ⟨⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
          "2017-06-01", 9, "1"⟩,
        "网络服务提供者拒不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，致使用户的公民个人信息泄露，造成严重后果的，应当依照刑法第二百八十六条之一的规定，以拒不履行信息网络安全管理义务罪定罪处罚。"⟩,
        .relatedProvision, "《法释〔2017〕10号》第9条拒不履行信息网络安全管理义务罪要件。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "1"
        "利用信息网络实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金：\n（一）设立用于实施诈骗、传授犯罪方法、制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组的；\n（二）发布有关制作或者销售毒品、枪支、淫秽物品等违禁物品、管制物品或者其他违法犯罪信息的；\n（三）为实施诈骗等违法犯罪活动发布信息的。",
        .relatedProvision, "《刑法》第287条之一第1款第1项非法利用信息网络罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1"
        "网络服务提供者不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，有下列情形之一的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：\n（一）致使违法信息大量传播的；\n（二）致使用户信息泄露，造成严重后果的；\n（三）致使刑事案件证据灭失，情节严重的；\n（四）有其他严重情节的。",
        .relatedProvision, "《刑法》第286条之一第1款第2项拒不履行信息网络安全管理义务罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "设立涉个人信息违法犯罪网站或通讯群组情节严重的定第287条之一，若同时构成侵犯公民个人信息罪则定第253条之一；网络服务提供者经监管责令改正而拒不改正致用户信息泄露造成严重后果的定第286条之一。"
     scopeNote := "同时构成侵犯公民个人信息罪时优先适用第253条之一（最高刑七年重于第287条之一与第286条之一的三年）。"
     externalFacts := ["设立网站或通讯群组情节、是否同时构成第253条之一、网络服务提供者身份、监管部门责令改正及拒不改正事实、用户信息泄露严重后果。"] },
   fun f =>
     let art9 :=
       FactStatus.all [
         f.isNetworkServiceProvider,
         f.refusedAfterRegulatoryCorrectionOrder,
         f.userPersonalInfoLeakSeriousConsequence]
     if f.alsoConstitutesArt253_1 = .established then
       (.established, some .art253_1PersonalInfoInfringement)
     else if f.setupSiteOrGroupSerious = .established then
       match f.alsoConstitutesArt253_1 with
       | .negated => (.established, some .art287_1IllegalNetworkUse)
       | .undetermined => (.established, none)
       | .established => (.established, some .art253_1PersonalInfoInfringement)
     else if art9 = .established then
       match f.alsoConstitutesArt253_1 with
       | .negated => (.established, some .art286_1RefusalCyberSecurityDuty)
       | .undetermined => (.established, none)
       | .established => (.established, some .art253_1PersonalInfoInfringement)
     else
       (anyStatus [f.alsoConstitutesArt253_1, f.setupSiteOrGroupSerious, art9], none)⟩

/-- 《法释〔2017〕10号》第10条界定的两阶从宽处理结果。 -/
@[legal_model, legal_non_action] inductive Art10LeniencyDisposition where
  | nonProsecutionOrPenaltyExemption
  | mandatoryLenientPunishment
  deriving DecidableEq, Repr

@[legal_model] def art10LeniencyDispositions :
    LegalModel (List Art10LeniencyDisposition) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 10, "1"⟩,
        "实施侵犯公民个人信息犯罪，不属于“情节特别严重”，行为人系初犯，全部退赃，并确有悔罪表现的，可以认定为情节轻微，不起诉或者免予刑事处罚；确有必要判处刑罚的，应当从宽处罚。"⟩
     methods := [.literal]
     conclusion := "满足第10条四项前置条件时，分设认定情节轻微不起诉或免予刑事处罚、以及确有必要判处刑罚时应当从宽处罚两类处置。"
     scopeNote := "凡属“情节特别严重”的一律排除适用第10条。" },
   [.nonProsecutionOrPenaltyExemption, .mandatoryLenientPunishment]⟩

@[legal_model] def art10LeniencyDispositionTerms :
    LegalModel.EnumerationMapping art10LeniencyDispositions :=
  { entries := [
      ("不起诉或者免予刑事处罚", [.nonProsecutionOrPenaltyExemption]),
      ("应当从宽处罚", [.mandatoryLenientPunishment])] }

/-- 《法释〔2017〕10号》第10条初犯退赃从宽门禁输入。 -/
@[legal_model] structure Art10LeniencyFacts where
  constitutesArt253_1Crime : FactStatus
  isEspeciallySerious : FactStatus
  isFirstOffender : FactStatus
  fullRestitution : FactStatus
  genuineRepentance : FactStatus
  penaltyStrictlyNecessary : FactStatus

/-- 《法释〔2017〕10号》第10条初犯全部退赃从宽/免罚判定模型。 -/
@[legal_model] def evaluateArt10FirstOffenderLeniency :
    LegalModel (Art10LeniencyFacts → FactStatus × Option Art10LeniencyDisposition) :=
  ⟨{ source := art10LeniencyDispositions.reading.source
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "第253条之一第1款区分情节严重与情节特别严重两档，第10条仅适用于非情节特别严重情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成侵犯公民个人信息犯罪且不属于情节特别严重、同时满足初犯、全部退赃与确有悔罪表现四项条件的，按是否确有必要判处刑罚分流为不起诉/免予刑事处罚或应当从宽处罚。"
     scopeNote := "任一要件不成立即返回否定；是否确有必要判处刑罚未决时保持资格确证而具体处置暂空。"
     externalFacts := ["是否构成第253条之一犯罪、是否属情节特别严重、初犯情况、全部退赃情况、悔罪表现及判处刑罚必要性。"] },
   fun f =>
     let eligible :=
       FactStatus.all [
         f.constitutesArt253_1Crime,
         f.isEspeciallySerious.not,
         f.isFirstOffender,
         f.fullRestitution,
         f.genuineRepentance]
     if eligible = .established then
       match f.penaltyStrictlyNecessary with
       | .negated => (.established, some .nonProsecutionOrPenaltyExemption)
       | .established => (.established, some .mandatoryLenientPunishment)
       | .undetermined => (.established, none)
     else
       (eligible, none)⟩

/-- 《法释〔2017〕10号》第12条违法所得一倍以上五倍以下罚金区间计算模型（单位：分）。 -/
@[legal_model] def art12IllegalGainFineBand :
    LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2017_10" "最高人民法院、最高人民检察院关于办理侵犯公民个人信息刑事案件适用法律若干问题的解释",
        "2017-06-01", 12, "1"⟩,
        "对于侵犯公民个人信息犯罪，应当综合考虑犯罪的危害程度、犯罪的违法所得数额以及被告人的前科情况、认罪悔罪态度等，依法判处罚金。罚金数额一般在违法所得的一倍以上五倍以下。"⟩
     methods := [.literal]
     conclusion := "以违法所得为基准计算一般罚金幅度时，下限为违法所得的1倍，上限为违法所得的5倍。"
     scopeNote := "没有违法所得或违法所得难以查清的案件依第12条前句综合危害程度、前科及认罪悔罪态度依法裁量。"
     assumptions := ["违法所得与罚金数额均以整数分（Nat）计量。"] },
   fun illegalGainFen => (illegalGainFen, 5 * illegalGainFen)⟩

/-- 《法释〔2017〕10号》第12条罚金数额是否落入违法所得一倍以上五倍以下一般区间的核验谓词。 -/
@[legal_model] def fineWithinArt12IllegalGainBand :
    LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art12IllegalGainFineBand.reading.source
     supporting := [
       ⟨personalOrderCustodialTiers.reading.source, .relatedProvision,
        "《刑法》第253条之一第1款对两档犯罪分别规定并处或单处罚金、并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "判处罚金数额在违法所得一倍以上五倍以下（含本数）时符合第12条一般比例罚金区间。"
     scopeNote := "一倍以上五倍以下均包含端点本数。" },
   fun illegalGainFen fineFen =>
     let (lo, hi) := art12IllegalGainFineBand.expected illegalGainFen
     decide (lo ≤ fineFen ∧ fineFen ≤ hi)⟩

theorem art6LegitimateBusinessPurchase_iff_and_resale_fallback :
    let baseGen (a b c : Nat) : Art253_1GeneralFacts :=
      ⟨.established, .established, .negated, a, b, c, 0,
       .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    let mkBiz (biz purch resold : FactStatus) (a b c profitFen : Nat) : Art6BusinessPurchaseFacts :=
      ⟨baseGen a b c, biz, purch, resold, profitFen⟩
    -- 1. 合法经营仅购买第三档普通信息10000条（远超第5条5000条），获利49,999.99元（差1分未达5万元）→ 不构成情节严重
    evaluateArt6BusinessPurchase.expected
      (mkBiz .established .established .negated 0 0 10_000 4_999_999) = (.negated, none) ∧
    -- 2. 合法经营仅购买第三档普通信息，获利达50,000.00元（5,000,000分）→ 构成情节严重
    evaluateArt6BusinessPurchase.expected
      (mkBiz .established .established .negated 0 0 10_000 5_000_000) = (.established, some .serious) ∧
    -- 3. 第6条第2款：将购买的5000条普通信息对外出售提供（即使经营获利为0）→ 回落适用第5条构成情节严重
    evaluateArt6BusinessPurchase.expected
      (mkBiz .established .established .established 0 0 5_000 0) = (.established, some .serious) ∧
    -- 4. 掺入第5条第1款第3项（1条）或第4项（1条）敏感信息，且普通信息达5000条（获利为0）→ 排除第6条特惠，回落第5条构成情节严重
    evaluateArt6BusinessPurchase.expected
      (mkBiz .established .established .negated 1 0 5_000 0) = (.established, some .serious) ∧
    evaluateArt6BusinessPurchase.expected
      (mkBiz .established .established .negated 0 1 5_000 0) = (.established, some .serious) ∧
    -- 5. 非为合法经营活动购买5000条普通信息（获利为0）→ 回落第5条构成情节严重
    evaluateArt6BusinessPurchase.expected
      (mkBiz .negated .established .negated 0 0 5_000 0) = (.established, some .serious) := by
  dsimp only
  decide

theorem art8And9_cyberCrimeRouting_iff (f : Art8And9CyberFacts) :
    (evaluateArt8And9CyberRouting.expected f =
        (.established, some .art253_1PersonalInfoInfringement) ↔
      f.alsoConstitutesArt253_1 = .established) ∧
    (evaluateArt8And9CyberRouting.expected f =
        (.established, some .art287_1IllegalNetworkUse) ↔
      f.alsoConstitutesArt253_1 = .negated ∧
      f.setupSiteOrGroupSerious = .established) ∧
    (evaluateArt8And9CyberRouting.expected f =
        (.established, some .art286_1RefusalCyberSecurityDuty) ↔
      f.alsoConstitutesArt253_1 = .negated ∧
      f.setupSiteOrGroupSerious ≠ .established ∧
      f.isNetworkServiceProvider = .established ∧
      f.refusedAfterRegulatoryCorrectionOrder = .established ∧
      f.userPersonalInfoLeakSeriousConsequence = .established) := by
  rcases f with ⟨s, a253, isp, ref, leak⟩
  cases a253 <;> cases s <;> cases isp <;> cases ref <;> cases leak <;> decide

theorem art10FirstOffenderRestitution_gate_iff_and_espSerious_bar
    (f : Art10LeniencyFacts) :
    (evaluateArt10FirstOffenderLeniency.expected f =
        (.established, some .nonProsecutionOrPenaltyExemption) ↔
      f.constitutesArt253_1Crime = .established ∧
      f.isEspeciallySerious = .negated ∧
      f.isFirstOffender = .established ∧
      f.fullRestitution = .established ∧
      f.genuineRepentance = .established ∧
      f.penaltyStrictlyNecessary = .negated) ∧
    (evaluateArt10FirstOffenderLeniency.expected f =
        (.established, some .mandatoryLenientPunishment) ↔
      f.constitutesArt253_1Crime = .established ∧
      f.isEspeciallySerious = .negated ∧
      f.isFirstOffender = .established ∧
      f.fullRestitution = .established ∧
      f.genuineRepentance = .established ∧
      f.penaltyStrictlyNecessary = .established) ∧
    -- 凡属“情节特别严重”（isEspeciallySerious = .established），即使系初犯、全部退赃且确有悔罪表现，亦严格阻断第10条适用
    evaluateArt10FirstOffenderLeniency.expected
      { f with isEspeciallySerious := .established } = (.negated, none) := by
  rcases f with ⟨c, e, fi, r, g, n⟩
  cases c <;> cases e <;> cases fi <;> cases r <;> cases g <;> cases n <;> decide

theorem art12IllegalGainFineBand_iff_and_fen_boundaries (gainFen fineFen : Nat) :
    (fineWithinArt12IllegalGainBand.expected gainFen fineFen = true ↔
      gainFen ≤ fineFen ∧ fineFen ≤ 5 * gainFen) ∧
    art12IllegalGainFineBand.expected 500_000 = (500_000, 2_500_000) ∧
    fineWithinArt12IllegalGainBand.expected 500_000 499_999 = false ∧
    fineWithinArt12IllegalGainBand.expected 500_000 500_000 = true ∧
    fineWithinArt12IllegalGainBand.expected 500_000 2_500_000 = true ∧
    fineWithinArt12IllegalGainBand.expected 500_000 2_500_001 = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  dsimp only [fineWithinArt12IllegalGainBand, art12IllegalGainFineBand]
  exact decide_eq_true_iff

/-! ## 五、第333条与第234条：卖血犯罪致伤转化与反隐藏罚则倒挂全套证明（Issue #448 第1项） -/

/-- 《刑法》第333条第1款规定的两类涉血液违法犯罪实行行为。 -/
@[legal_model, legal_non_action] inductive Art333BloodConduct where
  | illegalOrganizingBloodSale
  | violentOrThreatForcedBloodSale
  deriving DecidableEq, Repr

@[legal_model] def art333BloodConducts :
    LegalModel (List Art333BloodConduct) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 333 "1"
        "非法组织他人出卖血液的，处五年以下有期徒刑，并处罚金；以暴力、威胁方法强迫他人出卖血液的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "第333条第1款区分非法组织他人出卖血液与以暴力、威胁方法强迫他人出卖血液两类实行行为。"
     scopeNote := "两类行为在未致伤时分别对应五年以下与五年以上十年以下两档有期徒刑，且均必并处罚金。" },
   [.illegalOrganizingBloodSale, .violentOrThreatForcedBloodSale]⟩

@[legal_model] def art333BloodConductTerms :
    LegalModel.EnumerationMapping art333BloodConducts :=
  { entries := [
      ("非法组织他人出卖血液", [.illegalOrganizingBloodSale]),
      ("以暴力、威胁方法强迫他人出卖血液", [.violentOrThreatForcedBloodSale])] }

/-- 《刑法》第234条第1、2款故意伤害罪的三档人身伤害结果阶梯。 -/
@[legal_model, legal_non_action] inductive Art234InjuryOutcome where
  | minorInjury
  | ordinarySeriousInjury
  | deathOrExtremeCrueltySevereDisability
  deriving DecidableEq, Repr

@[legal_model] def art234InjuryOutcomes :
    LegalModel (List Art234InjuryOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "2"
        "犯前款罪，致人重伤的，处三年以上十年以下有期徒刑；致人死亡或者以特别残忍手段致人重伤造成严重残疾的，处十年以上有期徒刑、无期徒刑或者死刑。本法另有规定的，依照规定。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "1"
        "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。",
        .relatedProvision, "第234条第1款对应未达重伤的故意伤害（轻伤）基础档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第234条故意伤害罪按伤害后果划分为一般故意伤害（轻伤）、致人重伤、致人死亡或特别残忍手段致人重伤造成严重残疾三档。"
     scopeNote := "轻微伤不构成第234条犯罪；本枚举仅覆盖达到刑事伤害入罪标准的三档伤害结果。" },
   [.minorInjury, .ordinarySeriousInjury, .deathOrExtremeCrueltySevereDisability]⟩

@[legal_model] def art234InjuryOutcomeTerms :
    LegalModel.EnumerationMapping art234InjuryOutcomes :=
  { entries := [
      ("故意伤害他人身体的", [.minorInjury]),
      ("致人重伤的", [.ordinarySeriousInjury]),
      ("特别残忍手段", [.deathOrExtremeCrueltySevereDisability])] }

/-- 第333条与第234条衔接涉及的三类定罪罪名归属。 -/
@[legal_model, legal_non_action] inductive BloodOffenceConvictionCharge where
  | art333OrganizingBloodSale
  | art333ForcedBloodSale
  | art234IntentionalInjury
  deriving DecidableEq, Repr

@[legal_model] def bloodOffenceConvictionCharges :
    LegalModel (List BloodOffenceConvictionCharge) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 333 "2"
        "有前款行为，对他人造成伤害的，依照本法第二百三十四条的规定定罪处罚。"
     supporting := [
       ⟨art333BloodConducts.reading.source, .relatedProvision,
        "第333条第1款规定非法组织卖血罪与强迫卖血罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "涉卖血犯罪在定罪归属上涵盖第333条第1款非法组织卖血罪、强迫卖血罪及第333条第2款转致的第234条故意伤害罪。"
     scopeNote := "致人死亡若超出伤害故意范畴另涉第232条故意杀人罪的，不属第333条第2款“造成伤害”字面范围。" },
   [.art333OrganizingBloodSale, .art333ForcedBloodSale, .art234IntentionalInjury]⟩

@[legal_model] def bloodOffenceConvictionChargeTerms :
    LegalModel.EnumerationMapping bloodOffenceConvictionCharges :=
  { entries := [
      ("非法组织他人出卖血液的", [.art333OrganizingBloodSale]),
      ("强迫他人出卖血液的", [.art333ForcedBloodSale]),
      ("依照本法第二百三十四条", [.art234IntentionalInjury])] }

/-- 《刑法》第234条第1、2款三档伤害结果对应的法定刑配置（均无罚金刑）。 -/
@[legal_model] def art234SentenceForOutcome :
    LegalModel (Art234InjuryOutcome → PersonalOrderSentenceBand) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 234 "1"
        "故意伤害他人身体的，处三年以下有期徒刑、拘役或者管制。"
     supporting := [
       ⟨art234InjuryOutcomes.reading.source, .relatedProvision,
        "第234条第2款规定重伤处三至十年有期徒刑，致死或特别残忍手段致重伤严重残疾处十年以上有期徒刑、无期徒刑或死刑。"⟩]
     methods := [.literal]
     conclusion := "第234条对轻伤、普通重伤、致死或特别残忍重伤严重残疾分别配置三年以下（或拘役、管制）、三至十年有期徒刑、十年以上有期徒刑/无期徒刑/死刑，三档均不设罚金刑。"
     scopeNote := "“本法另有规定的，依照规定”系指其他分则条文对故意伤害另有专门处断规定的情形。" },
   fun
   | .minorInjury =>
     ⟨.upToThreeYearsDetentionOrSurveillance, .noFine, false, false⟩
   | .ordinarySeriousInjury =>
     ⟨.threeToTenYearsFixedTerm, .noFine, false, false⟩
   | .deathOrExtremeCrueltySevereDisability =>
     ⟨.tenYearsOrMoreLifeOrDeath, .noFine, false, false⟩⟩

/-- 《刑法》第333条第1款未造成伤害时的基础法定刑配置（两档均必并处罚金）。 -/
@[legal_model] def art333Para1BaseSentence :
    LegalModel (Art333BloodConduct → PersonalOrderSentenceBand) :=
  ⟨{ source := art333BloodConducts.reading.source
     methods := [.literal]
     conclusion := "非法组织他人出卖血液处五年以下有期徒刑并处罚金（0..60个月）；以暴力、威胁方法强迫他人出卖血液处五年以上十年以下有期徒刑并处罚金（60..120个月）。"
     scopeNote := "仅表征未触发第333条第2款转化时的第1款本罪法定刑。" },
   fun
   | .illegalOrganizingBloodSale =>
     ⟨.upToFiveYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩
   | .violentOrThreatForcedBloodSale =>
     ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩⟩

/-- 比较目标自由刑档位的法定最高刑上限是否严格重于基准档位（`none` 代表可至无期/死刑，严格重于任何有期上限 `some hi`）。 -/
@[legal_model] def custodialTierStrictlyHeavierCeiling :
    LegalModel (PersonalOrderCustodialTier → PersonalOrderCustodialTier → Bool) :=
  ⟨{ source := bloodOffenceConvictionCharges.reading.source
     supporting := [
       ⟨art333BloodConducts.reading.source, .relatedProvision,
        "第333条第1款组织卖血上限60个月、强迫卖血上限120个月。"⟩,
       ⟨art234InjuryOutcomes.reading.source, .relatedProvision,
        "第234条轻伤上限36个月、普通重伤上限120个月、致死或特别残忍严重残疾可至无期徒刑或死刑。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "当且仅当转致目标档位允许无期/死刑而原档位为有期，或两档均为有期且目标档位法定最高月数严格大于原档位时，目标档位具有更高法定刑上限。"
     scopeNote := "在法定最高月数相等（如强迫卖血60..120个月与普通重伤36..120个月同为120个月）时，第333条第1款起刑点更高（60 > 36）且必并处罚金，故第234条并不更重。" },
   fun baseTier targetTier =>
     match (personalOrderMonthBounds.expected baseTier).2,
           (personalOrderMonthBounds.expected targetTier).2 with
     | none, _ => false
     | some _, none => true
     | some hiBase, some hiTarget => decide (hiBase < hiTarget)⟩

/-- 第333条涉卖血及致伤案情输入。 -/
@[legal_model] structure Art333Facts where
  conduct : Option Art333BloodConduct
  conductEstablished : FactStatus
  causedInjury : FactStatus
  injuryOutcome : Option Art234InjuryOutcome
  deriving DecidableEq, Repr

/-- 候选读法一（字面全量转致）：严格按第333条第2款“有前款行为，对他人造成伤害的，依照本法第二百三十四条的规定定罪处罚”字面文义，
只要 `causedInjury = .established`，即一律转按第234条对应伤情档位定故意伤害罪并适用第234条法定刑（排除保留第333条罪名与法定刑）。 -/
@[legal_model] def art333LiteralRedirectEvaluation :
    LegalModel (Art333Facts → Option (BloodOffenceConvictionCharge × PersonalOrderSentenceBand)) :=
  ⟨{ source := bloodOffenceConvictionCharges.reading.source
     supporting := [
       ⟨art333BloodConducts.reading.source, .relatedProvision,
        "第333条第1款规定组织卖血与强迫卖血的基础罪名与法定刑。"⟩,
       ⟨art234SentenceForOutcome.reading.source, .relatedProvision,
        "转致适用的第234条第1款故意伤害（轻伤）法定刑。"⟩,
       ⟨art234InjuryOutcomes.reading.source, .relatedProvision,
        "转致适用的第234条第2款重伤及致死/特别残忍严重残疾法定刑。"⟩]
     methods := [.literal]
     conclusion := "字面读法下，未造成伤害时按第333条第1款定罪处罚；一旦造成刑事伤害（含轻伤与普通重伤），即整体转按第234条定故意伤害罪并适用第234条无罚金刑档。"
     scopeNote := "实行行为未确证、是否致伤未决或已致伤但具体伤情档位缺失时返回 none（fail-closed）。"
     externalFacts := ["组织或强迫卖血实行行为、是否对他人造成刑事伤害及具体损伤程度鉴定结论。"] },
   fun f =>
     if f.conductEstablished = .established then
       match f.conduct, f.causedInjury with
       | some c, .negated =>
         let charge := match c with
           | .illegalOrganizingBloodSale => .art333OrganizingBloodSale
           | .violentOrThreatForcedBloodSale => .art333ForcedBloodSale
         some (charge, art333Para1BaseSentence.expected c)
       | some _, .established =>
         match f.injuryOutcome with
         | some inj => some (.art234IntentionalInjury, art234SentenceForOutcome.expected inj)
         | none => none
       | _, _ => none
     else
       none⟩

/-- “依照处罚较重的规定”保底解释/修法补丁下的处断结果：包含罪名、法定刑幅度及是否保留第333条第1款重刑下限与罚金。 -/
@[legal_model] structure Art333PatchedOutcome where
  charge : BloodOffenceConvictionCharge
  band : PersonalOrderSentenceBand
  retainedArt333Base : Bool
  deriving DecidableEq, Repr

/-- 候选读法二（从一重保底解释 / 修法补丁）：仅当第234条对应伤情档位的法定最高刑严格重于第333条第1款本罪档位时方转化为第234条故意伤害罪；
若致伤对应的第234条档位轻于或低于第333条第1款（如强迫卖血致轻伤 `0..36 < 60..120`、强迫卖血致普通重伤 `36..120` 下限低于 `60..120` 且无罚金、组织卖血致轻伤 `0..36 < 0..60`），
则保留第333条第1款罪名、自由刑下限及必并罚金。 -/
@[legal_model] def art333HeavierPenaltyPatchEvaluation :
    LegalModel (Art333Facts → Option Art333PatchedOutcome) :=
  ⟨{ source := bloodOffenceConvictionCharges.reading.source
     supporting := [
       ⟨art333BloodConducts.reading.source, .relatedProvision,
        "第333条第1款本罪法定刑作为不发生逆向减刑的保底基线。"⟩,
       ⟨art234SentenceForOutcome.reading.source, .relatedProvision,
        "第234条第1款轻伤三年以下无罚金低于第333条第1款两档。"⟩,
       ⟨art234InjuryOutcomes.reading.source, .relatedProvision,
        "第234条第2款重伤（对组织卖血）及致死/特别残忍严重残疾（对组织与强迫卖血）法定上限更高。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "按罪责刑相适应原则与“依照处罚较重的规定”体系限缩/修法补丁，仅在第234条法定最高刑严格重于第333条第1款时转按第234条升格处罚，否则保留第333条第1款重刑区间与必并罚金。"
     scopeNote := "此读法突破了第333条第2款无条件“依照本法第二百三十四条的规定定罪处罚”的字面表述，作为待法学与立法复核的竞争解释/补丁模型。" },
   fun f =>
     if f.conductEstablished = .established then
       match f.conduct, f.causedInjury with
       | some c, .negated =>
         let baseCharge := match c with
           | .illegalOrganizingBloodSale => .art333OrganizingBloodSale
           | .violentOrThreatForcedBloodSale => .art333ForcedBloodSale
         some ⟨baseCharge, art333Para1BaseSentence.expected c, true⟩
       | some c, .established =>
         match f.injuryOutcome with
         | some inj =>
           let baseBand := art333Para1BaseSentence.expected c
           let injBand := art234SentenceForOutcome.expected inj
           if custodialTierStrictlyHeavierCeiling.expected baseBand.custodial injBand.custodial then
             some ⟨.art234IntentionalInjury, injBand, false⟩
           else
             let baseCharge := match c with
               | .illegalOrganizingBloodSale => .art333OrganizingBloodSale
               | .violentOrThreatForcedBloodSale => .art333ForcedBloodSale
             some ⟨baseCharge, baseBand, true⟩
         | none => none
       | _, _ => none
     else
       none⟩

/-- 将第333条第2款“致伤后法定最低刑是否不低于第333条第1款未致伤基准下限”的两种竞争读法登记为 `Interpretation.Candidate`：
`false` 为字面全量转致第234条读法，`true` 为从一重保底解释/修法补丁读法，状态均标为 `.unverified` 供 Issue #448 第1项复核。 -/
@[legal_model] def art333ConversionCandidate :
    LegalModel (Bool → Interpretation.Candidate Art333Facts) :=
  ⟨{ source := bloodOffenceConvictionCharges.reading.source
     supporting := [
       ⟨art333BloodConducts.reading.source, .relatedProvision,
        "第333条第1款强迫卖血法定最低刑为60个月有期徒刑并处罚金。"⟩,
       ⟨art234SentenceForOutcome.reading.source, .relatedProvision,
        "第234条第1款轻伤档法定最高刑仅36个月且无罚金。"⟩,
       ⟨art234InjuryOutcomes.reading.source, .relatedProvision,
        "第234条第2款普通重伤档法定最低刑为36个月且无罚金。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "在强迫他人卖血致轻伤或普通重伤的已查明案件上，字面全量转致读法导致法定最低刑跌破第333条第1款60个月下限，而从一重保底读法维持不低于第1款的法定最低刑，二者产生严格真值分歧。"
     scopeNote := "适用域限定为第333条第1款行为已确证且致伤状态与伤情档位均已查明的案件。" },
   fun heavierPatch => {
     id := if heavierPatch then "art333.para2.heavier_penalty_floor" else "art333.para2.literal_total_redirect"
     provisionId := "cn_08_001#art333.2"
     methods := if heavierPatch then [.systematic, .purposive] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国刑法第三百三十三条第二款"
       effectiveDate := some 20240301
       scopeNote := "非法组织卖血、强迫卖血对他人造成伤害转致故意伤害罪的量刑衔接" }
     status := .unverified
     applies := fun f =>
       f.conduct.isSome = true ∧
       f.conductEstablished = .established ∧
       f.causedInjury ≠ .undetermined ∧
       (f.causedInjury = .established → f.injuryOutcome.isSome = true)
     holds := fun f =>
       match f.conduct with
       | some c =>
         let baseFloor := (personalOrderMonthBounds.expected (art333Para1BaseSentence.expected c).custodial).1
         if heavierPatch then
           ∃ out, art333HeavierPenaltyPatchEvaluation.expected f = some out ∧
             baseFloor ≤ (personalOrderMonthBounds.expected out.band.custodial).1
         else
           ∃ out, art333LiteralRedirectEvaluation.expected f = some out ∧
             baseFloor ≤ (personalOrderMonthBounds.expected out.2.custodial).1
       | none => False }⟩

@[legal_auxiliary "自由刑上限序值（有期上限按月计，允许无期/死刑记为 1000 以表征严格高于一切有期上限）"]
private def custodialCeilingOrder : Option Nat → Nat
  | some hi => hi
  | none => 1000

theorem art234InjuryLadder_iff_and_noFine (inj : Art234InjuryOutcome) :
    (art234SentenceForOutcome.expected inj).fineMode = .noFine ∧
    art234SentenceForOutcome.expected .minorInjury =
      ⟨.upToThreeYearsDetentionOrSurveillance, .noFine, false, false⟩ ∧
    art234SentenceForOutcome.expected .ordinarySeriousInjury =
      ⟨.threeToTenYearsFixedTerm, .noFine, false, false⟩ ∧
    art234SentenceForOutcome.expected .deathOrExtremeCrueltySevereDisability =
      ⟨.tenYearsOrMoreLifeOrDeath, .noFine, false, false⟩ ∧
    custodialTierStrictlyHeavierCeiling.expected
      .tenYearsOrMoreLifeOrDeath .fiveToTenYearsFixedTerm = false ∧
    custodialTierStrictlyHeavierCeiling.expected
      .fiveToTenYearsFixedTerm .tenYearsOrMoreLifeOrDeath = true := by
  cases inj <;> decide

theorem art333Para1_organizing_vs_forced_iff :
    art333Para1BaseSentence.expected .illegalOrganizingBloodSale =
      ⟨.upToFiveYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩ ∧
    art333Para1BaseSentence.expected .violentOrThreatForcedBloodSale =
      ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩ ∧
    personalOrderMonthBounds.expected
      (art333Para1BaseSentence.expected .illegalOrganizingBloodSale).custodial = (0, some 60) ∧
    personalOrderMonthBounds.expected
      (art333Para1BaseSentence.expected .violentOrThreatForcedBloodSale).custodial = (60, some 120) := by
  decide

theorem art333LiteralRedirect_iff (f : Art333Facts)
    (out : BloodOffenceConvictionCharge × PersonalOrderSentenceBand) :
    art333LiteralRedirectEvaluation.expected f = some out ↔
      f.conductEstablished = .established ∧
      ((f.causedInjury = .negated ∧
        ((f.conduct = some .illegalOrganizingBloodSale ∧
          out = (.art333OrganizingBloodSale,
                 ⟨.upToFiveYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩)) ∨
         (f.conduct = some .violentOrThreatForcedBloodSale ∧
          out = (.art333ForcedBloodSale,
                 ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩)))) ∨
       (f.causedInjury = .established ∧
        f.conduct.isSome = true ∧
        ∃ inj, f.injuryOutcome = some inj ∧
          out = (.art234IntentionalInjury, art234SentenceForOutcome.expected inj))) := by
  rcases f with ⟨cond, est, injFlag, injOut⟩
  cases est with
  | negated => simp [art333LiteralRedirectEvaluation]
  | undetermined => simp [art333LiteralRedirectEvaluation]
  | established =>
    cases cond with
    | none => simp [art333LiteralRedirectEvaluation]
    | some c =>
      cases injFlag with
      | undetermined => simp [art333LiteralRedirectEvaluation]
      | negated =>
        cases c <;> (simp [art333LiteralRedirectEvaluation, art333Para1BaseSentence]; exact eq_comm)
      | established =>
        cases injOut with
        | none => simp [art333LiteralRedirectEvaluation]
        | some inj =>
          cases c <;> (simp [art333LiteralRedirectEvaluation]; exact eq_comm)

/-- 反隐藏核心定理一（Issue #448 第1项——强迫卖血致轻伤区间完全断层倒挂）：
同一暴力、威胁强迫他人卖血行为：
1. 未造成任何伤害时，定强迫卖血罪，自由刑整月区间为 `[60, 120]`，且必并处罚金；
2. 造成他人轻伤时，按第333条第2款字面转致第234条第1款定故意伤害罪，自由刑整月区间骤降至 `[0, 36]`，且罚金刑归零（`.noFine`）；
3. 法定最高刑骤降 `84` 个月（`120 - 36 = 84`），法定最低刑骤降 `60` 个月（`60 - 0 = 60`），且未致伤自由刑区间 `[60, 120]` 与致轻伤自由刑区间 `[0, 36]` 完全不相交（无任何共同合法月数 `m`）。 -/
theorem noHiding_art333ForcedBlood_minorInjury_disjoint_inversion :
    let uninjuredForced : Art333Facts :=
      ⟨some .violentOrThreatForcedBloodSale, .established, .negated, none⟩
    let minorInjuredForced : Art333Facts :=
      ⟨some .violentOrThreatForcedBloodSale, .established, .established, some .minorInjury⟩
    art333LiteralRedirectEvaluation.expected uninjuredForced =
      some (.art333ForcedBloodSale,
            ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩) ∧
    art333LiteralRedirectEvaluation.expected minorInjuredForced =
      some (.art234IntentionalInjury,
            ⟨.upToThreeYearsDetentionOrSurveillance, .noFine, false, false⟩) ∧
    personalOrderMonthBounds.expected .fiveToTenYearsFixedTerm = (60, some 120) ∧
    personalOrderMonthBounds.expected .upToThreeYearsDetentionOrSurveillance = (0, some 36) ∧
    120 - 36 = 84 ∧
    60 - 0 = 60 ∧
    (∀ m : Nat,
      ¬(personalOrderMonthsWithinTier.expected .upToThreeYearsDetentionOrSurveillance m = true ∧
        personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm m = true)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro m ⟨hMinor, hForced⟩
  rw [personalOrderMonthsWithinTier_iff] at hMinor hForced
  dsimp only [personalOrderMonthBounds] at hMinor hForced
  omega

/-- 反隐藏核心定理二（Issue #448 第1项延伸——强迫卖血致普通重伤起刑点下移与组织卖血致轻伤上限倒挂）：
1. 即使强迫卖血造成他人普通重伤（`ordinarySeriousInjury`），字面转致第234条第2款前段 `[36, 120]` 个月仍使法定最低刑由 `60` 个月降至 `36` 个月（下降 `24` 个月，如判处 `36` 个月在致重伤时合法、在未致伤时反而低于法定下限违法），并免去了必并罚金；
2. 非法组织卖血未致伤时上限为 `60` 个月并处罚金，致轻伤时字面转致第234条第1款亦使法定最高刑由 `60` 个月降至 `36` 个月并免去必并罚金。 -/
theorem noHiding_art333ForcedBlood_ordinarySeriousInjury_floor_and_fine_inversion :
    let seriousInjuredForced : Art333Facts :=
      ⟨some .violentOrThreatForcedBloodSale, .established, .established,
       some .ordinarySeriousInjury⟩
    let uninjuredOrg : Art333Facts :=
      ⟨some .illegalOrganizingBloodSale, .established, .negated, none⟩
    let minorInjuredOrg : Art333Facts :=
      ⟨some .illegalOrganizingBloodSale, .established, .established, some .minorInjury⟩
    art333LiteralRedirectEvaluation.expected seriousInjuredForced =
      some (.art234IntentionalInjury,
            ⟨.threeToTenYearsFixedTerm, .noFine, false, false⟩) ∧
    personalOrderMonthBounds.expected .threeToTenYearsFixedTerm = (36, some 120) ∧
    60 - 36 = 24 ∧
    personalOrderMonthsWithinTier.expected .threeToTenYearsFixedTerm 36 = true ∧
    personalOrderMonthsWithinTier.expected .fiveToTenYearsFixedTerm 36 = false ∧
    art333LiteralRedirectEvaluation.expected uninjuredOrg =
      some (.art333OrganizingBloodSale,
            ⟨.upToFiveYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩) ∧
    art333LiteralRedirectEvaluation.expected minorInjuredOrg =
      some (.art234IntentionalInjury,
            ⟨.upToThreeYearsDetentionOrSurveillance, .noFine, false, false⟩) := by
  decide

theorem art333HeavierPenaltyPatch_iff (f : Art333Facts) (out : Art333PatchedOutcome) :
    art333HeavierPenaltyPatchEvaluation.expected f = some out ↔
      f.conductEstablished = .established ∧
      ((f.conduct = some .illegalOrganizingBloodSale ∧
        (((f.causedInjury = .negated ∨
           (f.causedInjury = .established ∧ f.injuryOutcome = some .minorInjury)) ∧
          out = ⟨.art333OrganizingBloodSale,
                 ⟨.upToFiveYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩, true⟩) ∨
         (f.causedInjury = .established ∧
          f.injuryOutcome = some .ordinarySeriousInjury ∧
          out = ⟨.art234IntentionalInjury,
                 ⟨.threeToTenYearsFixedTerm, .noFine, false, false⟩, false⟩) ∨
         (f.causedInjury = .established ∧
          f.injuryOutcome = some .deathOrExtremeCrueltySevereDisability ∧
          out = ⟨.art234IntentionalInjury,
                 ⟨.tenYearsOrMoreLifeOrDeath, .noFine, false, false⟩, false⟩))) ∨
       (f.conduct = some .violentOrThreatForcedBloodSale ∧
        (((f.causedInjury = .negated ∨
           (f.causedInjury = .established ∧
            (f.injuryOutcome = some .minorInjury ∨
             f.injuryOutcome = some .ordinarySeriousInjury))) ∧
          out = ⟨.art333ForcedBloodSale,
                 ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩, true⟩) ∨
         (f.causedInjury = .established ∧
          f.injuryOutcome = some .deathOrExtremeCrueltySevereDisability ∧
          out = ⟨.art234IntentionalInjury,
                 ⟨.tenYearsOrMoreLifeOrDeath, .noFine, false, false⟩, false⟩)))) := by
  rcases f with ⟨cond, est, injFlag, injOut⟩
  cases est with
  | negated => simp [art333HeavierPenaltyPatchEvaluation]
  | undetermined => simp [art333HeavierPenaltyPatchEvaluation]
  | established =>
    cases cond with
    | none => simp [art333HeavierPenaltyPatchEvaluation]
    | some c =>
      cases injFlag with
      | undetermined => simp [art333HeavierPenaltyPatchEvaluation]
      | negated =>
        cases c <;> (simp [art333HeavierPenaltyPatchEvaluation, art333Para1BaseSentence]; exact eq_comm)
      | established =>
        cases injOut with
        | none => simp [art333HeavierPenaltyPatchEvaluation]
        | some inj =>
          cases c <;> cases inj <;>
            (simp [art333HeavierPenaltyPatchEvaluation, art333Para1BaseSentence,
              art234SentenceForOutcome, custodialTierStrictlyHeavierCeiling,
              personalOrderMonthBounds]; exact eq_comm)

/-- 补丁单调性完全恢复定理：在 `art333HeavierPenaltyPatchEvaluation`（从一重保底解释/修法补丁）下，
对组织卖血与强迫卖血两类行为，沿“未致伤 → 轻伤 → 普通重伤 → 致死或特别残忍重伤严重残疾”四级危害递进：
1. 法定自由刑下限整月数全程单调不减；
2. 法定自由刑上限序值全程单调不减；
3. 同一危害等级下强迫卖血的法定最低刑与最高刑始终不低于组织卖血；
4. 在未致伤与致死/特别残忍严重残疾两端，补丁读法与字面读法给出完全一致的罪名与法定刑。 -/
theorem art333HeavierPenaltyPatch_restores_full_monotonicity (c : Art333BloodConduct) :
    let stages : List Art333Facts := [
      ⟨some c, .established, .negated, none⟩,
      ⟨some c, .established, .established, some .minorInjury⟩,
      ⟨some c, .established, .established, some .ordinarySeriousInjury⟩,
      ⟨some c, .established, .established, some .deathOrExtremeCrueltySevereDisability⟩]
    let floors := stages.filterMap fun s =>
      (art333HeavierPenaltyPatchEvaluation.expected s).map fun o =>
        (personalOrderMonthBounds.expected o.band.custodial).1
    let ceilings := stages.filterMap fun s =>
      (art333HeavierPenaltyPatchEvaluation.expected s).map fun o =>
        custodialCeilingOrder (personalOrderMonthBounds.expected o.band.custodial).2
    floors.Pairwise (· ≤ ·) ∧
    ceilings.Pairwise (· ≤ ·) ∧
    (art333HeavierPenaltyPatchEvaluation.expected
        ⟨some c, .established, .negated, none⟩).map (fun o => (o.charge, o.band)) =
      art333LiteralRedirectEvaluation.expected ⟨some c, .established, .negated, none⟩ ∧
    (art333HeavierPenaltyPatchEvaluation.expected
        ⟨some c, .established, .established,
         some .deathOrExtremeCrueltySevereDisability⟩).map (fun o => (o.charge, o.band)) =
      art333LiteralRedirectEvaluation.expected
        ⟨some c, .established, .established,
         some .deathOrExtremeCrueltySevereDisability⟩ := by
  cases c <;> decide

theorem art333_candidates_disagree :
    (art333ConversionCandidate.expected false).methods = [.literal] ∧
    (art333ConversionCandidate.expected true).methods = [.systematic, .purposive] ∧
    (art333ConversionCandidate.expected false).basis.activeOn 20240300 = false ∧
    (art333ConversionCandidate.expected false).basis.activeOn 20240301 = true ∧
    (art333ConversionCandidate.expected true).basis.activeOn 20240300 = false ∧
    (art333ConversionCandidate.expected true).basis.activeOn 20240301 = true ∧
    (∀ b : Bool, ∀ f : Art333Facts,
      (art333ConversionCandidate.expected b).applies f ↔
        f.conduct.isSome = true ∧
        f.conductEstablished = .established ∧
        f.causedInjury ≠ .undetermined ∧
        (f.causedInjury = .established → f.injuryOutcome.isSome = true)) ∧
    -- 未致伤强迫卖血案件上两候选读法一致满足 60 ≤ 60 下限不倒挂性质
    (art333ConversionCandidate.expected false).holds
      ⟨some .violentOrThreatForcedBloodSale, .established, .negated, none⟩ ∧
    (art333ConversionCandidate.expected true).holds
      ⟨some .violentOrThreatForcedBloodSale, .established, .negated, none⟩ ∧
    -- 在共同适用域上，两候选读法存在严格真值分歧（强迫卖血致轻伤见证）
    Interpretation.DisagreeOn
      (art333ConversionCandidate.expected false).applies
      (art333ConversionCandidate.expected false).holds
      (art333ConversionCandidate.expected true).holds := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro b f
    rfl
  · refine ⟨(.art333ForcedBloodSale,
      ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩), rfl, by decide⟩
  · refine ⟨⟨.art333ForcedBloodSale,
      ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩, true⟩, rfl, by decide⟩
  · let witness : Art333Facts :=
      ⟨some .violentOrThreatForcedBloodSale, .established, .established, some .minorInjury⟩
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · simp [witness, art333ConversionCandidate]
    · refine ⟨⟨.art333ForcedBloodSale,
        ⟨.fiveToTenYearsFixedTerm, .mandatoryConcurrentFine, false, false⟩, true⟩, ?_, by decide⟩
      decide
    · intro ⟨out, hOut, hFloor⟩
      dsimp only [witness, art333LiteralRedirectEvaluation, art234SentenceForOutcome] at hOut
      injection hOut with hEq
      subst hEq
      exact absurd hFloor (by decide)

-- 编译期辅助序值与全部34个法律模型条号、增设号及款项定位回归核验。
example :
    [art253_1TierRank none, art253_1TierRank (some .serious),
     art253_1TierRank (some .especiallySerious),
     custodialCeilingOrder (some 60), custodialCeilingOrder none] =
    [0, 1, 2, 60, 1000] := rfl

example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun t =>
        (t.provision.article, t.provision.paragraph)
    [personalOrderCustodialTiers.reading,
     personalOrderFineModes.reading,
     personalOrderMonthBounds.reading,
     personalOrderMonthsWithinTier.reading,
     personalOrderAllowsLifeOrDeath.reading,
     personalInfoRecognitionModes.reading,
     qualifiesAsPersonalInfo.reading,
     stateRegulationLevels.reading,
     qualifiesViolatingStateProvisions.reading,
     personalInfoConductKinds.reading,
     qualifiesArt3Para2Provision.reading,
     deduplicateBatchRecords.reading,
     aggregatePersonalInfoLifecycleCount.reading,
     personalInfoSensitivityTiers.reading,
     personalInfoWeightedUnits.reading,
     art253_1SeverityTiers.reading,
     evaluateArt253_1General.reading,
     art253_1SentenceBand.reading,
     evaluateArt6BusinessPurchase.reading,
     personalInfoCyberCharges.reading,
     evaluateArt8And9CyberRouting.reading,
     art10LeniencyDispositions.reading,
     evaluateArt10FirstOffenderLeniency.reading,
     art12IllegalGainFineBand.reading,
     fineWithinArt12IllegalGainBand.reading,
     art333BloodConducts.reading,
     art234InjuryOutcomes.reading,
     bloodOffenceConvictionCharges.reading,
     art234SentenceForOutcome.reading,
     art333Para1BaseSentence.reading,
     custodialTierStrictlyHeavierCeiling.reading,
     art333LiteralRedirectEvaluation.reading,
     art333HeavierPenaltyPatchEvaluation.reading,
     art333ConversionCandidate.reading].map positions =
    [[(.inserted 253 1, "1"), (234, "1"), (234, "2"), (333, "1")],
     [(.inserted 253 1, "1"), (234, "1"), (333, "1")],
     [(.inserted 253 1, "1"), (234, "1"), (234, "2"), (333, "1")],
     [(.inserted 253 1, "1"), (234, "1"), (234, "2"), (333, "1")],
     [(234, "2"), (.inserted 253 1, "1"), (333, "1")],
     [(1, "1")],
     [(1, "1"), (.inserted 253 1, "1")],
     [(2, "1")],
     [(2, "1"), (.inserted 253 1, "1")],
     [(.inserted 253 1, "1"), (.inserted 253 1, "3"), (3, "1"), (4, "1")],
     [(3, "2"), (3, "1")],
     [(11, "3")],
     [(11, "1"), (11, "2")],
     [(5, "1")],
     [(5, "1.6"), (5, "1.3"), (5, "1.4"), (5, "1.5")],
     [(.inserted 253 1, "1")],
     [(.inserted 253 1, "1"), (.inserted 253 1, "2"), (.inserted 253 1, "3"), (5, "1"), (5, "2")],
     [(.inserted 253 1, "4"), (.inserted 253 1, "1"), (.inserted 253 1, "2"), (7, "1")],
     [(6, "1"), (6, "2"), (5, "1")],
     [(8, "1"), (9, "1")],
     [(8, "1"), (9, "1"), (.inserted 287 1, "1"), (.inserted 286 1, "1")],
     [(10, "1")],
     [(10, "1"), (.inserted 253 1, "1")],
     [(12, "1")],
     [(12, "1"), (.inserted 253 1, "1")],
     [(333, "1")],
     [(234, "2"), (234, "1")],
     [(333, "2"), (333, "1")],
     [(234, "1"), (234, "2")],
     [(333, "1")],
     [(333, "2"), (333, "1"), (234, "2")],
     [(333, "2"), (333, "1"), (234, "1"), (234, "2")],
     [(333, "2"), (333, "1"), (234, "1"), (234, "2")],
     [(333, "2"), (333, "1"), (234, "1"), (234, "2")]] := rfl

end CnLaw.Semantics.Criminal.GeneralProvisions.PersonalInfoAndBodilyConversion
