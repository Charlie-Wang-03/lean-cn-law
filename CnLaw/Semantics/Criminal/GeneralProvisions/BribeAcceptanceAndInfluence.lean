import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》受贿罪、斡旋受贿与利用影响力受贿及两高贪污贿赂司法解释边界

主法依据：《中华人民共和国刑法》（2023-12-29 经《刑法修正案（十二）》修正，2024-03-01 施行，`cn_08_001`）
第385条（受贿罪及经济往来回扣、手续费）、第386条（受贿罪处罚转引第383条及索贿从重）、
第388条（斡旋受贿）、第388条之一（`ArticleId.inserted 388 1`，利用影响力受贿罪），
并关联第383条（四档主刑与终身监禁）、第387条（单位受贿罪对照边界）、总则第25条（共同犯罪）与第45条（有期徒刑上限）。

配套有权司法解释（均逐字核对官方公布文本就近绑定）：
- 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》（`法释〔2016〕9号`，2016-04-18 施行，待登记键 `fashi_2016_9`）第1至4条、第10条、第12至13条、第15至17条；
- 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）》（2026-05-01 施行，待登记键 `fashi_2026_graft_ii`）第11至15条。

统一计算口径与模型结构：
1. **精确整数分计量**：全部货币金额统一采用自然数人民币“分”（`Nat`，`1 元 = 100 分`，`1 万元 = 1_000_000 分`），全程无浮点数、无向下截断除法。
2. **第385、386条索贿与收受不对称及从重降槛**：索取他人财物不以“为他人谋取利益”为构成要件，依法从重处罚（第386条），且“多次索贿”触发《法释〔2016〕9号》第1条第3款第1项减半/降档门槛（1万 / 10万 / 150万元）；非法收受他人财物须具备“为他人谋取利益”（含《法释〔2016〕9号》第13条下属或被管理人员3万元以上可能影响职权行使的拟制承诺）；同时建模第385条第2款经济回扣手续费归个人所有、《解释（二）》第15条以单位名义收受但归个人所有的个人受贿定性，以及《法释〔2016〕9号》第15至17条请托前1万元以上累计、特定关系人知情不退上交的受贿故意、事后公务支出或社会捐赠不阻却定罪与渎职数罪并罚。
3. **2026《解释（二）》（`法释〔2026〕6号`）第11、12条受贿数额微积分**：形式化股票、股权预期收益按案发实际获利与未实际获利时市场价格减支付价格溢价的双轨计量，以及特定贵重物品价格认定豁免门槛与“受贿人授意购买特定物品按行贿人实际支付购买金额认定”对认定价格的全域覆盖规则（而非择高取 `max`）及20万元分档双向跨档推论。
4. **第388条斡旋受贿与第385条职务隶属制约边界**：联读《解释（二）》第13、14条，证明通过有职务隶属、制约关系的其他国家工作人员谋利归入第385条“利用职务上的便利”（正当利益亦入罪），无隶属制约的横向便利条件归入第388条（严格要求“谋取不正当利益”），且明知具体不正当请托收受财物视为承诺、未向其他国家工作人员转达请托事项不影响定罪。
5. **第388条之一利用影响力受贿罪与第385条量刑分叉**：联读《法释〔2016〕9号》第10条第1款，核验现职近亲属/关系密切人与离职人员/近亲属/关系密切人两款主体共用受贿罪数额情节门槛（3万/20万/300万元与1万/10万/150万元），但主刑严格封顶于36个月、36至84个月（3至7年）、84至180个月（7至15年，无无期徒刑与死刑），全称证明同数额下的入罪同构与法定刑上限分叉。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.BribeAcceptanceAndInfluence

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证等价条件，供各条充要定理化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取的否定等价条件，供分层否定分支化简"]
private theorem neither (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证与否定等价条件，供消极要件与除外条款化简"]
private theorem negative (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧
    (a.not = .negated ↔ a = .established) := by
  cases a <;> decide

@[legal_auxiliary "将自然数与法定下限比较映射为三值确证或否定"]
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

@[legal_auxiliary "三值状态列表的析取折叠"]
private def anyStatus : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyStatus xs)

@[legal_auxiliary "三值列表析取确证当且仅当存在至少一项确证"]
private theorem anyStatus_established_iff (xs : List FactStatus) :
    anyStatus xs = .established ↔ ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp [anyStatus]
  | cons x xs ih =>
    simp only [anyStatus, either, ih, List.mem_cons]
    constructor
    · rintro (hx | ⟨y, hy, hye⟩)
      · exact ⟨x, Or.inl rfl, hx⟩
      · exact ⟨y, Or.inr hy, hye⟩
    · rintro ⟨y, rfl | hy, hye⟩
      · exact Or.inl hye
      · exact Or.inr ⟨y, hy, hye⟩

@[legal_auxiliary "三值列表析取否定当且仅当全部元素均为否定"]
private theorem anyStatus_negated_iff (xs : List FactStatus) :
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [anyStatus]
  | cons x xs ih =>
    simp only [anyStatus, neither, ih, List.mem_cons, forall_eq_or_imp]

@[legal_auxiliary "三档分层裁断组合器：定罪确证后按最高档、中间档、基本档顺序落档"]
private def layered3 {α : Type} (liab tier3 tier2 : FactStatus) (hi mid lo : α) :
    FactStatus × Option α :=
  match liab with
  | .established =>
    match tier3, tier2 with
    | .established, _ => (.established, some hi)
    | .negated, .established => (.established, some mid)
    | .negated, .negated => (.established, some lo)
    | _, _ => (.established, none)
  | .negated => (.negated, none)
  | .undetermined => (.undetermined, none)

@[legal_auxiliary "三档分层输出的定罪投影恒等于基础入罪状态"]
private theorem layered3_fst {α : Type} (liab tier3 tier2 : FactStatus) (hi mid lo : α) :
    (layered3 liab tier3 tier2 hi mid lo).1 = liab := by
  cases liab <;> cases tier3 <;> cases tier2 <;> rfl

@[legal_auxiliary "三档分层输出命中各具体档位的充要引理"]
private theorem layered3_tiers_iff {α : Type} [DecidableEq α]
    (liab tier3 tier2 : FactStatus) (hi mid lo : α)
    (h32 : hi ≠ mid) (h31 : hi ≠ lo) (h21 : mid ≠ lo) :
    (layered3 liab tier3 tier2 hi mid lo = (.established, some hi) ↔
      liab = .established ∧ tier3 = .established) ∧
    (layered3 liab tier3 tier2 hi mid lo = (.established, some mid) ↔
      liab = .established ∧ tier3 = .negated ∧ tier2 = .established) ∧
    (layered3 liab tier3 tier2 hi mid lo = (.established, some lo) ↔
      liab = .established ∧ tier3 = .negated ∧ tier2 = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · cases liab <;> cases tier3 <;> cases tier2 <;> simp [layered3, h32.symm, h31.symm]
  · cases liab <;> cases tier3 <;> cases tier2 <;> simp [layered3, h32, h21.symm]
  · cases liab <;> cases tier3 <;> cases tier2 <;> simp [layered3, h31, h21]

@[legal_auxiliary "四档分层裁断组合器：供第383/386条受贿罪四档主刑（含数额特别巨大并使国家和人民利益遭受特别重大损失档）使用"]
private def layered4 {α : Type} (liab tier4 tier3 tier2 : FactStatus) (top hi mid lo : α) :
    FactStatus × Option α :=
  match liab with
  | .established =>
    match tier4, tier3, tier2 with
    | .established, _, _ => (.established, some top)
    | .negated, .established, _ => (.established, some hi)
    | .negated, .negated, .established => (.established, some mid)
    | .negated, .negated, .negated => (.established, some lo)
    | _, _, _ => (.established, none)
  | .negated => (.negated, none)
  | .undetermined => (.undetermined, none)

@[legal_auxiliary "四档分层输出的定罪投影恒等于基础入罪状态"]
private theorem layered4_fst {α : Type}
    (liab tier4 tier3 tier2 : FactStatus) (top hi mid lo : α) :
    (layered4 liab tier4 tier3 tier2 top hi mid lo).1 = liab := by
  cases liab <;> cases tier4 <;> cases tier3 <;> cases tier2 <;> rfl

@[legal_auxiliary "四档分层输出命中各具体档位的充要引理"]
private theorem layered4_tiers_iff {α : Type} [DecidableEq α]
    (liab tier4 tier3 tier2 : FactStatus) (top hi mid lo : α)
    (h43 : top ≠ hi) (h42 : top ≠ mid) (h41 : top ≠ lo)
    (h32 : hi ≠ mid) (h31 : hi ≠ lo) (h21 : mid ≠ lo) :
    (layered4 liab tier4 tier3 tier2 top hi mid lo = (.established, some top) ↔
      liab = .established ∧ tier4 = .established) ∧
    (layered4 liab tier4 tier3 tier2 top hi mid lo = (.established, some hi) ↔
      liab = .established ∧ tier4 = .negated ∧ tier3 = .established) ∧
    (layered4 liab tier4 tier3 tier2 top hi mid lo = (.established, some mid) ↔
      liab = .established ∧ tier4 = .negated ∧ tier3 = .negated ∧ tier2 = .established) ∧
    (layered4 liab tier4 tier3 tier2 top hi mid lo = (.established, some lo) ↔
      liab = .established ∧ tier4 = .negated ∧ tier3 = .negated ∧ tier2 = .negated) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases liab <;> cases tier4 <;> cases tier3 <;> cases tier2 <;>
      simp [layered4, h43.symm, h42.symm, h41.symm]
  · cases liab <;> cases tier4 <;> cases tier3 <;> cases tier2 <;>
      simp [layered4, h43, h32.symm, h31.symm]
  · cases liab <;> cases tier4 <;> cases tier3 <;> cases tier2 <;>
      simp [layered4, h42, h32, h21.symm]
  · cases liab <;> cases tier4 <;> cases tier3 <;> cases tier2 <;>
      simp [layered4, h41, h31, h21]

@[legal_auxiliary "已查明三值状态（非未决）之间的单调非减关系"]
private inductive DetStatusLe : FactStatus → FactStatus → Prop where
  | neg_neg : DetStatusLe .negated .negated
  | neg_est : DetStatusLe .negated .established
  | est_est : DetStatusLe .established .established

@[legal_auxiliary "自然数下限比较对递增输入满足已查明单调关系"]
private theorem detStatusLe_atLeast (threshold m n : Nat) (hmn : m ≤ n) :
    DetStatusLe (atLeastStatus threshold m) (atLeastStatus threshold n) := by
  unfold atLeastStatus
  by_cases hm : threshold ≤ m <;> by_cases hn : threshold ≤ n
  · simp [hm, hn]; exact .est_est
  · omega
  · simp [hm, hn]; exact .neg_est
  · simp [hm, hn]; exact .neg_neg

@[legal_auxiliary "任意已查明常量状态自身满足单调关系"]
private theorem detStatusLe_refl (x : FactStatus) (hx : x ≠ .undetermined) :
    DetStatusLe x x := by
  cases x with
  | established => exact .est_est
  | negated => exact .neg_neg
  | undetermined => exact False.elim (hx rfl)

@[legal_auxiliary "已查明单调关系对析取与合取封闭"]
private theorem detStatusLe_or_and {a1 a2 b1 b2 : FactStatus}
    (ha : DetStatusLe a1 a2) (hb : DetStatusLe b1 b2) :
    DetStatusLe (a1.or b1) (a2.or b2) ∧ DetStatusLe (a1.and b1) (a2.and b2) := by
  constructor
  · cases ha <;> cases hb <;> first | exact .neg_neg | exact .neg_est | exact .est_est
  · cases ha <;> cases hb <;> first | exact .neg_neg | exact .neg_est | exact .est_est

/-! ## 一、第385条、第386条受贿罪构成不对称与《法释〔2016〕9号》量刑阶梯 -/

/-- 《法释〔2016〕9号》第12条明文界定的四类贿赂“财物”形态（货币、物品及两类财产性利益）。 -/
@[legal_model, legal_non_action] inductive BribePropertyKind where
  | currency
  | physicalGoods
  | monetizableMaterialBenefit
  | paymentRequiredOtherBenefit
  deriving DecidableEq, Repr

@[legal_model] def bribePropertyKinds : LegalModel (List BribePropertyKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 12, "1"⟩,
        "贿赂犯罪中的“财物”，包括货币、物品和财产性利益。财产性利益包括可以折算为货币的物质利益如房屋装修、债务免除等，以及需要支付货币的其他利益如会员服务、旅游等。后者的犯罪数额，以实际支付或者应当支付的数额计算。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "界定刑法第385条第1款受贿犯罪中“财物”的外延。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贿赂财物涵盖货币、物品、可折算为货币的物质利益（房屋装修、债务免除等）及需支付货币的其他利益（会员服务、旅游等）。"
     scopeNote := "需支付货币的其他利益按实际支付或者应当支付的数额计算。" },
   [.currency, .physicalGoods, .monetizableMaterialBenefit, .paymentRequiredOtherBenefit]⟩

@[legal_model] def bribePropertyKindTerms : LegalModel.EnumerationMapping bribePropertyKinds where
  entries := [
    ("货币", [.currency]),
    ("物品", [.physicalGoods]),
    ("可以折算为货币的物质利益", [.monetizableMaterialBenefit]),
    ("需要支付货币的其他利益", [.paymentRequiredOtherBenefit])]

/-- 《法释〔2016〕9号》第13条第1款、第2款认定或视为承诺“为他人谋取利益”的四类法定依据。 -/
@[legal_model, legal_non_action] inductive BenefitSeekingGround where
  | actualOrPromised
  | knowingSpecificRequest
  | postFactoForOfficialAct
  | subordinateOrRegulatedAtLeast30k
  deriving DecidableEq, Repr

@[legal_model] def benefitSeekingGrounds : LegalModel (List BenefitSeekingGround) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 13, "1"⟩,
        "具有下列情形之一的，应当认定为“为他人谋取利益”，构成犯罪的，应当依照刑法关于受贿犯罪的规定定罪处罚："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.1"⟩,
         "（一）实际或者承诺为他人谋取利益的；"⟩,
        .authoritativeInterpretation, "第13条第1款第1项实际谋利或承诺谋利。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.2"⟩,
         "（二）明知他人有具体请托事项的；"⟩,
        .authoritativeInterpretation, "第13条第1款第2项明知具体请托事项而收受。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.3"⟩,
         "（三）履职时未被请托，但事后基于该履职事由收受他人财物的。"⟩,
        .authoritativeInterpretation, "第13条第1款第3项事后受财。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "2"⟩,
         "国家工作人员索取、收受具有上下级关系的下属或者具有行政管理关系的被管理人员的财物价值三万元以上，可能影响职权行使的，视为承诺为他人谋取利益。"⟩,
        .authoritativeInterpretation, "第13条第2款收受下属或被管理人员3万元以上且可能影响职权行使的拟制承诺。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "对应第385条第1款非法收受型受贿的“为他人谋取利益”要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "实际或承诺谋利、明知具体请托、履职后基于该履职事由受财，或收受下属/被管理人员价值三万元以上财物且可能影响职权行使的，均满足“为他人谋取利益”。"
     scopeNote := "第13条第2款不要求存在具体请托事项，但须同时具备上下级或行政管理关系、财物价值3万元（3_000_000分）以上及可能影响职权行使三项条件。" },
   [.actualOrPromised, .knowingSpecificRequest, .postFactoForOfficialAct,
    .subordinateOrRegulatedAtLeast30k]⟩

@[legal_model] def benefitSeekingGroundTerms :
    LegalModel.EnumerationMapping benefitSeekingGrounds where
  entries := [
    ("实际或者承诺为他人谋取利益", [.actualOrPromised]),
    ("明知他人有具体请托事项", [.knowingSpecificRequest]),
    ("事后基于该履职事由收受他人财物", [.postFactoForOfficialAct]),
    ("财物价值三万元以上，可能影响职权行使", [.subordinateOrRegulatedAtLeast30k])]

/-- “为他人谋取利益”要件核验事实（金额单位：分，`3万元 = 3_000_000 分`）。 -/
@[legal_model] structure BenefitSeekingFacts where
  actualOrPromised : FactStatus
  knowingSpecificRequest : FactStatus
  postFactoForOfficialAct : FactStatus
  fromSubordinateOrRegulated : FactStatus
  mayAffectOfficialPower : FactStatus
  subordinateGiftFen : Nat

/-- 《法释〔2016〕9号》第13条第1、2款“为他人谋取利益”综合判定模型。 -/
@[legal_model] def benefitForOthersEstablished :
    LegalModel (BenefitSeekingFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 13, "2"⟩,
        "国家工作人员索取、收受具有上下级关系的下属或者具有行政管理关系的被管理人员的财物价值三万元以上，可能影响职权行使的，视为承诺为他人谋取利益。"⟩
     supporting := [
       ⟨benefitSeekingGrounds.reading.source,
        .authoritativeInterpretation, "第13条第1款统领句。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.1"⟩,
         "（一）实际或者承诺为他人谋取利益的；"⟩,
        .authoritativeInterpretation, "实际或承诺谋利分支。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.2"⟩,
         "（二）明知他人有具体请托事项的；"⟩,
        .authoritativeInterpretation, "明知具体请托事项分支。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 13, "1.3"⟩,
         "（三）履职时未被请托，但事后基于该履职事由收受他人财物的。"⟩,
        .authoritativeInterpretation, "事后基于履职事由受财分支。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "衔接第385条第1款非法收受他人财物的谋利要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "四类法定情形任一确证即认定为“为他人谋取利益”；其中收受下属或被管理人员财物拟制承诺须价值达3_000_000分（三万元）以上且可能影响职权行使。"
     scopeNote := "仅判定谋利要件本身是否成立；主体身份、职务便利及受贿总额另行核定。"
     externalFacts := ["请托与承诺事实、事后受财与履职关联、上下级或行政管理关系、可能影响职权行使及下属财物价值（分）。"] },
   fun f =>
     let deemedSubordinate :=
       f.fromSubordinateOrRegulated.and
         (f.mayAffectOfficialPower.and (atLeastStatus 3_000_000 f.subordinateGiftFen))
     f.actualOrPromised.or
       (f.knowingSpecificRequest.or
         (f.postFactoForOfficialAct.or deemedSubordinate))⟩

/-- 《法释〔2016〕9号》第1条第3款（结合第2款第2至6项）规定的受贿罪八项降槛/升档加重情节。
注意第1条第2款第1项（贪污救灾等特定款物）依第3款明文不适用于受贿罪。 -/
@[legal_model, legal_non_action] inductive BribeAggravatingPlot where
  | priorPartyOrAdminDiscipline
  | priorIntentionalCrimeProsecution
  | proceedsUsedForIllegalActivity
  | refusesDisclosureBlockingRecovery
  | adverseImpactOrSeriousConsequences
  | repeatedSolicitation
  | illegitimateBenefitCausingPublicLoss
  | promotionOrPostAdjustment
  deriving DecidableEq, Repr

@[legal_model] def bribeAggravatingPlots : LegalModel (List BribeAggravatingPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "3"⟩,
        "受贿数额在一万元以上不满三万元，具有前款第二项至第六项规定的情形之一，或者具有下列情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他较重情节”，依法判处三年以下有期徒刑或者拘役，并处罚金："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "2.2"⟩,
         "（二）曾因贪污、受贿、挪用公款受过党纪、行政处分的；"⟩,
        .authoritativeInterpretation, "准用第2款第2项党纪政务处分前科。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "2.3"⟩,
         "（三）曾因故意犯罪受过刑事追究的；"⟩,
        .authoritativeInterpretation, "准用第2款第3项故意犯罪刑事追究前科。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "2.4"⟩,
         "（四）赃款赃物用于非法活动的；"⟩,
        .authoritativeInterpretation, "准用第2款第4项赃款赃物用于非法活动。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "2.5"⟩,
         "（五）拒不交待赃款赃物去向或者拒不配合追缴工作，致使无法追缴的；"⟩,
        .authoritativeInterpretation, "准用第2款第5项拒不交待或配合致使无法追缴。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "2.6"⟩,
         "（六）造成恶劣影响或者其他严重后果的。"⟩,
        .authoritativeInterpretation, "准用第2款第6项造成恶劣影响或其他严重后果。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "3.1"⟩,
         "（一）多次索贿的；"⟩,
        .authoritativeInterpretation, "受贿专属加重项之一：多次索贿。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "3.2"⟩,
         "（二）为他人谋取不正当利益，致使公共财产、国家和人民利益遭受损失的；"⟩,
        .authoritativeInterpretation, "受贿专属加重项之二：谋取不正当利益致公共财产、国家和人民利益受损。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "3.3"⟩,
         "（三）为他人谋取职务提拔、调整的。"⟩,
        .authoritativeInterpretation, "受贿专属加重项之三：为他人谋取职务提拔、调整。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "受贿罪情节档位准用第383条。"⟩]
     methods := [.literal, .systematic]
     conclusion := "受贿罪（及参照执行的利用影响力受贿罪）共含八项法定特殊情节，分别在1万、10万、150万元门槛触发其他较重、其他严重、其他特别严重情节。"
     scopeNote := "同时依《法释〔2016〕9号》第2条第3款、第3条第3款通用于第二档与第三档情节升档。" },
   [.priorPartyOrAdminDiscipline, .priorIntentionalCrimeProsecution,
    .proceedsUsedForIllegalActivity, .refusesDisclosureBlockingRecovery,
    .adverseImpactOrSeriousConsequences, .repeatedSolicitation,
    .illegitimateBenefitCausingPublicLoss, .promotionOrPostAdjustment]⟩

@[legal_model] def bribeAggravatingPlotTerms :
    LegalModel.EnumerationMapping bribeAggravatingPlots where
  entries := [
    ("受过党纪、行政处分", [.priorPartyOrAdminDiscipline]),
    ("曾因故意犯罪受过刑事追究", [.priorIntentionalCrimeProsecution]),
    ("赃款赃物用于非法活动", [.proceedsUsedForIllegalActivity]),
    ("拒不配合追缴工作，致使无法追缴", [.refusesDisclosureBlockingRecovery]),
    ("造成恶劣影响或者其他严重后果", [.adverseImpactOrSeriousConsequences]),
    ("多次索贿", [.repeatedSolicitation]),
    ("致使公共财产、国家和人民利益遭受损失", [.illegitimateBenefitCausingPublicLoss]),
    ("为他人谋取职务提拔、调整", [.promotionOrPostAdjustment])]

/-- 第385条第1款、第2款规定的受贿罪三类行为方式（索取财物、非法收受财物为他人谋利、经济往来收受回扣手续费归个人所有）。 -/
@[legal_model, legal_non_action] inductive PassiveBriberyModality where
  | solicitation
  | illegalReceiptForBenefit
  | personalEconomicKickbackOrFee
  deriving DecidableEq, Repr

@[legal_model] def passiveBriberyModalities : LegalModel (List PassiveBriberyModality) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
        "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "2"⟩,
         "国家工作人员在经济往来中，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，以受贿论处。"⟩,
        .relatedProvision, "第385条第2款经济往来违规收受回扣、手续费归个人所有的拟制受贿。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第385条受贿行为由索取型（不要求谋利）、非法收受谋利型与经济回扣手续费归个人型三类构成。"
     scopeNote := "第388条斡旋受贿在第三节独立建模。" },
   [.solicitation, .illegalReceiptForBenefit, .personalEconomicKickbackOrFee]⟩

@[legal_model] def passiveBriberyModalityTerms :
    LegalModel.EnumerationMapping passiveBriberyModalities where
  entries := [
    ("索取他人财物", [.solicitation]),
    ("非法收受他人财物，为他人谋取利益", [.illegalReceiptForBenefit]),
    ("收受各种名义的回扣、手续费，归个人所有", [.personalEconomicKickbackOrFee])]

/-- 第386条转引第383条第1款第1至3项划分的受贿罪四档主刑阶梯。 -/
@[legal_model, legal_non_action] inductive PassiveBriberyTier where
  | largeOrSerious
  | hugeOrSerious
  | especiallyHugeOrSerious
  | especiallyHugeWithExtremeLoss
  deriving DecidableEq, Repr

@[legal_model] def passiveBriberyTiers : LegalModel (List PassiveBriberyTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1"⟩,
        "对犯贪污罪的，根据情节轻重，分别依照下列规定处罚："⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.1"⟩,
         "（一）贪污数额较大或者有其他较重情节的，处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .relatedProvision, "第一档：三年以下有期徒刑或者拘役。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.2"⟩,
         "（二）贪污数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .relatedProvision, "第二档：三年以上十年以下有期徒刑。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.3"⟩,
         "（三）贪污数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；数额特别巨大，并使国家和人民利益遭受特别重大损失的，处无期徒刑或者死刑，并处没收财产。"⟩,
        .relatedProvision, "第三档（十年以上有期徒刑或无期徒刑）与第四档（无期徒刑或死刑）。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "第386条将受贿罪量刑阶梯整体转致第383条。"⟩]
     methods := [.literal, .systematic]
     conclusion := "受贿罪依第386条转引第383条第1款，分设数额较大/较重情节、数额巨大/严重情节、数额特别巨大/特别严重情节、数额特别巨大并使国家和人民利益遭受特别重大损失四档。"
     scopeNote := "具体数额门槛由《法释〔2016〕9号》第1至4条确定。" },
   [.largeOrSerious, .hugeOrSerious, .especiallyHugeOrSerious, .especiallyHugeWithExtremeLoss]⟩

@[legal_model] def passiveBriberyTierTerms :
    LegalModel.EnumerationMapping passiveBriberyTiers where
  entries := [
    ("数额较大或者有其他较重情节", [.largeOrSerious]),
    ("数额巨大或者有其他严重情节", [.hugeOrSerious]),
    ("数额特别巨大或者有其他特别严重情节", [.especiallyHugeOrSerious]),
    ("使国家和人民利益遭受特别重大损失", [.especiallyHugeWithExtremeLoss])]

/-- 《法释〔2016〕9号》第15条第1、2款受请托前后多次收受财物的累计计算模型：
受请托之前收受同一请托人财物数额达一万元（`1_000_000`分）以上的，一并计入受贿数额；不满一万元的不计入。 -/
@[legal_model] def cumulativeBribeAmountFen : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 15, "2"⟩,
        "国家工作人员利用职务上的便利为请托人谋取利益前后多次收受请托人财物，受请托之前收受的财物数额在一万元以上的，应当一并计入受贿数额。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 15, "1"⟩,
         "对多次受贿未经处理的，累计计算受贿数额。"⟩,
        .authoritativeInterpretation, "多次受贿未经处理的累计原则。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "受贿所得累计总额作为第386条转引第383条的量刑基数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "受请托前收受该请托人财物数额达1_000_000分（1万元）以上时并入受请托时及之后未经处理的受贿数额，低于1_000_000分时仅计受请托时及之后的受贿数额。"
     scopeNote := "两个参数分别为受请托前收受同一请托人财物总额（分）与受请托时及之后未经处理的受贿总额（分）。" },
   fun preRequestFen atOrPostRequestFen =>
     if 1_000_000 ≤ preRequestFen then preRequestFen + atOrPostRequestFen else atOrPostRequestFen⟩

/-- 以单位名义收受财物时的罪名分流目标（第385条个人受贿罪 vs 第387条单位受贿罪）。 -/
@[legal_model, legal_non_action] inductive UnitNameBribeCharge where
  | art385PersonalBribery
  | art387UnitBribery
  deriving DecidableEq, Repr

@[legal_model] def unitNameBribeCharges : LegalModel (List UnitNameBribeCharge) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 387, "1"⟩,
        "国家机关、国有公司、企业、事业单位、人民团体，索取、非法收受他人财物，为他人谋取利益，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "第385条自然人受贿罪对照。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以单位名义实施贿赂收受行为时，依非法占有目的及财物归属在自然人受贿罪（第385条）与单位受贿罪（第387条）之间分流。"
     scopeNote := "具体穿刺规则由2026年《贪污贿赂解释（二）》第15条规定。" },
   [.art385PersonalBribery, .art387UnitBribery]⟩

@[legal_model] def unitNameBribeChargeTerms :
    LegalModel.EnumerationMapping unitNameBribeCharges where
  entries := [
    ("是受贿罪", [.art385PersonalBribery]),
    ("对单位判处罚金", [.art387UnitBribery])]

/-- 2026年《贪污贿赂解释（二）》第15条“以单位名义收受财物”穿刺核验事实。 -/
@[legal_model] structure UnitNamedReceiptFacts where
  stateFunctionaryUsingOffice : FactStatus
  qualifyingStateUnit : FactStatus
  receivedInUnitName : FactStatus
  solicitedOrBenefitEstablished : FactStatus
  personalPossessionPurpose : FactStatus
  proceedsBelongToIndividual : FactStatus
  meetsPersonalBriberyThreshold : FactStatus
  meetsUnitBriberySeriousThreshold : FactStatus

/-- 2026年《贪污贿赂解释（二）》第15条以单位名义收受财物的罪名穿刺分流模型：
以单位名义收受财物，但以个人非法占有为目的或者收受的财物归个人所有的，穿透单位外壳以第385条个人受贿罪定罪处罚；
仅当既无个人非法占有目的且财物确归单位所有（非归个人）并达单位受贿情节严重门槛时，方适用第387条单位受贿罪。 -/
@[legal_model] def routeUnitNamedReceipt :
    LegalModel (UnitNamedReceiptFacts → FactStatus × Option UnitNameBribeCharge) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 15, "1"⟩,
        "以单位名义收受财物，但以个人非法占有为目的或者收受的财物归个人所有的，以受贿罪定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "穿刺后适用第385条自然人受贿罪。"⟩,
       ⟨unitNameBribeCharges.reading.source,
        .relatedProvision, "真正归属单位且达情节严重时适用第387条单位受贿罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人非法占有目的与财物归个人所有二项任一成立即排除单位受贿罪，按第385条受贿罪评价；二项均否定且满足第387条主体与情节严重要件时按单位受贿罪评价。"
     scopeNote := "单位非法收受后以单位名义集体私分给个人的（《解释（二）》第18条第2款）属另一模块第387条从重规则，此处专门核验第15条个人占有的穿刺边界。"
     externalFacts := ["主体身份、是否以单位名义收受、个人非法占有目的、财物最终归属及对应追诉门槛。"] },
   fun f =>
     let personalTrait := f.personalPossessionPurpose.or f.proceedsBelongToIndividual
     let personalConv :=
       f.stateFunctionaryUsingOffice.and
         (f.receivedInUnitName.and
           (f.solicitedOrBenefitEstablished.and
             (personalTrait.and f.meetsPersonalBriberyThreshold)))
     let unitConv :=
       f.qualifyingStateUnit.and
         (f.receivedInUnitName.and
           (f.solicitedOrBenefitEstablished.and
             (personalTrait.not.and f.meetsUnitBriberySeriousThreshold)))
     match personalTrait with
     | .established =>
       match personalConv with
       | .established => (.established, some .art385PersonalBribery)
       | .negated => (.negated, none)
       | .undetermined => (.undetermined, none)
     | .negated =>
       match unitConv with
       | .established => (.established, some .art387UnitBribery)
       | .negated => (.negated, none)
       | .undetermined => (.undetermined, none)
     | .undetermined =>
       match personalConv.or unitConv with
       | .negated => (.negated, none)
       | _ => (.undetermined, none)⟩

/-- 《法释〔2016〕9号》第16条第2款特定关系人索取、收受财物与国家工作人员受贿故意及共犯核验事实。 -/
@[legal_model] structure SpecificRelatedReceiptFacts where
  relatedPersonSolicitedOrReceived : FactStatus
  stateFunctionaryKnew : FactStatus
  returnedOrTurnedIn : FactStatus
  conspiredJointlyUsingOffice : FactStatus

/-- 《法释〔2016〕9号》第16条第2款结合《刑法》第25条第1款：
国家工作人员直接与特定关系人通谋共同利用职权受贿，或者特定关系人索取、收受他人财物后国家工作人员知道而未退还或者上交的，均认定国家工作人员具有受贿故意。 -/
@[legal_model] def specificRelatedPersonBriberyIntent :
    LegalModel (SpecificRelatedReceiptFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 16, "2"⟩,
        "特定关系人索取、收受他人财物，国家工作人员知道后未退还或者上交的，应当认定国家工作人员具有受贿故意。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 25, "1"⟩,
         "共同犯罪是指二人以上共同故意犯罪。"⟩,
        .relatedProvision, "特定关系人与国家工作人员通谋或事后知情不退形成共同受贿故意时成立受贿罪共犯。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "支撑第385条受贿罪主观故意的认定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "事前通谋共同实施，或特定关系人索取、收受财物后国家工作人员知情而未退还、上交的，受贿故意成立；国家工作人员不知情或知情后已及时退还上交且无通谋的，不认定该笔受贿故意。"
     scopeNote := "若国家工作人员始终不知情而近亲属或关系密切人独立满足第388条之一要件，另依利用影响力受贿罪评价。"
     externalFacts := ["特定关系人收受财物事实、国家工作人员是否知情、是否退还或上交、是否存在通谋。"] },
   fun f =>
     f.conspiredJointlyUsingOffice.or
       (f.relatedPersonSolicitedOrReceived.and
         (f.stateFunctionaryKnew.and f.returnedOrTurnedIn.not))⟩

/-- 《法释〔2016〕9号》第16条第1款收受财物后用于公务支出或社会捐赠的核验事实。 -/
@[legal_model] structure PostReceiptDisposalFacts where
  briberyConstitutedAtReceipt : FactStatus
  usedForUnitOfficialExpenditure : FactStatus
  donatedToSocialCharity : FactStatus

/-- 《法释〔2016〕9号》第16条第1款事后赃款去向不阻却受贿罪认定模型：
出于受贿故意收受他人财物既遂后，即便将赃款赃物用于单位公务支出或者社会捐赠，受贿罪定罪依然成立（返回定罪维持状态）。 -/
@[legal_model] def postReceiptDisposalDoesNotExcludeBribery :
    LegalModel (PostReceiptDisposalFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 16, "1"⟩,
        "国家工作人员出于贪污、受贿的故意，非法占有公共财物、收受他人财物之后，将赃款赃物用于单位公务支出或者社会捐赠的，不影响贪污罪、受贿罪的认定，但量刑时可以酌情考虑。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "既遂后赃款处分不影响第385条定罪成立。"⟩]
     methods := [.literal]
     conclusion := "受贿行为构成犯罪后，事后用于单位公务支出或社会捐赠不改变定罪结论，仅作酌定量刑情节。"
     scopeNote := "返回值表示受贿定罪在考量事后公务支出或捐赠事实后是否依然维持成立。"
     externalFacts := ["收受财物时是否已具备受贿故意并构成受贿，以及事后公务支出或社会捐赠去向。"] },
   fun f =>
     let _discretionaryLeniencyNote :=
       f.usedForUnitOfficialExpenditure.or f.donatedToSocialCharity
     f.briberyConstitutedAtReceipt⟩

/-- 《法释〔2016〕9号》第17条受贿并渎职数罪并罚核验事实。 -/
@[legal_model] structure BriberyMalfeasanceFacts where
  passiveBriberyConstituted : FactStatus
  malfeasanceCrimeConstituted : FactStatus
  specialStatutoryException : FactStatus

/-- 《法释〔2016〕9号》第17条同时构成受贿罪与渎职犯罪时的数罪并罚判定模型。 -/
@[legal_model] def passiveBriberyConcurrentMalfeasance :
    LegalModel (BriberyMalfeasanceFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 17, "1"⟩,
        "国家工作人员利用职务上的便利，收受他人财物，为他人谋取利益，同时构成受贿罪和刑法分则第三章第三节、第九章规定的渎职犯罪的，除刑法另有规定外，以受贿罪和渎职犯罪数罪并罚。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "受贿罪与渎职罪并罚之前置受贿构成。"⟩]
     methods := [.literal, .systematic]
     conclusion := "同时构成受贿罪与分则第三章第三节或第九章渎职犯罪，且无刑法特别例外规定（如第399条第4款择一重罪）时，实行数罪并罚。"
     scopeNote := "刑法另有特别从一重处断规定（`specialStatutoryException = .established`）时排除一般数罪并罚规则。"
     externalFacts := ["受贿罪是否成立、相关渎职罪是否成立、是否命中刑法分则特别竞合除外规定。"] },
   fun f =>
     f.passiveBriberyConstituted.and
       (f.malfeasanceCrimeConstituted.and f.specialStatutoryException.not)⟩

/-- 第385条、第386条结合《法释〔2016〕9号》第1至3条的受贿罪综合核验事实（金额单位：分）。 -/
@[legal_model] structure PassiveBriberyFacts where
  stateFunctionary : FactStatus
  usesOfficialConvenience : FactStatus
  isSolicitation : FactStatus
  illegalReceipt : FactStatus
  benefitForOthers : FactStatus
  inEconomicDealings : FactStatus
  violatesStateRegulations : FactStatus
  kickbackBelongsToIndividual : FactStatus
  amountFen : Nat
  aggravatingPlot : BribeAggravatingPlot → FactStatus
  causesEspeciallyHugeNationalPeopleLoss : FactStatus

@[legal_auxiliary "汇总《法释〔2016〕9号》第1条第3款受贿八项加重情节（若为索贿且多次索贿确立则包含在内）"]
private def anyBribeAggravatingPlot (plot : BribeAggravatingPlot → FactStatus) : FactStatus :=
  anyStatus [
    plot .priorPartyOrAdminDiscipline,
    plot .priorIntentionalCrimeProsecution,
    plot .proceedsUsedForIllegalActivity,
    plot .refusesDisclosureBlockingRecovery,
    plot .adverseImpactOrSeriousConsequences,
    plot .repeatedSolicitation,
    plot .illegitimateBenefitCausingPublicLoss,
    plot .promotionOrPostAdjustment]

@[legal_auxiliary "第385条第1款与第2款受贿行为模式三分支合成：索贿无需谋利、非法收受须谋利、经济往来违规回扣手续费归个人所有"]
private def passiveBriberyConductCore (f : PassiveBriberyFacts) : FactStatus :=
  let solicitProng := f.usesOfficialConvenience.and f.isSolicitation
  let receiptProng := f.usesOfficialConvenience.and (f.illegalReceipt.and f.benefitForOthers)
  let kickbackProng :=
    f.inEconomicDealings.and
      (f.violatesStateRegulations.and f.kickbackBelongsToIndividual)
  f.stateFunctionary.and (solicitProng.or (receiptProng.or kickbackProng))

/-- 第385条、第386条转引第383条第1款并结合《法释〔2016〕9号》第1至3条的受贿罪定罪与四档量刑判定模型：
- 第一档（`largeOrSerious`）：`3_000_000`分（3万元）以上，或`1_000_000`分（1万元）以上且具八项加重情节之一；
- 第二档（`hugeOrSerious`）：`20_000_000`分（20万元）以上，或`10_000_000`分（10万元）以上且具八项加重情节之一；
- 第三档（`especiallyHugeOrSerious`）：`300_000_000`分（300万元）以上，或`150_000_000`分（150万元）以上且具八项加重情节之一（未同时触发第四档）；
- 第四档（`especiallyHugeWithExtremeLoss`）：数额特别巨大（`300_000_000`分以上）并使国家和人民利益遭受特别重大损失。 -/
@[legal_model] def art385PassiveBriberyEvaluation :
    LegalModel (PassiveBriberyFacts → FactStatus × Option PassiveBriberyTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
        "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "2"⟩,
         "国家工作人员在经济往来中，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，以受贿论处。"⟩,
        .relatedProvision, "经济往来回扣、手续费归个人所有的以受贿论处。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "转引第383条量刑阶梯并规定索贿从重。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.3"⟩,
         "（三）贪污数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；数额特别巨大，并使国家和人民利益遭受特别重大损失的，处无期徒刑或者死刑，并处没收财产。"⟩,
        .relatedProvision, "第383条第1款第3项后段区分出无期或死刑的第四档要件。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "1"⟩,
         "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .authoritativeInterpretation, "受贿数额较大起点3万元（3_000_000分）。"⟩,
       ⟨bribeAggravatingPlots.reading.source,
        .authoritativeInterpretation, "其他较重情节起点1万元（1_000_000分）加八项情节之一。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 2, "1"⟩,
         "贪污或者受贿数额在二十万元以上不满三百万元的，应当认定为刑法第三百八十三条第一款规定的“数额巨大”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "受贿数额巨大起点20万元（20_000_000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 2, "3"⟩,
         "受贿数额在十万元以上不满二十万元，具有本解释第一条第三款规定的情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他严重情节”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "其他严重情节起点10万元（10_000_000分）加八项情节之一。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 3, "1"⟩,
         "贪污或者受贿数额在三百万元以上的，应当认定为刑法第三百八十三条第一款规定的“数额特别巨大”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "受贿数额特别巨大起点300万元（300_000_000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 3, "3"⟩,
         "受贿数额在一百五十万元以上不满三百万元，具有本解释第一条第三款规定的情形之一的，应当认定为刑法第三百八十三条第一款规定的“其他特别严重情节”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "其他特别严重情节起点150万元（150_000_000分）加八项情节之一。"⟩]
     methods := [.literal, .systematic]
     conclusion := "准确刻画索贿（无需谋利）与收受（必须谋利）的入罪不对称，并按3万/20万/300万元纯数额轨道及1万/10万/150万元情节轨道分层落入四档量刑阶梯。"
     scopeNote := "第四档要求数额特别巨大（300_000_000分以上）且使国家和人民利益遭受特别重大损失。"
     externalFacts := ["国家工作人员身份、职务便利、索贿或收受方式、谋利要件、经济往来回扣归属、受贿数额（分）及八项加重情节与特别重大损失事实。"] },
   fun f =>
     let core := passiveBriberyConductCore f
     let plot := anyBribeAggravatingPlot f.aggravatingPlot
     let reachesEntry :=
       (atLeastStatus 3_000_000 f.amountFen).or
         ((atLeastStatus 1_000_000 f.amountFen).and plot)
     let reachesTier2 :=
       (atLeastStatus 20_000_000 f.amountFen).or
         ((atLeastStatus 10_000_000 f.amountFen).and plot)
     let reachesTier3 :=
       (atLeastStatus 300_000_000 f.amountFen).or
         ((atLeastStatus 150_000_000 f.amountFen).and plot)
     let reachesTier4 :=
       (atLeastStatus 300_000_000 f.amountFen).and f.causesEspeciallyHugeNationalPeopleLoss
     layered4 (core.and reachesEntry) reachesTier4 reachesTier3 reachesTier2
       .especiallyHugeWithExtremeLoss .especiallyHugeOrSerious .hugeOrSerious .largeOrSerious⟩

/-- 第386条后段“索贿的从重处罚”法定从重触发判定模型。 -/
@[legal_model] def solicitationMandatoryHeavierPunishment :
    LegalModel (PassiveBriberyFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
        "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "索取他人财物构成受贿罪的前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员利用职务便利实施索贿并构成受贿罪的，触发第386条法定从重处罚。"
     scopeNote := "从重处罚在所命中的法定刑幅度内从重裁量；若属多次索贿同时可作为降槛升档情节，具体禁止重复评价尺度由审判裁量把握。" },
   fun f =>
     (art385PassiveBriberyEvaluation.expected f).1.and
       (f.usesOfficialConvenience.and f.isSolicitation)⟩

/-- 主刑自由刑边界记录：包含有期徒刑最低月数、有期徒刑最高月数（`none`表示无有期徒刑选项，仅适用无期或死刑）、是否可判无期徒刑、是否可判死刑。 -/
@[legal_model] structure CustodialBounds where
  minFixedMonths : Nat
  maxFixedMonths : Option Nat
  allowsLife : Bool
  allowsDeath : Bool
  deriving DecidableEq, Repr

/-- 第386条转引第383条第1款（结合总则第45条第1款单罪有期徒刑15年即180个月上限）的受贿罪各档自由刑法定边界。 -/
@[legal_model] def passiveBriberyCustodialBounds :
    LegalModel (PassiveBriberyTier → CustodialBounds) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
        "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.1"⟩,
         "（一）贪污数额较大或者有其他较重情节的，处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .relatedProvision, "第一档有期徒刑上限36个月（或拘役）。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.2"⟩,
         "（二）贪污数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .relatedProvision, "第二档有期徒刑36至120个月。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "1.3"⟩,
         "（三）贪污数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；数额特别巨大，并使国家和人民利益遭受特别重大损失的，处无期徒刑或者死刑，并处没收财产。"⟩,
        .relatedProvision, "第三档有期徒刑120至180个月或无期徒刑；第四档无期徒刑或死刑。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 45, "1"⟩,
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。"⟩,
        .relatedProvision, "单罪有期徒刑上限15年（180个月）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "受贿罪四档主刑分别为36个月以下（含拘役）、36至120个月、120至180个月或无期徒刑、无期徒刑或死刑。"
     scopeNote := "第一档含拘役故最低有期月数下界记0；并处罚金或没收财产另计。"
     assumptions := ["1年折算为12个月。"] },
   fun
   | .largeOrSerious => ⟨0, some 36, false, false⟩
   | .hugeOrSerious => ⟨36, some 120, false, false⟩
   | .especiallyHugeOrSerious => ⟨120, some 180, true, false⟩
   | .especiallyHugeWithExtremeLoss => ⟨0, none, true, true⟩⟩

/-- 《法释〔2016〕9号》第4条结合《刑法》第383条第4款的受贿罪死刑适用与终身监禁三种裁断形态。 -/
@[legal_model, legal_non_action] inductive DeathSentenceModality where
  | immediateDeath
  | suspendedDeathTwoYears
  | suspendedDeathWithLifetimeImprisonment
  deriving DecidableEq, Repr

@[legal_model] def passiveBriberyDeathSentenceRegimes :
    LegalModel (List DeathSentenceModality) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "1"⟩,
        "贪污、受贿数额特别巨大，犯罪情节特别严重、社会影响特别恶劣、给国家和人民利益造成特别重大损失的，可以判处死刑。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 4, "2"⟩,
         "符合前款规定的情形，但具有自首，立功，如实供述自己罪行、真诚悔罪、积极退赃，或者避免、减少损害结果的发生等情节，不是必须立即执行的，可以判处死刑缓期二年执行。"⟩,
        .authoritativeInterpretation, "具有法定或酌定从宽情节非必须立即执行时判处死缓。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 4, "3"⟩,
         "符合第一款规定情形的，根据犯罪情节等情况可以判处死刑缓期二年执行，同时裁判决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .authoritativeInterpretation, "死缓期满减为无期徒刑后终身监禁不得减刑、假释。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "4"⟩,
         "犯第一款罪，有第三项规定情形被判处死刑缓期执行的，人民法院根据犯罪情节等情况可以同时决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .relatedProvision, "第383条第4款终身监禁母法依据（经第386条适用于受贿罪）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "满足第4条第1款死刑适用前提时，区分死刑立即执行、普通死刑缓期二年执行、死缓并决定减为无期后终身监禁三类裁量结果。"
     scopeNote := "不满足第4条第1款四项累积前提时不得适用死刑（含死缓及终身监禁）。" },
   [.immediateDeath, .suspendedDeathTwoYears, .suspendedDeathWithLifetimeImprisonment]⟩

@[legal_model] def passiveBriberyDeathSentenceRegimeTerms :
    LegalModel.EnumerationMapping passiveBriberyDeathSentenceRegimes where
  entries := [
    ("可以判处死刑", [.immediateDeath]),
    ("可以判处死刑缓期二年执行", [.suspendedDeathTwoYears]),
    ("终身监禁，不得减刑、假释", [.suspendedDeathWithLifetimeImprisonment])]

/-- 《法释〔2016〕9号》第4条死刑、死缓与终身监禁核验事实。 -/
@[legal_model] structure DeathPenaltyFacts where
  amountFen : Nat
  plotEspeciallySerious : Bool
  socialImpactEspeciallyVile : Bool
  lossEspeciallyHuge : Bool
  notRequiringImmediateExecution : Bool
  warrantsLifetimeImprisonment : Bool

/-- 《法释〔2016〕9号》第4条第1至3款受贿罪死刑、死缓及终身监禁判定模型。 -/
@[legal_model] def evaluatePassiveBriberyDeathModality :
    LegalModel (DeathPenaltyFacts → Option DeathSentenceModality) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 4, "2"⟩,
        "符合前款规定的情形，但具有自首，立功，如实供述自己罪行、真诚悔罪、积极退赃，或者避免、减少损害结果的发生等情节，不是必须立即执行的，可以判处死刑缓期二年执行。"⟩
     supporting := [
       ⟨passiveBriberyDeathSentenceRegimes.reading.source,
        .authoritativeInterpretation, "第4条第1款数额特别巨大加三项特别要件前提。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 4, "3"⟩,
         "符合第一款规定情形的，根据犯罪情节等情况可以判处死刑缓期二年执行，同时裁判决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .authoritativeInterpretation, "第4条第3款终身监禁附加决定。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 383, "4"⟩,
         "犯第一款罪，有第三项规定情形被判处死刑缓期执行的，人民法院根据犯罪情节等情况可以同时决定在其死刑缓期执行二年期满依法减为无期徒刑后，终身监禁，不得减刑、假释。"⟩,
        .relatedProvision, "终身监禁必须以符合死刑适用条件而判处死缓为前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须同时满足数额达300_000_000分（300万元）以上、犯罪情节特别严重、社会影响特别恶劣、给国家和人民利益造成特别重大损失四项前提；非必须立即执行时判处死缓（其中情节需要终身监禁的附加终身监禁），否则进入死刑立即执行候选。"
     scopeNote := "仅核验死刑（含死缓与终身监禁）的法定准入结构，不替代合议庭裁量。" },
   fun f =>
     if 300_000_000 ≤ f.amountFen && f.plotEspeciallySerious &&
        f.socialImpactEspeciallyVile && f.lossEspeciallyHuge then
       if f.notRequiringImmediateExecution then
         if f.warrantsLifetimeImprisonment then
           some .suspendedDeathWithLifetimeImprisonment
         else
           some .suspendedDeathTwoYears
       else
         some .immediateDeath
     else
       none⟩

/-- **定理1**：《法释〔2016〕9号》第13条“为他人谋取利益”成立的充要条件（含下属或被管理人员3万元以上可能影响职权行使的拟制承诺）。 -/
theorem benefitForOthers_established_iff (f : BenefitSeekingFacts) :
    benefitForOthersEstablished.expected f = .established ↔
      f.actualOrPromised = .established ∨
      f.knowingSpecificRequest = .established ∨
      f.postFactoForOfficialAct = .established ∨
      (f.fromSubordinateOrRegulated = .established ∧
       f.mayAffectOfficialPower = .established ∧
       3_000_000 ≤ f.subordinateGiftFen) := by
  unfold benefitForOthersEstablished
  dsimp only
  simp only [either, FactStatus.and_eq_established_iff, (atLeastStatus_iff _ _).1]

/-- **定理2**：《法释〔2016〕9号》第13条第2款下属/被管理人员财物拟制承诺的`2_999_999`分与`3_000_000`分精确边界及双前提必要性。 -/
theorem subordinateGift_deemedPromise_fen_boundary :
    let mkSub := fun (sub affect : FactStatus) (fen : Nat) =>
      benefitForOthersEstablished.expected ⟨.negated, .negated, .negated, sub, affect, fen⟩
    mkSub .established .established 2_999_999 = .negated ∧
    mkSub .established .established 3_000_000 = .established ∧
    mkSub .negated .established 3_000_000 = .negated ∧
    mkSub .established .negated 3_000_000 = .negated := by
  decide

/-- **定理3（索贿 vs 非法收受构成要件不对称定理）**：
在无为他人谋取利益（`benefitForOthers = .negated`）且非经济回扣（`kickbackBelongsToIndividual = .negated`）的任意达标受贿数额（`3_000_000 ≤ amountFen`）下，
国家工作人员利用职务便利**索取他人财物**即成立受贿罪（`.established`），而单纯**非法收受他人财物**则不成立受贿罪（`.negated`）。 -/
theorem art385_solicitation_vs_receipt_asymmetry (amountFen : Nat)
    (hAmt : 3_000_000 ≤ amountFen)
    (plot : BribeAggravatingPlot → FactStatus) :
    let base : PassiveBriberyFacts := {
      stateFunctionary := .established
      usesOfficialConvenience := .established
      isSolicitation := .negated
      illegalReceipt := .negated
      benefitForOthers := .negated
      inEconomicDealings := .negated
      violatesStateRegulations := .negated
      kickbackBelongsToIndividual := .negated
      amountFen := amountFen
      aggravatingPlot := plot
      causesEspeciallyHugeNationalPeopleLoss := .negated
    }
    (art385PassiveBriberyEvaluation.expected { base with isSolicitation := .established }).1 = .established ∧
    (art385PassiveBriberyEvaluation.expected { base with illegalReceipt := .established }).1 = .negated := by
  have hAt3m : atLeastStatus 3_000_000 amountFen = .established :=
    (atLeastStatus_iff 3_000_000 amountFen).1.mpr hAmt
  constructor
  · unfold art385PassiveBriberyEvaluation passiveBriberyConductCore
    dsimp only
    rw [layered4_fst, hAt3m]
    cases anyBribeAggravatingPlot plot <;> cases atLeastStatus 1_000_000 amountFen <;> rfl
  · unfold art385PassiveBriberyEvaluation passiveBriberyConductCore
    dsimp only
    rw [layered4_fst]
    cases anyBribeAggravatingPlot plot <;> cases atLeastStatus 1_000_000 amountFen <;>
      cases atLeastStatus 3_000_000 amountFen <;> rfl

/-- **定理4**：第385条第2款经济往来违规收受回扣、手续费归个人所有的定罪充要条件（无需另证第1款索贿或一般收受请托）。 -/
theorem art385_personalKickback_convicted_iff
    (sf inEcon violPers indiv : FactStatus) (amountFen : Nat)
    (hAmt : 3_000_000 ≤ amountFen) :
    let f : PassiveBriberyFacts := {
      stateFunctionary := sf
      usesOfficialConvenience := .negated
      isSolicitation := .negated
      illegalReceipt := .negated
      benefitForOthers := .negated
      inEconomicDealings := inEcon
      violatesStateRegulations := violPers
      kickbackBelongsToIndividual := indiv
      amountFen := amountFen
      aggravatingPlot := fun _ => .negated
      causesEspeciallyHugeNationalPeopleLoss := .negated
    }
    (art385PassiveBriberyEvaluation.expected f).1 = .established ↔
      sf = .established ∧ inEcon = .established ∧
      violPers = .established ∧ indiv = .established := by
  intro f
  have hAt3m : atLeastStatus 3_000_000 amountFen = .established :=
    (atLeastStatus_iff 3_000_000 amountFen).1.mpr hAmt
  unfold art385PassiveBriberyEvaluation passiveBriberyConductCore anyBribeAggravatingPlot
  dsimp only [f]
  rw [layered4_fst, hAt3m]
  cases sf <;> cases inEcon <;> cases violPers <;> cases indiv <;>
    cases atLeastStatus 1_000_000 amountFen <;> decide

/-- **定理5**：《法释〔2016〕9号》第15条第2款受请托前收受财物并入受贿总额的`1_000_000`分（1万元）充要分界与`±1`分边界。 -/
theorem cumulativeBribeAmount_preRequest_threshold_iff (preFen postFen : Nat) :
    (1_000_000 ≤ preFen → cumulativeBribeAmountFen.expected preFen postFen = preFen + postFen) ∧
    (preFen < 1_000_000 → cumulativeBribeAmountFen.expected preFen postFen = postFen) ∧
    cumulativeBribeAmountFen.expected 999_999 2_500_000 = 2_500_000 ∧
    cumulativeBribeAmountFen.expected 1_000_000 2_500_000 = 3_500_000 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro h
    unfold cumulativeBribeAmountFen
    dsimp only
    simp [h]
  · intro h
    unfold cumulativeBribeAmountFen
    dsimp only
    have hnot : ¬(1_000_000 ≤ preFen) := by omega
    simp [hnot]

/-- **定理6**：2026年《贪污贿赂解释（二）》第15条以单位名义收受财物的穿刺定理——
具有个人非法占有目的或财物归个人所有时严格定第385条个人受贿罪（排除第387条单位受贿罪），二者均否定且满足单位受贿要件时方归入第387条。 -/
theorem unitNamedReceipt_routes_to_art385_iff (f : UnitNamedReceiptFacts) :
    (routeUnitNamedReceipt.expected f = (.established, some .art385PersonalBribery) ↔
      f.stateFunctionaryUsingOffice = .established ∧
      f.receivedInUnitName = .established ∧
      f.solicitedOrBenefitEstablished = .established ∧
      (f.personalPossessionPurpose = .established ∨ f.proceedsBelongToIndividual = .established) ∧
      f.meetsPersonalBriberyThreshold = .established) ∧
    (routeUnitNamedReceipt.expected f = (.established, some .art387UnitBribery) ↔
      f.qualifyingStateUnit = .established ∧
      f.receivedInUnitName = .established ∧
      f.solicitedOrBenefitEstablished = .established ∧
      f.personalPossessionPurpose = .negated ∧
      f.proceedsBelongToIndividual = .negated ∧
      f.meetsUnitBriberySeriousThreshold = .established) := by
  rcases f with ⟨sf, qu, uName, solBen, pPurp, pOwn, pThr, uThr⟩
  unfold routeUnitNamedReceipt
  dsimp only
  have hMatchEst : ∀ x : FactStatus,
      (match x with
       | .established => (FactStatus.established, some UnitNameBribeCharge.art385PersonalBribery)
       | .negated => (.negated, none)
       | .undetermined => (.undetermined, none)) = (.established, some .art385PersonalBribery) ↔
      x = .established := by
    intro x; cases x <;> decide
  have hMatchUnit : ∀ x : FactStatus,
      (match x with
       | .established => (FactStatus.established, some UnitNameBribeCharge.art387UnitBribery)
       | .negated => (.negated, none)
       | .undetermined => (.undetermined, none)) = (.established, some .art387UnitBribery) ↔
      x = .established := by
    intro x; cases x <;> decide
  constructor
  · cases pPurp <;> cases pOwn <;>
      simp [FactStatus.or, hMatchEst, FactStatus.and_eq_established_iff] <;>
      split <;> decide
  · cases pPurp <;> cases pOwn <;>
      simp [FactStatus.or, FactStatus.not, hMatchUnit, FactStatus.and_eq_established_iff] <;>
      split <;> decide

/-- **定理7**：《法释〔2016〕9号》第16条特定关系人知情未退还上交的受贿故意充要条件，以及事后用于公务支出或社会捐赠不阻却定罪恒等式。 -/
theorem specificRelatedPerson_intent_and_postDisposal_nonExclusion
    (sr : SpecificRelatedReceiptFacts) (pd : PostReceiptDisposalFacts) :
    (specificRelatedPersonBriberyIntent.expected sr = .established ↔
      sr.conspiredJointlyUsingOffice = .established ∨
      (sr.relatedPersonSolicitedOrReceived = .established ∧
       sr.stateFunctionaryKnew = .established ∧
       sr.returnedOrTurnedIn = .negated)) ∧
    postReceiptDisposalDoesNotExcludeBribery.expected pd = pd.briberyConstitutedAtReceipt := by
  constructor
  · unfold specificRelatedPersonBriberyIntent
    dsimp only
    simp only [either, FactStatus.and_eq_established_iff, (negative _).1]
  · rfl

/-- **定理8**：《法释〔2016〕9号》第17条同时构成受贿罪与渎职犯罪时实行数罪并罚的充要条件。 -/
theorem passiveBribery_concurrentMalfeasance_cumulative_iff (f : BriberyMalfeasanceFacts) :
    passiveBriberyConcurrentMalfeasance.expected f = .established ↔
      f.passiveBriberyConstituted = .established ∧
      f.malfeasanceCrimeConstituted = .established ∧
      f.specialStatutoryException = .negated := by
  unfold passiveBriberyConcurrentMalfeasance
  dsimp only
  simp only [FactStatus.and_eq_established_iff, (negative _).1]

/-- **定理12**：第385条、第386条（转引第383条第1款）结合《法释〔2016〕9号》第1至3条的受贿罪四档量刑精确充要刻画。 -/
theorem art385_386_tier_characterization_iff (f : PassiveBriberyFacts)
    (hPlotDet : ∀ p, f.aggravatingPlot p ≠ .undetermined)
    (hLossDet : f.causesEspeciallyHugeNationalPeopleLoss ≠ .undetermined) :
    let hasPlot := ∃ p, f.aggravatingPlot p = .established
    (art385PassiveBriberyEvaluation.expected f = (.established, some .largeOrSerious) ↔
      passiveBriberyConductCore f = .established ∧
      (3_000_000 ≤ f.amountFen ∨ (1_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
      f.amountFen < 20_000_000 ∧
      ¬(10_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
    (art385PassiveBriberyEvaluation.expected f = (.established, some .hugeOrSerious) ↔
      passiveBriberyConductCore f = .established ∧
      (20_000_000 ≤ f.amountFen ∨ (10_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
      f.amountFen < 300_000_000 ∧
      ¬(150_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
    (art385PassiveBriberyEvaluation.expected f = (.established, some .especiallyHugeOrSerious) ↔
      passiveBriberyConductCore f = .established ∧
      (300_000_000 ≤ f.amountFen ∨ (150_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
      ¬(300_000_000 ≤ f.amountFen ∧ f.causesEspeciallyHugeNationalPeopleLoss = .established)) ∧
    (art385PassiveBriberyEvaluation.expected f =
        (.established, some .especiallyHugeWithExtremeLoss) ↔
      passiveBriberyConductCore f = .established ∧
      300_000_000 ≤ f.amountFen ∧
      f.causesEspeciallyHugeNationalPeopleLoss = .established) := by
  intro hasPlot
  have hPlotE : anyBribeAggravatingPlot f.aggravatingPlot = .established ↔ hasPlot := by
    unfold anyBribeAggravatingPlot
    rw [anyStatus_established_iff]
    constructor
    · rintro ⟨x, hx, hxe⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, hxe⟩
    · rintro ⟨p, hp⟩
      cases p <;> exact ⟨_, by simp, hp⟩
  have hPlotN : anyBribeAggravatingPlot f.aggravatingPlot = .negated ↔ ¬hasPlot := by
    unfold anyBribeAggravatingPlot
    rw [anyStatus_negated_iff]
    constructor
    · intro h ⟨p, hp⟩
      have hmem : f.aggravatingPlot p ∈ [
          f.aggravatingPlot .priorPartyOrAdminDiscipline,
          f.aggravatingPlot .priorIntentionalCrimeProsecution,
          f.aggravatingPlot .proceedsUsedForIllegalActivity,
          f.aggravatingPlot .refusesDisclosureBlockingRecovery,
          f.aggravatingPlot .adverseImpactOrSeriousConsequences,
          f.aggravatingPlot .repeatedSolicitation,
          f.aggravatingPlot .illegitimateBenefitCausingPublicLoss,
          f.aggravatingPlot .promotionOrPostAdjustment] := by
        cases p <;> simp
      have hn := h _ hmem
      rw [hp] at hn
      exact absurd hn (by decide)
    · intro hnh x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rename_i _
        rcases h : f.aggravatingPlot _ with _ | _ | _
        · exact False.elim (hnh ⟨_, h⟩)
        · rfl
        · exact False.elim (hPlotDet _ h)
  have hLossN : f.causesEspeciallyHugeNationalPeopleLoss = .negated ↔
      f.causesEspeciallyHugeNationalPeopleLoss ≠ .established := by
    cases h : f.causesEspeciallyHugeNationalPeopleLoss with
    | established => simp
    | negated => simp
    | undetermined => exact False.elim (hLossDet h)
  have hL := layered4_tiers_iff
    ((passiveBriberyConductCore f).and
      ((atLeastStatus 3_000_000 f.amountFen).or
        ((atLeastStatus 1_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot))))
    ((atLeastStatus 300_000_000 f.amountFen).and f.causesEspeciallyHugeNationalPeopleLoss)
    ((atLeastStatus 300_000_000 f.amountFen).or
      ((atLeastStatus 150_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot)))
    ((atLeastStatus 20_000_000 f.amountFen).or
      ((atLeastStatus 10_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot)))
    PassiveBriberyTier.especiallyHugeWithExtremeLoss
    PassiveBriberyTier.especiallyHugeOrSerious
    PassiveBriberyTier.hugeOrSerious
    PassiveBriberyTier.largeOrSerious
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAndNeg : ∀ (a b : FactStatus),
      a ≠ .undetermined → b ≠ .undetermined →
      (a.and b = .negated ↔ ¬(a = .established ∧ b = .established)) := by
    intro a b ha hb
    cases a <;> cases b <;> first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | decide
  have hAtDet : ∀ t, atLeastStatus t f.amountFen ≠ .undetermined := by
    intro t; unfold atLeastStatus; split <;> decide
  have hPlotNotUndet : anyBribeAggravatingPlot f.aggravatingPlot ≠ .undetermined := by
    by_cases hp : hasPlot
    · rw [hPlotE.mpr hp]; decide
    · rw [hPlotN.mpr hp]; decide
  unfold art385PassiveBriberyEvaluation
  dsimp only
  rcases hL with ⟨h4, h3, h2, h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    simp only [FactStatus.and_eq_established_iff, either, neither,
      hAndNeg _ _ (hAtDet _) hLossDet,
      hAndNeg _ _ (hAtDet _) hPlotNotUndet,
      (atLeastStatus_iff _ _).1, (atLeastStatus_iff _ _).2, hPlotE]
    constructor
    · rintro ⟨⟨hc, he⟩, _, ⟨_, _⟩, ⟨hlt20, hno10⟩⟩
      exact ⟨hc, he, hlt20, hno10⟩
    · rintro ⟨hc, he, hlt20, hno10⟩
      refine ⟨⟨hc, he⟩, ?_, ⟨by omega, ?_⟩, ⟨hlt20, hno10⟩⟩
      · rintro ⟨h300, _⟩; omega
      · rintro ⟨h150, hp⟩; exact hno10 ⟨by omega, hp⟩
  · rw [h2]
    simp only [FactStatus.and_eq_established_iff, either, neither,
      hAndNeg _ _ (hAtDet _) hLossDet,
      hAndNeg _ _ (hAtDet _) hPlotNotUndet,
      (atLeastStatus_iff _ _).1, (atLeastStatus_iff _ _).2, hPlotE]
    constructor
    · rintro ⟨⟨hc, _⟩, _, ⟨hlt300, hno150⟩, ht2⟩
      exact ⟨hc, ht2, hlt300, hno150⟩
    · rintro ⟨hc, ht2, hlt300, hno150⟩
      have he : 3_000_000 ≤ f.amountFen ∨ 1_000_000 ≤ f.amountFen ∧ hasPlot := by
        rcases ht2 with h20 | ⟨h10, hp⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hp⟩
      refine ⟨⟨hc, he⟩, ?_, ⟨hlt300, hno150⟩, ht2⟩
      rintro ⟨h300, _⟩; omega
  · rw [h3]
    simp only [FactStatus.and_eq_established_iff, either,
      hAndNeg _ _ (hAtDet _) hLossDet,
      (atLeastStatus_iff _ _).1, hPlotE]
    constructor
    · rintro ⟨⟨hc, _⟩, hno4, ht3⟩
      exact ⟨hc, ht3, hno4⟩
    · rintro ⟨hc, ht3, hno4⟩
      have he : 3_000_000 ≤ f.amountFen ∨ 1_000_000 ≤ f.amountFen ∧ hasPlot := by
        rcases ht3 with h300 | ⟨h150, hp⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hp⟩
      exact ⟨⟨hc, he⟩, hno4, ht3⟩
  · rw [h4]
    simp only [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1, hPlotE]
    constructor
    · rintro ⟨⟨hc, _⟩, h300, hloss⟩
      exact ⟨hc, h300, hloss⟩
    · rintro ⟨hc, h300, hloss⟩
      exact ⟨⟨hc, Or.inl (by omega)⟩, h300, hloss⟩

/-- **定理13（第386条索贿从重及多次索贿三档降槛升档定理）**：
1. 索贿法定从重处罚成立当且仅当受贿定罪成立且系利用职务便利实施索贿；
2. 多次索贿触发《法释〔2016〕9号》第1条第3款第1项，在`1_000_000`分（1万元）即入罪、在`10_000_000`分（10万元）即升入第二档（3至10年）、在`150_000_000`分（150万元）即升入第三档（10年以上或无期），而同等金额下无特殊情节的单次收受分别保持不入罪、第一档、第二档。 -/
theorem solicitation_heavierPunishment_and_repeated_reducedThresholds (f : PassiveBriberyFacts) :
    (solicitationMandatoryHeavierPunishment.expected f = .established ↔
      (art385PassiveBriberyEvaluation.expected f).1 = .established ∧
      f.usesOfficialConvenience = .established ∧
      f.isSolicitation = .established) ∧
    (let mkRepSolicit := fun (fen : Nat) =>
       art385PassiveBriberyEvaluation.expected {
         stateFunctionary := .established
         usesOfficialConvenience := .established
         isSolicitation := .established
         illegalReceipt := .negated
         benefitForOthers := .negated
         inEconomicDealings := .negated
         violatesStateRegulations := .negated
         kickbackBelongsToIndividual := .negated
         amountFen := fen
         aggravatingPlot := fun p => if p == .repeatedSolicitation then .established else .negated
         causesEspeciallyHugeNationalPeopleLoss := .negated
       }
     let mkPlainReceipt := fun (fen : Nat) =>
       art385PassiveBriberyEvaluation.expected {
         stateFunctionary := .established
         usesOfficialConvenience := .established
         isSolicitation := .negated
         illegalReceipt := .established
         benefitForOthers := .established
         inEconomicDealings := .negated
         violatesStateRegulations := .negated
         kickbackBelongsToIndividual := .negated
         amountFen := fen
         aggravatingPlot := fun _ => .negated
         causesEspeciallyHugeNationalPeopleLoss := .negated
       }
     mkRepSolicit 1_000_000 = (.established, some .largeOrSerious) ∧
     mkPlainReceipt 1_000_000 = (.negated, none) ∧
     mkRepSolicit 10_000_000 = (.established, some .hugeOrSerious) ∧
     mkPlainReceipt 10_000_000 = (.established, some .largeOrSerious) ∧
     mkRepSolicit 150_000_000 = (.established, some .especiallyHugeOrSerious) ∧
     mkPlainReceipt 150_000_000 = (.established, some .hugeOrSerious)) := by
  constructor
  · unfold solicitationMandatoryHeavierPunishment
    dsimp only
    simp only [FactStatus.and_eq_established_iff]
  · decide

@[legal_auxiliary "受贿罪定罪与四档量刑结果的序秩映射（0未入罪/未决，1定罪档位未决，2至5对应第一至四档），专供数额单调性定理陈述"]
private def passiveBriberyRank : FactStatus × Option PassiveBriberyTier → Nat
  | (.established, some .especiallyHugeWithExtremeLoss) => 5
  | (.established, some .especiallyHugeOrSerious) => 4
  | (.established, some .hugeOrSerious) => 3
  | (.established, some .largeOrSerious) => 2
  | (.established, none) => 1
  | _ => 0

@[legal_auxiliary "四档分层输出在各档触发条件均满足已查明单调关系时的序单调引理"]
private theorem layered4_passiveRank_mono
    (liabM liabN t4m t4n t3m t3n t2m t2n : FactStatus)
    (hL : DetStatusLe liabM liabN) (h4 : DetStatusLe t4m t4n)
    (h3 : DetStatusLe t3m t3n) (h2 : DetStatusLe t2m t2n) :
    passiveBriberyRank
      (layered4 liabM t4m t3m t2m
        .especiallyHugeWithExtremeLoss .especiallyHugeOrSerious .hugeOrSerious .largeOrSerious) ≤
    passiveBriberyRank
      (layered4 liabN t4n t3n t2n
        .especiallyHugeWithExtremeLoss .especiallyHugeOrSerious .hugeOrSerious .largeOrSerious) := by
  cases hL <;> cases h4 <;> cases h3 <;> cases h2 <;> decide

/-- **定理14（受贿数额全局单调非减定理）**：
在已查明的案情事实下，当受贿金额由`m`分递增至`n`分（`m ≤ n`）时，受贿罪的定罪与四档量刑序秩单调非减。 -/
theorem passiveBribery_amount_monotonic (f : PassiveBriberyFacts) (m n : Nat) (hmn : m ≤ n)
    (hCoreDet : passiveBriberyConductCore f ≠ .undetermined)
    (hPlotDet : anyBribeAggravatingPlot f.aggravatingPlot ≠ .undetermined)
    (hLossDet : f.causesEspeciallyHugeNationalPeopleLoss ≠ .undetermined) :
    passiveBriberyRank (art385PassiveBriberyEvaluation.expected { f with amountFen := m }) ≤
      passiveBriberyRank (art385PassiveBriberyEvaluation.expected { f with amountFen := n }) := by
  have hc := detStatusLe_refl (passiveBriberyConductCore f) hCoreDet
  have hp := detStatusLe_refl (anyBribeAggravatingPlot f.aggravatingPlot) hPlotDet
  have hl := detStatusLe_refl f.causesEspeciallyHugeNationalPeopleLoss hLossDet
  have h1 := (detStatusLe_or_and (detStatusLe_atLeast 3_000_000 m n hmn)
    (detStatusLe_or_and (detStatusLe_atLeast 1_000_000 m n hmn) hp).2).1
  have hLiab := (detStatusLe_or_and hc h1).2
  have h2 := (detStatusLe_or_and (detStatusLe_atLeast 20_000_000 m n hmn)
    (detStatusLe_or_and (detStatusLe_atLeast 10_000_000 m n hmn) hp).2).1
  have h3 := (detStatusLe_or_and (detStatusLe_atLeast 300_000_000 m n hmn)
    (detStatusLe_or_and (detStatusLe_atLeast 150_000_000 m n hmn) hp).2).1
  have h4 := (detStatusLe_or_and (detStatusLe_atLeast 300_000_000 m n hmn) hl).2
  unfold art385PassiveBriberyEvaluation
  dsimp only
  exact layered4_passiveRank_mono _ _ _ _ _ _ _ _ hLiab h4 h3 h2

/-- **定理15**：受贿罪在`1万 / 3万 / 10万 / 20万 / 150万 / 300万元`六个法定节点两侧的`±1`分精确边界以及四档主刑边界核验。 -/
theorem passiveBribery_all_fen_boundaries :
    let evalNoPlot := fun (fen : Nat) (loss : FactStatus) =>
      art385PassiveBriberyEvaluation.expected {
        stateFunctionary := .established
        usesOfficialConvenience := .established
        isSolicitation := .negated
        illegalReceipt := .established
        benefitForOthers := .established
        inEconomicDealings := .negated
        violatesStateRegulations := .negated
        kickbackBelongsToIndividual := .negated
        amountFen := fen
        aggravatingPlot := fun _ => .negated
        causesEspeciallyHugeNationalPeopleLoss := loss
      }
    let evalWithPlot := fun (fen : Nat) =>
      art385PassiveBriberyEvaluation.expected {
        stateFunctionary := .established
        usesOfficialConvenience := .established
        isSolicitation := .negated
        illegalReceipt := .established
        benefitForOthers := .established
        inEconomicDealings := .negated
        violatesStateRegulations := .negated
        kickbackBelongsToIndividual := .negated
        amountFen := fen
        aggravatingPlot := fun p => if p == .promotionOrPostAdjustment then .established else .negated
        causesEspeciallyHugeNationalPeopleLoss := .negated
      }
    evalWithPlot 999_999 = (.negated, none) ∧
    evalWithPlot 1_000_000 = (.established, some .largeOrSerious) ∧
    evalNoPlot 2_999_999 .negated = (.negated, none) ∧
    evalNoPlot 3_000_000 .negated = (.established, some .largeOrSerious) ∧
    evalWithPlot 9_999_999 = (.established, some .largeOrSerious) ∧
    evalWithPlot 10_000_000 = (.established, some .hugeOrSerious) ∧
    evalNoPlot 19_999_999 .negated = (.established, some .largeOrSerious) ∧
    evalNoPlot 20_000_000 .negated = (.established, some .hugeOrSerious) ∧
    evalWithPlot 149_999_999 = (.established, some .hugeOrSerious) ∧
    evalWithPlot 150_000_000 = (.established, some .especiallyHugeOrSerious) ∧
    evalNoPlot 299_999_999 .established = (.established, some .hugeOrSerious) ∧
    evalNoPlot 300_000_000 .negated = (.established, some .especiallyHugeOrSerious) ∧
    evalNoPlot 300_000_000 .established = (.established, some .especiallyHugeWithExtremeLoss) ∧
    passiveBriberyCustodialBounds.expected .largeOrSerious = ⟨0, some 36, false, false⟩ ∧
    passiveBriberyCustodialBounds.expected .hugeOrSerious = ⟨36, some 120, false, false⟩ ∧
    passiveBriberyCustodialBounds.expected .especiallyHugeOrSerious = ⟨120, some 180, true, false⟩ ∧
    passiveBriberyCustodialBounds.expected .especiallyHugeWithExtremeLoss = ⟨0, none, true, true⟩ := by
  decide

/-- **定理16**：《法释〔2016〕9号》第4条结合《刑法》第383条第4款死刑立即执行、死缓及终身监禁的充要分界与`299_999_999`分禁入边界。 -/
theorem passiveBribery_death_and_lifetimeImprisonment_iff (f : DeathPenaltyFacts) :
    (evaluatePassiveBriberyDeathModality.expected f = some .immediateDeath ↔
      300_000_000 ≤ f.amountFen ∧ f.plotEspeciallySerious = true ∧
      f.socialImpactEspeciallyVile = true ∧ f.lossEspeciallyHuge = true ∧
      f.notRequiringImmediateExecution = false) ∧
    (evaluatePassiveBriberyDeathModality.expected f = some .suspendedDeathTwoYears ↔
      300_000_000 ≤ f.amountFen ∧ f.plotEspeciallySerious = true ∧
      f.socialImpactEspeciallyVile = true ∧ f.lossEspeciallyHuge = true ∧
      f.notRequiringImmediateExecution = true ∧ f.warrantsLifetimeImprisonment = false) ∧
    (evaluatePassiveBriberyDeathModality.expected f =
        some .suspendedDeathWithLifetimeImprisonment ↔
      300_000_000 ≤ f.amountFen ∧ f.plotEspeciallySerious = true ∧
      f.socialImpactEspeciallyVile = true ∧ f.lossEspeciallyHuge = true ∧
      f.notRequiringImmediateExecution = true ∧ f.warrantsLifetimeImprisonment = true) ∧
    evaluatePassiveBriberyDeathModality.expected
      ⟨299_999_999, true, true, true, true, true⟩ = none := by
  rcases f with ⟨amt, pl, vi, lo, nimm, life⟩
  unfold evaluatePassiveBriberyDeathModality
  dsimp only
  by_cases h : 300_000_000 ≤ amt
  · cases pl <;> cases vi <;> cases lo <;> cases nimm <;> cases life <;> simp [h]
  · cases pl <;> cases vi <;> cases lo <;> cases nimm <;> cases life <;> simp [h]

/-! ## 二、2026《贪污贿赂解释（二）》第11条、第12条受贿数额微积分（股票股权预期收益 & 授意购买实际支付额覆盖价格认定） -/

/-- 2026年《贪污贿赂解释（二）》第11条第2款股票、股权预期收益型受贿数额核算输入（金额单位：分）。 -/
@[legal_model] structure EquityExpectedReturnFacts where
  realizedAtOutbreak : Bool
  realizedProfitFen : Nat
  marketPriceAtOutbreakFen : Nat
  paidPriceFen : Nat

/-- 2026年《贪污贿赂解释（二）》第11条第2款股票、股权预期收益受贿数额认定模型：
案发时已实际获利的按实际获利认定；案发时尚未实际获利的按案发时涉案资产市场价格与支付价格的溢价（`marketPriceAtOutbreakFen - paidPriceFen`）认定。 -/
@[legal_model] def equityExpectedReturnBribeFen :
    LegalModel (EquityExpectedReturnFacts → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 11, "2"⟩,
        "以收受股票、股权的预期收益作为贿赂形式，构成犯罪的，受贿数额按照案发时实际获利认定；案发时尚未实际获利的，受贿数额一般按照案发时涉案资产的市场价格与支付价格的溢价认定。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
           "2026-05-01", 11, "1"⟩,
         "受贿数额一般按照收受财物时的财物价值认定。"⟩,
        .authoritativeInterpretation, "第11条第1款一般财物收受时点价值基准与第2款预期收益案发时点规则对照。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "认定后的受贿所得数额导入第386条量刑评价。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以股票、股权预期收益受贿的，已实际获利取案发时实际获利额，未实际获利取案发市场价格减支付价格的非负溢价。"
     scopeNote := "市场价格不高于支付价格时自然数减法溢价为0分。" },
   fun f =>
     if f.realizedAtOutbreak then
       f.realizedProfitFen
     else
       f.marketPriceAtOutbreakFen - f.paidPriceFen⟩

/-- 2026年《贪污贿赂解释（二）》第12条第1款、第2款明文列举的五类特定贵重财物。 -/
@[legal_model, legal_non_action] inductive SpecificLuxuryCategory where
  | jewelry
  | jade
  | calligraphyAndPainting
  | watch
  | preciousMetal
  deriving DecidableEq, Repr

@[legal_model] def specificLuxuryCategories : LegalModel (List SpecificLuxuryCategory) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 12, "1"⟩,
        "对于真伪不明的财物和珠宝、玉石、字画、手表、贵重金属等特定财物，应当进行真伪鉴定。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
           "2026-05-01", 12, "2"⟩,
         "对于价值不明的财物，应当进行价格认定。对于珠宝、玉石、字画、手表、贵重金属等特定财物，一般应当进行价格认定，但是购买票据齐全，能够有效证明收受财物当时真实价格，行受贿双方无异议的，不作价格认定。"⟩,
        .authoritativeInterpretation, "同五类特定财物的价格认定一般义务与票据齐全无异议豁免。"⟩]
     methods := [.literal]
     conclusion := "珠宝、玉石、字画、手表、贵重金属五类特定财物属于真伪鉴定与价格认定的法定重点特定财物。"
     scopeNote := "原文“等特定财物”保留同类特定贵重财物空间。" },
   [.jewelry, .jade, .calligraphyAndPainting, .watch, .preciousMetal]⟩

@[legal_model] def specificLuxuryCategoryTerms :
    LegalModel.EnumerationMapping specificLuxuryCategories where
  entries := [
    ("珠宝", [.jewelry]),
    ("玉石", [.jade]),
    ("字画", [.calligraphyAndPainting]),
    ("手表", [.watch]),
    ("贵重金属", [.preciousMetal])]

/-- 2026年《贪污贿赂解释（二）》第12条第2款特定财物与价值不明财物价格认定程序门禁事实。 -/
@[legal_model] structure LuxuryAppraisalGateFacts where
  valueUncertain : FactStatus
  luxuryCategory : Option SpecificLuxuryCategory
  completePurchaseReceipts : FactStatus
  provesTruePriceAtReceipt : FactStatus
  bothPartiesNoObjection : FactStatus

/-- 2026年《贪污贿赂解释（二）》第12条第2款是否应当进行价格认定判定模型：
价值不明的财物应当进行价格认定；属于珠宝、玉石、字画、手表、贵重金属的特定财物一般应当进行价格认定，
但购买票据齐全、能有效证明收受当时真实价格且行受贿双方无异议的，不作价格认定。 -/
@[legal_model] def luxuryRequiresPriceAppraisal :
    LegalModel (LuxuryAppraisalGateFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 12, "2"⟩,
        "对于价值不明的财物，应当进行价格认定。对于珠宝、玉石、字画、手表、贵重金属等特定财物，一般应当进行价格认定，但是购买票据齐全，能够有效证明收受财物当时真实价格，行受贿双方无异议的，不作价格认定。"⟩
     supporting := [
       ⟨specificLuxuryCategories.reading.source,
        .authoritativeInterpretation, "五类特定财物先经真伪鉴定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "价值不明财物直接触发价格认定；价值非不明但属五类特定贵重财物时，须同时满足票据齐全、有效证明收受时真实价格、行受贿双方无异议三项条件方可豁免价格认定。"
     scopeNote := "既非价值不明亦非特定贵重财物的一般财物不在此强制价格认定范围内。"
     externalFacts := ["财物价值是否不明、是否属五类特定财物、购买票据完整性、证明效力及行受贿双方是否有异议。"] },
   fun f =>
     let receiptExemption :=
       f.completePurchaseReceipts.and
         (f.provesTruePriceAtReceipt.and f.bothPartiesNoObjection)
     let luxuryTrigger : FactStatus :=
       match f.luxuryCategory with
       | some _ => receiptExemption.not
       | none => .negated
     f.valueUncertain.or luxuryTrigger⟩

/-- 2026年《贪污贿赂解释（二）》第11条第1款、第12条第3款财物受贿数额核定输入（金额单位：分）。 -/
@[legal_model] structure BribeItemValuationFacts where
  underwentPriceAppraisal : Bool
  purchasedPerRecipientInstruction : Bool
  valueAtReceiptFen : Nat
  appraisedPriceFen : Nat
  actualPurchasePaidFen : Nat

/-- 2026年《贪污贿赂解释（二）》第12条第3款结合第11条第1款受贿财物数额认定模型：
经过价格认定的财物，一般以认定价格（`appraisedPriceFen`）认定受贿数额；
**但是行贿人按照受贿人授意购买特定物品后给予受贿人的，应当以行贿人实际支付的购买金额（`actualPurchasePaidFen`）认定受贿数额**；
未经价格认定的（含第12条第2款票据齐全无异议豁免或第11条第1款一般财物），按收受财物时的真实价值（`valueAtReceiptFen`）认定。 -/
@[legal_model] def bribeItemRecognizedAmountFen :
    LegalModel (BribeItemValuationFacts → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 12, "3"⟩,
        "经过价格认定的财物，一般以认定价格认定受贿数额，但是行贿人按照受贿人授意购买特定物品后给予受贿人的，应当以行贿人实际支付的购买金额认定受贿数额。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
           "2026-05-01", 11, "1"⟩,
         "受贿数额一般按照收受财物时的财物价值认定。"⟩,
        .authoritativeInterpretation, "未经价格认定的一般财物按收受时财物价值认定。"⟩,
       ⟨luxuryRequiresPriceAppraisal.reading.source,
        .authoritativeInterpretation, "票据齐全无异议不作价格认定时按收受当时真实价格核定。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "认定的受贿数额决定第386条转引第383条的量刑档位。"⟩]
     methods := [.literal, .systematic]
     conclusion := "经价格认定的特定物品，只要系受贿人授意行贿人购买特定物品后给予，即以行贿人实际支付购买金额覆盖价格认定机构出具的认定价格。"
     scopeNote := "非受贿人授意购买（如行贿人自行购置旧藏或自选礼品）经价格认定的，仍按认定价格认定。" },
   fun f =>
     if f.underwentPriceAppraisal then
       if f.purchasedPerRecipientInstruction then
         f.actualPurchasePaidFen
       else
         f.appraisedPriceFen
     else
       f.valueAtReceiptFen⟩

/-- **定理9**：2026年《贪污贿赂解释（二）》第11条第2款股票、股权预期收益双轨计量的精确刻画（含市场价未超支付价时溢价归零）。 -/
theorem equityExpectedReturn_valuation_characterization (f : EquityExpectedReturnFacts) :
    (f.realizedAtOutbreak = true →
      equityExpectedReturnBribeFen.expected f = f.realizedProfitFen) ∧
    (f.realizedAtOutbreak = false →
      equityExpectedReturnBribeFen.expected f = f.marketPriceAtOutbreakFen - f.paidPriceFen) ∧
    (f.realizedAtOutbreak = false → f.marketPriceAtOutbreakFen ≤ f.paidPriceFen →
      equityExpectedReturnBribeFen.expected f = 0) ∧
    equityExpectedReturnBribeFen.expected ⟨false, 9_000_000, 35_000_000, 10_000_000⟩ = 25_000_000 ∧
    equityExpectedReturnBribeFen.expected ⟨true, 9_000_000, 35_000_000, 10_000_000⟩ = 9_000_000 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro h; unfold equityExpectedReturnBribeFen; simp [h]
  · intro h; unfold equityExpectedReturnBribeFen; simp [h]
  · intro h hle; unfold equityExpectedReturnBribeFen; simp [h]; omega

/-- **定理10**：2026年《贪污贿赂解释（二）》第12条第2款价格认定义务三态全称刻画（含非特定财物结果恒等于 `valueUncertain` 与特定贵重财物三要件豁免）。 -/
theorem luxuryPriceAppraisal_exemption_iff (f : LuxuryAppraisalGateFacts) :
    (luxuryRequiresPriceAppraisal.expected f = .established ↔
      f.valueUncertain = .established ∨
      (f.luxuryCategory.isSome = true ∧
       (f.completePurchaseReceipts = .negated ∨
        f.provesTruePriceAtReceipt = .negated ∨
        f.bothPartiesNoObjection = .negated))) ∧
    (f.valueUncertain = .negated → f.luxuryCategory.isSome = true →
      (luxuryRequiresPriceAppraisal.expected f = .negated ↔
        f.completePurchaseReceipts = .established ∧
        f.provesTruePriceAtReceipt = .established ∧
        f.bothPartiesNoObjection = .established)) ∧
    (f.luxuryCategory = none →
      luxuryRequiresPriceAppraisal.expected f = f.valueUncertain) ∧
    luxuryRequiresPriceAppraisal.expected ⟨.undetermined, none, .undetermined, .undetermined, .undetermined⟩ = .undetermined ∧
    luxuryRequiresPriceAppraisal.expected ⟨.established, none, .undetermined, .undetermined, .undetermined⟩ = .established ∧
    luxuryRequiresPriceAppraisal.expected ⟨.negated, none, .undetermined, .undetermined, .undetermined⟩ = .negated := by
  rcases f with ⟨vu, cat, recp, prov, noObj⟩
  unfold luxuryRequiresPriceAppraisal
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · cases cat with
    | none => cases vu <;> cases recp <;> cases prov <;> cases noObj <;> decide
    | some c => cases c <;> cases vu <;> cases recp <;> cases prov <;> cases noObj <;> decide
  · cases cat with
    | none => cases vu <;> cases recp <;> cases prov <;> cases noObj <;> decide
    | some c => cases c <;> cases vu <;> cases recp <;> cases prov <;> cases noObj <;> decide
  · intro hNone
    subst hNone
    cases vu <;> rfl

/-- **定理11a（2026《贪污贿赂解释（二）》〔法释〔2026〕6号〕第11条第1款、第12条第3款受贿财物取价规则全称定理与择高错接排斥）**：
对任意三种金额（`valAtReceipt`、`appraisedFen`、`paidFen : Nat`）、任意是否经过价格认定（`underwentAppraisal : Bool`）及任意是否按受贿人授意购买（`instructed : Bool`）：
1. 经过价格认定且按授意购买的，受贿数额恒等于行贿人实际支付金额 `paidFen`（不论 `paidFen` 高于、等于还是低于认定价格 `appraisedFen`）；
2. 经过价格认定但非按授意购买的，受贿数额恒等于认定价格 `appraisedFen`；
3. 未经价格认定的（无论是否授意），受贿数额恒等于收受时价值 `valAtReceipt`；
4. 只要 `paidFen < appraisedFen`，经价格认定且按授意购买时本模型严格不等于 `max appraisedFen paidFen`，并在审验反例（认定价格 `21_000_000` 分 = `21万元`、按授意实付 `18_000_000` 分 = `18万元`）下返回 `18_000_000` 分（无授意时返回 `21_000_000` 分），排斥择高实现。 -/
theorem bribeItemRecognizedAmountFen_universal_characterization
    (underwentAppraisal instructed : Bool)
    (valAtReceipt appraisedFen paidFen : Nat) :
    bribeItemRecognizedAmountFen.expected
      ⟨underwentAppraisal, instructed, valAtReceipt, appraisedFen, paidFen⟩ =
      (if underwentAppraisal then (if instructed then paidFen else appraisedFen) else valAtReceipt) ∧
    bribeItemRecognizedAmountFen.expected ⟨true, true, valAtReceipt, appraisedFen, paidFen⟩ = paidFen ∧
    bribeItemRecognizedAmountFen.expected ⟨true, false, valAtReceipt, appraisedFen, paidFen⟩ = appraisedFen ∧
    bribeItemRecognizedAmountFen.expected ⟨false, true, valAtReceipt, appraisedFen, paidFen⟩ = valAtReceipt ∧
    bribeItemRecognizedAmountFen.expected ⟨false, false, valAtReceipt, appraisedFen, paidFen⟩ = valAtReceipt ∧
    (paidFen < appraisedFen →
      bribeItemRecognizedAmountFen.expected ⟨true, true, valAtReceipt, appraisedFen, paidFen⟩ ≠
        max appraisedFen paidFen) ∧
    bribeItemRecognizedAmountFen.expected ⟨true, true, valAtReceipt, 21_000_000, 18_000_000⟩ = 18_000_000 ∧
    bribeItemRecognizedAmountFen.expected ⟨true, true, valAtReceipt, 21_000_000, 18_000_000⟩ ≠
      max 21_000_000 18_000_000 ∧
    bribeItemRecognizedAmountFen.expected ⟨true, false, valAtReceipt, 21_000_000, 18_000_000⟩ = 21_000_000 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl⟩
  · cases underwentAppraisal <;> cases instructed <;> rfl
  · intro hlt
    simp [bribeItemRecognizedAmountFen, Nat.max_def]
    omega
  · simp [bribeItemRecognizedAmountFen]

/-- **定理11b（授意购买实际支付金额覆盖价格认定在20万元分档线上的双向跨档推论）**：
作为 `bribeItemRecognizedAmountFen_universal_characterization` 在第385、386条与《法释〔2016〕9号》第1、2条（无其他特别情节）下的量刑档位推论：
1. 升档情形：对任意认定价格在3万元（含）至20万元（不含）之间（`[3_000_000, 20_000_000)`分，如`18万元`）而按受贿人授意实际支付金额在20万元（含）至300万元（不含）之间（`[20_000_000, 300_000_000)`分，如`21万元`）的案件，非授意收受处第一档`largeOrSerious`（36个月以下），授意购买跨过20万元线升入第二档`hugeOrSerious`（36至120个月）；
2. 反向降档情形（排斥择高实现）：对任意认定价格在20万元（含）至300万元（不含）之间（如`21万元`）而按受贿人授意实际支付金额在3万元（含）至20万元（不含）之间（如`18万元`）的案件，非授意收受处第二档`hugeOrSerious`，而授意购买依实付金额落回第一档`largeOrSerious`。 -/
theorem instructedPurchase_overrides_appraisal_and_escalates_tier
    (valAtReceipt appraisedFen paidFen : Nat)
    (hAppraisedInLargeBand : 3_000_000 ≤ appraisedFen ∧ appraisedFen < 20_000_000)
    (hPaidInHugeBand : 20_000_000 ≤ paidFen ∧ paidFen < 300_000_000) :
    let evalWithValuation := fun (instructed : Bool) (appFen payFen : Nat) =>
      let amt := bribeItemRecognizedAmountFen.expected
        ⟨true, instructed, valAtReceipt, appFen, payFen⟩
      art385PassiveBriberyEvaluation.expected {
        stateFunctionary := .established
        usesOfficialConvenience := .established
        isSolicitation := .negated
        illegalReceipt := .established
        benefitForOthers := .established
        inEconomicDealings := .negated
        violatesStateRegulations := .negated
        kickbackBelongsToIndividual := .negated
        amountFen := amt
        aggravatingPlot := fun _ => .negated
        causesEspeciallyHugeNationalPeopleLoss := .negated
      }
    evalWithValuation false appraisedFen paidFen = (.established, some .largeOrSerious) ∧
    evalWithValuation true appraisedFen paidFen = (.established, some .hugeOrSerious) ∧
    evalWithValuation false paidFen appraisedFen = (.established, some .hugeOrSerious) ∧
    evalWithValuation true paidFen appraisedFen = (.established, some .largeOrSerious) ∧
    evalWithValuation false 18_000_000 21_000_000 = (.established, some .largeOrSerious) ∧
    evalWithValuation true 18_000_000 21_000_000 = (.established, some .hugeOrSerious) ∧
    evalWithValuation false 21_000_000 18_000_000 = (.established, some .hugeOrSerious) ∧
    evalWithValuation true 21_000_000 18_000_000 = (.established, some .largeOrSerious) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · unfold art385PassiveBriberyEvaluation bribeItemRecognizedAmountFen
      passiveBriberyConductCore anyBribeAggravatingPlot anyStatus atLeastStatus layered4
    dsimp only
    have h1 : 3_000_000 ≤ appraisedFen := hAppraisedInLargeBand.1
    have h1k : 1_000_000 ≤ appraisedFen := by omega
    have h20 : ¬(20_000_000 ≤ appraisedFen) := by omega
    have h300 : ¬(300_000_000 ≤ appraisedFen) := by omega
    have h150 : ¬(150_000_000 ≤ appraisedFen) := by omega
    by_cases h10 : 10_000_000 ≤ appraisedFen <;>
      simp [h1, h1k, h10, h20, h150, h300, FactStatus.and, FactStatus.or] <;> rfl
  · unfold art385PassiveBriberyEvaluation bribeItemRecognizedAmountFen
      passiveBriberyConductCore anyBribeAggravatingPlot anyStatus atLeastStatus layered4
    dsimp only
    have h20 : 20_000_000 ≤ paidFen := hPaidInHugeBand.1
    have h10 : 10_000_000 ≤ paidFen := by omega
    have h3 : 3_000_000 ≤ paidFen := by omega
    have h1k : 1_000_000 ≤ paidFen := by omega
    have h300 : ¬(300_000_000 ≤ paidFen) := by omega
    by_cases h150 : 150_000_000 ≤ paidFen <;>
      simp [h20, h10, h3, h1k, h150, h300, FactStatus.and, FactStatus.or] <;> rfl
  · unfold art385PassiveBriberyEvaluation bribeItemRecognizedAmountFen
      passiveBriberyConductCore anyBribeAggravatingPlot anyStatus atLeastStatus layered4
    dsimp only
    have h20 : 20_000_000 ≤ paidFen := hPaidInHugeBand.1
    have h10 : 10_000_000 ≤ paidFen := by omega
    have h3 : 3_000_000 ≤ paidFen := by omega
    have h1k : 1_000_000 ≤ paidFen := by omega
    have h300 : ¬(300_000_000 ≤ paidFen) := by omega
    by_cases h150 : 150_000_000 ≤ paidFen <;>
      simp [h20, h10, h3, h1k, h150, h300, FactStatus.and, FactStatus.or] <;> rfl
  · unfold art385PassiveBriberyEvaluation bribeItemRecognizedAmountFen
      passiveBriberyConductCore anyBribeAggravatingPlot anyStatus atLeastStatus layered4
    dsimp only
    have h1 : 3_000_000 ≤ appraisedFen := hAppraisedInLargeBand.1
    have h1k : 1_000_000 ≤ appraisedFen := by omega
    have h20 : ¬(20_000_000 ≤ appraisedFen) := by omega
    have h300 : ¬(300_000_000 ≤ appraisedFen) := by omega
    have h150 : ¬(150_000_000 ≤ appraisedFen) := by omega
    by_cases h10 : 10_000_000 ≤ appraisedFen <;>
      simp [h1, h1k, h10, h20, h150, h300, FactStatus.and, FactStatus.or] <;> rfl

/-! ## 三、第388条斡旋受贿 vs 第385条职务隶属/制约关系受贿（2026《贪污贿赂解释（二）》第13条、第14条） -/

/-- 国家工作人员通过其他国家工作人员职务行为谋利时的两条法定规范路径：
第385条第1款“利用职务上的便利”（职务上有隶属、制约关系）与第388条“利用本人职权或者地位形成的便利条件”（斡旋受贿）。 -/
@[legal_model, legal_non_action] inductive InterOfficialRoute where
  | art385OfficialDuty
  | art388AuthorityOrStatusMediation
  deriving DecidableEq, Repr

@[legal_model] def interOfficialBriberyRoutes : LegalModel (List InterOfficialRoute) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 388, "1"⟩,
        "国家工作人员利用本人职权或者地位形成的便利条件，通过其他国家工作人员职务上的行为，为请托人谋取不正当利益，索取请托人财物或者收受请托人财物的，以受贿论处。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "存在职务隶属、制约关系时直接归入第385条利用职务上的便利。"⟩]
     methods := [.literal, .systematic]
     conclusion := "通过其他国家工作人员职务行为为请托人谋利的，按是否存在职务隶属或制约关系区分为第385条职务便利路径与第388条斡旋受贿路径。"
     scopeNote := "分界准则依2026年《贪污贿赂解释（二）》第13条、第14条核定。" },
   [.art385OfficialDuty, .art388AuthorityOrStatusMediation]⟩

@[legal_model] def interOfficialBriberyRouteTerms :
    LegalModel.EnumerationMapping interOfficialBriberyRoutes where
  entries := [
    ("利用职务上的便利", [.art385OfficialDuty]),
    ("利用本人职权或者地位形成的便利条件", [.art388AuthorityOrStatusMediation])]

/-- 跨国家工作人员请托受贿核验事实（覆盖2026《解释（二）》第13条、第14条全部要件）。 -/
@[legal_model] structure InterOfficialBriberyFacts where
  stateFunctionary : FactStatus
  throughOtherOfficialAct : FactStatus
  hasOfficeSubordinationOrConstraint : FactStatus
  usesAuthorityOrStatusConvenience : FactStatus
  isSolicitation : FactStatus
  acceptedProperty : FactStatus
  legitimateBenefitSoughtOrPromised : FactStatus
  actualOrPromisedIllegitimateBenefit : FactStatus
  knowingSpecificIllegitimateRequest : FactStatus
  relayedRequestToOtherOfficial : FactStatus
  amountFen : Nat
  aggravatingPlot : BribeAggravatingPlot → FactStatus
  causesEspeciallyHugeNationalPeopleLoss : FactStatus

/-- 2026年《贪污贿赂解释（二）》第14条职务隶属、制约关系与第388条横向便利条件的路径识别模型：
通过职务上有隶属、制约关系（不限于主管关系或直接上下级关系）的其他国家工作人员谋利的，认定为第385条“利用职务上的便利”；
无职务隶属、制约关系而利用本人职权或者地位形成的便利条件通过其他国家工作人员职务行为的，归入第388条斡旋受贿路径。 -/
@[legal_model] def classifyInterOfficialOfficeRoute :
    LegalModel (InterOfficialBriberyFacts → Option InterOfficialRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 14, "1"⟩,
        "国家工作人员通过职务上有隶属、制约关系的其他国家工作人员为请托人谋取利益，应当认定为“利用职务上的便利”。职务上的隶属、制约关系，不限于主管关系，也不限于直接上下级关系，应当结合国家工作人员任职单位的性质、职能、所任职务以及法律规定、制度安排、政策影响、实践惯例等具体认定。"⟩
     supporting := [
       ⟨interOfficialBriberyRoutes.reading.source,
        .relatedProvision, "无职务隶属、制约关系的横向影响力对应第388条斡旋受贿。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "有职务隶属、制约关系时适用第385条第1款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员通过其他国家工作人员履职行为时，职务隶属或制约关系确证即定性为第385条利用职务上的便利；隶属制约关系否定且本人职权地位便利条件确证时定性为第388条斡旋路径。"
     scopeNote := "隶属、制约关系不限于直接上下级或直接主管关系。"
     externalFacts := ["国家工作人员身份、是否通过其他国家工作人员职务行为、二职务间是否存在隶属或制约关系、是否利用本人职权或地位形成的便利条件。"] },
   fun f =>
     match f.stateFunctionary, f.throughOtherOfficialAct with
     | .established, .established =>
       match f.hasOfficeSubordinationOrConstraint with
       | .established => some .art385OfficialDuty
       | .negated =>
         if f.usesAuthorityOrStatusConvenience == .established then
           some .art388AuthorityOrStatusMediation
         else
           none
       | .undetermined => none
     | _, _ => none⟩

/-- 第388条结合2026年《贪污贿赂解释（二）》第13条、第14条的跨职务受贿统一裁断模型：
1. 若存在职务隶属、制约关系（第14条），归入第385条“利用职务上的便利”：索贿不要求谋利，收受财物仅要求为请托人谋取利益（**正当利益或不正当利益均可**）；
2. 若无职务隶属、制约关系而系利用本人职权或地位形成的便利条件（第388条斡旋受贿）：**严格要求“为请托人谋取不正当利益”**；
3. 依第13条，明知请托人有不正当的具体请托事项而收受财物的，**视为承诺为请托人谋取不正当利益**，且**是否向其他国家工作人员转达请托事项，不影响受贿罪的认定**。 -/
@[legal_model] def art388MediatedBriberyLiability :
    LegalModel (InterOfficialBriberyFacts → FactStatus × Option PassiveBriberyTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 13, "1"⟩,
        "国家工作人员利用本人职权或者地位形成的便利条件，收受请托人财物，向请托人承诺通过其他国家工作人员职务上的行为为请托人谋取不正当利益的，应当依照刑法第三百八十八条的规定，以受贿论处。明知请托人有不正当的具体请托事项而收受财物的，视为承诺为请托人谋取不正当利益。国家工作人员是否向其他国家工作人员转达请托事项，不影响受贿罪的认定。"⟩
     supporting := [
       ⟨classifyInterOfficialOfficeRoute.reading.source,
        .authoritativeInterpretation, "第14条有职务隶属、制约关系的归入第385条利用职务上的便利。"⟩,
       ⟨interOfficialBriberyRoutes.reading.source,
        .relatedProvision, "第388条斡旋受贿母法规定。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 385, "1"⟩,
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"⟩,
        .relatedProvision, "第14条路径适用第385条构成要件。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 386, "1"⟩,
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。"⟩,
        .relatedProvision, "以受贿论处后统一依第386条转引第383条量刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "精确区分第14条隶属制约型（正当利益亦构成受贿）与第388条横向斡旋型（必须谋取不正当利益）；在斡旋型中实现明知具体不正当请托受财拟制承诺及转达与否无关性。"
     scopeNote := "量刑档位统一适用第386条转引的第383条与《法释〔2016〕9号》第1至3条四档标准。"
     externalFacts := ["职务隶属或制约关系、横向便利条件、索取或收受财物、正当或不正当利益承诺及明知具体不正当请托事实、受贿金额（分）与加重情节。"] },
   fun f =>
     let illegitimateBenefit :=
       f.actualOrPromisedIllegitimateBenefit.or
         (f.acceptedProperty.and f.knowingSpecificIllegitimateRequest)
     let anyBenefit := f.legitimateBenefitSoughtOrPromised.or illegitimateBenefit
     let subBranch :=
       f.hasOfficeSubordinationOrConstraint.and
         (f.isSolicitation.or (f.acceptedProperty.and anyBenefit))
     let medBranch :=
       f.hasOfficeSubordinationOrConstraint.not.and
         (f.usesAuthorityOrStatusConvenience.and
           ((f.isSolicitation.or f.acceptedProperty).and illegitimateBenefit))
     let conduct :=
       f.stateFunctionary.and (f.throughOtherOfficialAct.and (subBranch.or medBranch))
     let plot := anyBribeAggravatingPlot f.aggravatingPlot
     let reachesEntry :=
       (atLeastStatus 3_000_000 f.amountFen).or
         ((atLeastStatus 1_000_000 f.amountFen).and plot)
     let reachesTier2 :=
       (atLeastStatus 20_000_000 f.amountFen).or
         ((atLeastStatus 10_000_000 f.amountFen).and plot)
     let reachesTier3 :=
       (atLeastStatus 300_000_000 f.amountFen).or
         ((atLeastStatus 150_000_000 f.amountFen).and plot)
     let reachesTier4 :=
       (atLeastStatus 300_000_000 f.amountFen).and f.causesEspeciallyHugeNationalPeopleLoss
     layered4 (conduct.and reachesEntry) reachesTier4 reachesTier3 reachesTier2
       .especiallyHugeWithExtremeLoss .especiallyHugeOrSerious .hugeOrSerious .largeOrSerious⟩

/-- **定理17（职务隶属/制约关系 vs 斡旋受贿正当利益分水岭定理）**：
对任意达标受贿数额（`3_000_000 ≤ amountFen`），当国家工作人员通过其他国家工作人员仅谋取**正当利益**（`legitimateBenefitSoughtOrPromised = .established`，无不正当利益）并收受财物时：
- 若二者存在职务隶属或制约关系（2026《解释（二）》第14条），路径归入`.art385OfficialDuty`且**受贿罪定罪成立**；
- 若二者无职务隶属或制约关系、仅利用本人职权或地位形成的便利条件（第388条），路径归入`.art388AuthorityOrStatusMediation`且**受贿罪不成立（`.negated`）**！ -/
theorem interOfficial_subordination_vs_mediation_boundary (amountFen : Nat)
    (hAmt : 3_000_000 ≤ amountFen) :
    let mkCase := fun (hasSub : FactStatus) => ({
      stateFunctionary := .established
      throughOtherOfficialAct := .established
      hasOfficeSubordinationOrConstraint := hasSub
      usesAuthorityOrStatusConvenience := .established
      isSolicitation := .negated
      acceptedProperty := .established
      legitimateBenefitSoughtOrPromised := .established
      actualOrPromisedIllegitimateBenefit := .negated
      knowingSpecificIllegitimateRequest := .negated
      relayedRequestToOtherOfficial := .established
      amountFen := amountFen
      aggravatingPlot := fun _ => .negated
      causesEspeciallyHugeNationalPeopleLoss := .negated
    } : InterOfficialBriberyFacts)
    classifyInterOfficialOfficeRoute.expected (mkCase .established) = some .art385OfficialDuty ∧
    (art388MediatedBriberyLiability.expected (mkCase .established)).1 = .established ∧
    classifyInterOfficialOfficeRoute.expected (mkCase .negated) =
      some .art388AuthorityOrStatusMediation ∧
    (art388MediatedBriberyLiability.expected (mkCase .negated)).1 = .negated ∧
    classifyInterOfficialOfficeRoute.expected
      { mkCase .negated with usesAuthorityOrStatusConvenience := .negated } = none := by
  have hAt3m : atLeastStatus 3_000_000 amountFen = .established :=
    (atLeastStatus_iff 3_000_000 amountFen).1.mpr hAmt
  refine ⟨rfl, ?_, rfl, ?_, rfl⟩
  · unfold art388MediatedBriberyLiability anyBribeAggravatingPlot
    dsimp only
    rw [layered4_fst, hAt3m]
    cases atLeastStatus 1_000_000 amountFen <;> rfl
  · unfold art388MediatedBriberyLiability anyBribeAggravatingPlot
    dsimp only
    rw [layered4_fst, hAt3m]
    cases atLeastStatus 1_000_000 amountFen <;> rfl

/-- **定理18**：第388条斡旋受贿（无职务隶属制约关系分支）结合2026《解释（二）》第13条的定罪充要条件。 -/
theorem art388_mediatedBribery_convicted_iff (f : InterOfficialBriberyFacts)
    (hNoSub : f.hasOfficeSubordinationOrConstraint = .negated) :
    (art388MediatedBriberyLiability.expected f).1 = .established ↔
      f.stateFunctionary = .established ∧
      f.throughOtherOfficialAct = .established ∧
      f.usesAuthorityOrStatusConvenience = .established ∧
      (f.isSolicitation = .established ∨ f.acceptedProperty = .established) ∧
      (f.actualOrPromisedIllegitimateBenefit = .established ∨
       (f.acceptedProperty = .established ∧ f.knowingSpecificIllegitimateRequest = .established)) ∧
      (3_000_000 ≤ f.amountFen ∨
       (1_000_000 ≤ f.amountFen ∧ anyBribeAggravatingPlot f.aggravatingPlot = .established)) := by
  unfold art388MediatedBriberyLiability
  dsimp only
  rw [layered4_fst, hNoSub]
  have hSubNeg :
      (FactStatus.negated.and
        (f.isSolicitation.or
          (f.acceptedProperty.and
            (f.legitimateBenefitSoughtOrPromised.or
              (f.actualOrPromisedIllegitimateBenefit.or
                (f.acceptedProperty.and f.knowingSpecificIllegitimateRequest)))))) = .negated := rfl
  have hNegOr : ∀ x : FactStatus, FactStatus.negated.or x = x := by intro x; cases x <;> rfl
  have hNegNot : FactStatus.negated.not = .established := rfl
  have hEstAnd : ∀ x : FactStatus, FactStatus.established.and x = x := by intro x; cases x <;> rfl
  rw [hSubNeg, hNegOr, hNegNot, hEstAnd]
  simp only [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1, and_assoc]

/-- **定理19（2026《贪污贿赂解释（二）》第13条未转达请托事项不阻却定罪与全局无关性定理）**：
1. 国家工作人员是否向其他国家工作人员转达请托事项（`relayedRequestToOtherOfficial`取`.established`、`.negated`或`.undetermined`），完全不改变斡旋受贿的定罪与量刑档位；
2. 明知请托人有不正当的具体请托事项而收受财物达`3_000_000`分（3万元），即便未向其他国家工作人员转达请托事项（`relayedRequestToOtherOfficial = .negated`）且无明示口头承诺，亦视为承诺谋取不正当利益而成立第388条受贿罪！ -/
theorem art388_nonRelaying_invariance
    (f : InterOfficialBriberyFacts) (r1 r2 : FactStatus) :
    art388MediatedBriberyLiability.expected { f with relayedRequestToOtherOfficial := r1 } =
      art388MediatedBriberyLiability.expected { f with relayedRequestToOtherOfficial := r2 } ∧
    art388MediatedBriberyLiability.expected {
      stateFunctionary := .established
      throughOtherOfficialAct := .established
      hasOfficeSubordinationOrConstraint := .negated
      usesAuthorityOrStatusConvenience := .established
      isSolicitation := .negated
      acceptedProperty := .established
      legitimateBenefitSoughtOrPromised := .negated
      actualOrPromisedIllegitimateBenefit := .negated
      knowingSpecificIllegitimateRequest := .established
      relayedRequestToOtherOfficial := .negated
      amountFen := 3_000_000
      aggravatingPlot := fun _ => .negated
      causesEspeciallyHugeNationalPeopleLoss := .negated
    } = (.established, some .largeOrSerious) := by
  exact ⟨rfl, by decide⟩

/-! ## 四、第388条之一（`ArticleId.inserted 388 1`）利用影响力受贿罪 ×《法释〔2016〕9号》第10条 -/

/-- 第388条之一第1款、第2款明列的五类利用影响力受贿犯罪主体：
- 第1款：现职国家工作人员的近亲属、其他与该国家工作人员关系密切的人；
- 第2款：离职的国家工作人员、离职国家工作人员的近亲属、其他与离职国家工作人员关系密切的人。 -/
@[legal_model, legal_non_action] inductive InfluencePeddlingSubject where
  | incumbentCloseRelative
  | incumbentCloselyRelatedPerson
  | formerStateFunctionary
  | formerOfficialCloseRelative
  | formerOfficialCloselyRelatedPerson
  deriving DecidableEq, Repr

@[legal_model] def influencePeddlingSubjects : LegalModel (List InfluencePeddlingSubject) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", (.inserted 388 1), "1"⟩,
        "国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，通过该国家工作人员职务上的行为，或者利用该国家工作人员职权或者地位形成的便利条件，通过其他国家工作人员职务上的行为，为请托人谋取不正当利益，索取请托人财物或者收受请托人财物，数额较大或者有其他较重情节的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大或者有其他严重情节的，处三年以上七年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处七年以上有期徒刑，并处罚金或者没收财产。"⟩
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", (.inserted 388 1), "2"⟩,
         "离职的国家工作人员或者其近亲属以及其他与其关系密切的人，利用该离职的国家工作人员原职权或者地位形成的便利条件实施前款行为的，依照前款的规定定罪处罚。"⟩,
        .relatedProvision, "第388条之一第2款将离职国家工作人员及其近亲属、关系密切人纳入同罪名与同量刑阶梯。"⟩]
     methods := [.literal, .systematic]
     conclusion := "利用影响力受贿罪主体涵盖现职国家工作人员的近亲属与关系密切人（第1款）以及离职国家工作人员本人、其近亲属与关系密切人（第2款）。"
     scopeNote := "若现职国家工作人员知情通谋共同收受，则按第385条受贿罪共犯处理而非第388条之一。" },
   [.incumbentCloseRelative, .incumbentCloselyRelatedPerson,
    .formerStateFunctionary, .formerOfficialCloseRelative,
    .formerOfficialCloselyRelatedPerson]⟩

@[legal_model] def influencePeddlingSubjectTerms :
    LegalModel.EnumerationMapping influencePeddlingSubjects where
  entries := [
    ("国家工作人员的近亲属", [.incumbentCloseRelative]),
    ("其他与该国家工作人员关系密切的人", [.incumbentCloselyRelatedPerson]),
    ("离职的国家工作人员", [.formerStateFunctionary]),
    ("其近亲属", [.formerOfficialCloseRelative]),
    ("其他与其关系密切的人", [.formerOfficialCloselyRelatedPerson])]

/-- 第388条之一第1款规定的利用影响力受贿罪三档主刑阶梯（三年以下、三年以上七年以下、七年以上有期徒刑）。 -/
@[legal_model, legal_non_action] inductive InfluenceBriberyTier where
  | largeOrSerious
  | hugeOrSerious
  | especiallyHugeOrSerious
  deriving DecidableEq, Repr

@[legal_model] def influenceBriberyTiers : LegalModel (List InfluenceBriberyTier) :=
  ⟨{ source := influencePeddlingSubjects.reading.source
     methods := [.literal]
     conclusion := "第388条之一分设数额较大/其他较重情节（3年以下）、数额巨大/其他严重情节（3至7年）、数额特别巨大/其他特别严重情节（7年以上有期徒刑）三档，无无期徒刑或死刑档。"
     scopeNote := "定罪量刑数额与情节适用标准依《法释〔2016〕9号》第10条第1款参照受贿罪执行。" },
   [.largeOrSerious, .hugeOrSerious, .especiallyHugeOrSerious]⟩

@[legal_model] def influenceBriberyTierTerms :
    LegalModel.EnumerationMapping influenceBriberyTiers where
  entries := [
    ("数额较大或者有其他较重情节", [.largeOrSerious]),
    ("数额巨大或者有其他严重情节", [.hugeOrSerious]),
    ("数额特别巨大或者有其他特别严重情节", [.especiallyHugeOrSerious])]

/-- 第388条之一结合《法释〔2016〕9号》第10条第1款的利用影响力受贿核验事实（金额单位：分）。 -/
@[legal_model] structure InfluenceBriberyFacts where
  subject : Option InfluencePeddlingSubject
  viaIncumbentOfficialDirectAct : FactStatus
  viaIncumbentAuthorityConvenienceOtherAct : FactStatus
  viaFormerOfficialOriginalInfluenceOtherAct : FactStatus
  illegitimateBenefitForRequester : FactStatus
  solicitedProperty : FactStatus
  acceptedProperty : FactStatus
  amountFen : Nat
  aggravatingPlot : BribeAggravatingPlot → FactStatus

@[legal_auxiliary "核验第388条之一第1款与第2款主体类别同影响力通道的法定匹配"]
private def influenceSubjectAndChannelMatch (f : InfluenceBriberyFacts) : FactStatus :=
  match f.subject with
  | some .incumbentCloseRelative
  | some .incumbentCloselyRelatedPerson =>
    f.viaIncumbentOfficialDirectAct.or f.viaIncumbentAuthorityConvenienceOtherAct
  | some .formerStateFunctionary
  | some .formerOfficialCloseRelative
  | some .formerOfficialCloselyRelatedPerson =>
    f.viaFormerOfficialOriginalInfluenceOtherAct
  | none => .negated

/-- 第388条之一结合《法释〔2016〕9号》第10条第1款（参照第1至3条受贿罪数额与情节标准）的利用影响力受贿罪定罪与三档量刑模型。 -/
@[legal_model] def art388_1InfluenceBriberyEvaluation :
    LegalModel (InfluenceBriberyFacts → FactStatus × Option InfluenceBriberyTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9"
          "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 10, "1"⟩,
        "刑法第三百八十八条之一规定的利用影响力受贿罪的定罪量刑适用标准，参照本解释关于受贿罪的规定执行。"⟩
     supporting := [
       ⟨influencePeddlingSubjects.reading.source,
        .relatedProvision, "第388条之一第1款现职关系人构成要件与三档法定刑。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", (.inserted 388 1), "2"⟩,
         "离职的国家工作人员或者其近亲属以及其他与其关系密切的人，利用该离职的国家工作人员原职权或者地位形成的便利条件实施前款行为的，依照前款的规定定罪处罚。"⟩,
        .relatedProvision, "第388条之一第2款离职国家工作人员及其近亲属、关系密切人利用原职权地位便利条件定罪处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "1"⟩,
         "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .authoritativeInterpretation, "参照受贿罪第一档3万元（情节档1万元）标准。"⟩,
       ⟨bribeAggravatingPlots.reading.source,
        .authoritativeInterpretation, "参照受贿罪八项特殊加重情节。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 2, "1"⟩,
         "贪污或者受贿数额在二十万元以上不满三百万元的，应当认定为刑法第三百八十三条第一款规定的“数额巨大”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "参照受贿罪第二档20万元（情节档10万元）门槛，但法定刑依第388条之一为3至7年。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9"
           "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 3, "1"⟩,
         "贪污或者受贿数额在三百万元以上的，应当认定为刑法第三百八十三条第一款规定的“数额特别巨大”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "参照受贿罪第三档300万元（情节档150万元）门槛，但法定刑依第388条之一封顶于7年以上（15年以下）有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第388条之一不论索取或收受均须为请托人谋取不正当利益，现职关系人对应第1款双通道、离职人员及关系人对应第2款原职权地位通道；数额情节完全对齐3万/20万/300万元（及1万/10万/150万元加情节）三档。"
     scopeNote := "仅评价第388条之一独立犯罪；与现职国家工作人员共同受贿的按受贿罪共犯评价。"
     externalFacts := ["主体与国家工作人员关系类别、利用现职或原职权地位通道、谋取不正当利益、索取或收受财物、数额（分）及八项加重情节。"] },
   fun f =>
     let chan := influenceSubjectAndChannelMatch f
     let act := f.solicitedProperty.or f.acceptedProperty
     let core := chan.and (f.illegitimateBenefitForRequester.and act)
     let plot := anyBribeAggravatingPlot f.aggravatingPlot
     let reachesEntry :=
       (atLeastStatus 3_000_000 f.amountFen).or
         ((atLeastStatus 1_000_000 f.amountFen).and plot)
     let reachesTier2 :=
       (atLeastStatus 20_000_000 f.amountFen).or
         ((atLeastStatus 10_000_000 f.amountFen).and plot)
     let reachesTier3 :=
       (atLeastStatus 300_000_000 f.amountFen).or
         ((atLeastStatus 150_000_000 f.amountFen).and plot)
     layered3 (core.and reachesEntry) reachesTier3 reachesTier2
       .especiallyHugeOrSerious .hugeOrSerious .largeOrSerious⟩

/-- 第388条之一结合总则第45条第1款单罪有期徒刑15年（180个月）上限的利用影响力受贿罪三档自由刑边界：
- 第一档：36个月以下（`0..36`个月，无无期/死刑）；
- 第二档：三年以上七年以下（`36..84`个月，无无期/死刑）；
- 第三档：七年以上十五年以下（`84..180`个月，**永不适用无期徒刑或死刑**）。 -/
@[legal_model] def influenceBriberyCustodialBounds :
    LegalModel (InfluenceBriberyTier → CustodialBounds) :=
  ⟨{ source := influencePeddlingSubjects.reading.source
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 45, "1"⟩,
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。"⟩,
        .relatedProvision, "第388条之一最高档“处七年以上有期徒刑”受总则第45条单罪15年（180个月）封顶约束。"⟩]
     methods := [.literal, .systematic]
     conclusion := "利用影响力受贿罪三档自由刑分别为36个月以下、36至84个月（3至7年）、84至180个月（7至15年），全档位均排除无期徒刑与死刑。"
     scopeNote := "第一档包含拘役故有期月数下界记0；并处罚金或没收财产另计。"
     assumptions := ["1年折算为12个月。"] },
   fun
   | .largeOrSerious => ⟨0, some 36, false, false⟩
   | .hugeOrSerious => ⟨36, some 84, false, false⟩
   | .especiallyHugeOrSerious => ⟨84, some 180, false, false⟩⟩

/-- **定理20**：第388条之一利用影响力受贿罪结合《法释〔2016〕9号》第10条第1款的三档定罪量刑精确充要刻画。 -/
theorem art388_1_influenceBribery_tier_iff (f : InfluenceBriberyFacts)
    (hPlotDet : ∀ p, f.aggravatingPlot p ≠ .undetermined) :
    let hasPlot := ∃ p, f.aggravatingPlot p = .established
    (art388_1InfluenceBriberyEvaluation.expected f = (.established, some .largeOrSerious) ↔
      influenceSubjectAndChannelMatch f = .established ∧
      f.illegitimateBenefitForRequester = .established ∧
      (f.solicitedProperty = .established ∨ f.acceptedProperty = .established) ∧
      (3_000_000 ≤ f.amountFen ∨ (1_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
      f.amountFen < 20_000_000 ∧
      ¬(10_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
    (art388_1InfluenceBriberyEvaluation.expected f = (.established, some .hugeOrSerious) ↔
      influenceSubjectAndChannelMatch f = .established ∧
      f.illegitimateBenefitForRequester = .established ∧
      (f.solicitedProperty = .established ∨ f.acceptedProperty = .established) ∧
      (20_000_000 ≤ f.amountFen ∨ (10_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
      f.amountFen < 300_000_000 ∧
      ¬(150_000_000 ≤ f.amountFen ∧ hasPlot)) ∧
    (art388_1InfluenceBriberyEvaluation.expected f =
        (.established, some .especiallyHugeOrSerious) ↔
      influenceSubjectAndChannelMatch f = .established ∧
      f.illegitimateBenefitForRequester = .established ∧
      (f.solicitedProperty = .established ∨ f.acceptedProperty = .established) ∧
      (300_000_000 ≤ f.amountFen ∨ (150_000_000 ≤ f.amountFen ∧ hasPlot))) := by
  intro hasPlot
  have hPlotE : anyBribeAggravatingPlot f.aggravatingPlot = .established ↔ hasPlot := by
    unfold anyBribeAggravatingPlot
    rw [anyStatus_established_iff]
    constructor
    · rintro ⟨x, hx, hxe⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, hxe⟩
    · rintro ⟨p, hp⟩
      cases p <;> exact ⟨_, by simp, hp⟩
  have hPlotN : anyBribeAggravatingPlot f.aggravatingPlot = .negated ↔ ¬hasPlot := by
    unfold anyBribeAggravatingPlot
    rw [anyStatus_negated_iff]
    constructor
    · intro h ⟨p, hp⟩
      have hmem : f.aggravatingPlot p ∈ [
          f.aggravatingPlot .priorPartyOrAdminDiscipline,
          f.aggravatingPlot .priorIntentionalCrimeProsecution,
          f.aggravatingPlot .proceedsUsedForIllegalActivity,
          f.aggravatingPlot .refusesDisclosureBlockingRecovery,
          f.aggravatingPlot .adverseImpactOrSeriousConsequences,
          f.aggravatingPlot .repeatedSolicitation,
          f.aggravatingPlot .illegitimateBenefitCausingPublicLoss,
          f.aggravatingPlot .promotionOrPostAdjustment] := by
        cases p <;> simp
      have hn := h _ hmem
      rw [hp] at hn
      exact absurd hn (by decide)
    · intro hnh x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rcases h : f.aggravatingPlot _ with _ | _ | _
        · exact False.elim (hnh ⟨_, h⟩)
        · rfl
        · exact False.elim (hPlotDet _ h)
  have hAtDet : ∀ t, atLeastStatus t f.amountFen ≠ .undetermined := by
    intro t; unfold atLeastStatus; split <;> decide
  have hPlotNotUndet : anyBribeAggravatingPlot f.aggravatingPlot ≠ .undetermined := by
    by_cases hp : hasPlot
    · rw [hPlotE.mpr hp]; decide
    · rw [hPlotN.mpr hp]; decide
  have hAndNeg : ∀ (a b : FactStatus),
      a ≠ .undetermined → b ≠ .undetermined →
      (a.and b = .negated ↔ ¬(a = .established ∧ b = .established)) := by
    intro a b ha hb
    cases a <;> cases b <;> first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | decide
  have hL := layered3_tiers_iff
    (((influenceSubjectAndChannelMatch f).and
        (f.illegitimateBenefitForRequester.and (f.solicitedProperty.or f.acceptedProperty))).and
      ((atLeastStatus 3_000_000 f.amountFen).or
        ((atLeastStatus 1_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot))))
    ((atLeastStatus 300_000_000 f.amountFen).or
      ((atLeastStatus 150_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot)))
    ((atLeastStatus 20_000_000 f.amountFen).or
      ((atLeastStatus 10_000_000 f.amountFen).and (anyBribeAggravatingPlot f.aggravatingPlot)))
    InfluenceBriberyTier.especiallyHugeOrSerious
    InfluenceBriberyTier.hugeOrSerious
    InfluenceBriberyTier.largeOrSerious
    (by decide) (by decide) (by decide)
  unfold art388_1InfluenceBriberyEvaluation
  dsimp only
  rcases hL with ⟨h3, h2, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    simp only [FactStatus.and_eq_established_iff, either, neither,
      hAndNeg _ _ (hAtDet _) hPlotNotUndet,
      (atLeastStatus_iff _ _).1, (atLeastStatus_iff _ _).2, hPlotE]
    constructor
    · rintro ⟨⟨⟨hc, hi, ha⟩, he⟩, ⟨_, _⟩, ⟨hlt20, hno10⟩⟩
      exact ⟨hc, hi, ha, he, hlt20, hno10⟩
    · rintro ⟨hc, hi, ha, he, hlt20, hno10⟩
      refine ⟨⟨⟨hc, hi, ha⟩, he⟩, ⟨by omega, ?_⟩, ⟨hlt20, hno10⟩⟩
      rintro ⟨h150, hp⟩; exact hno10 ⟨by omega, hp⟩
  · rw [h2]
    simp only [FactStatus.and_eq_established_iff, either, neither,
      hAndNeg _ _ (hAtDet _) hPlotNotUndet,
      (atLeastStatus_iff _ _).1, (atLeastStatus_iff _ _).2, hPlotE]
    constructor
    · rintro ⟨⟨⟨hc, hi, ha⟩, _⟩, ⟨hlt300, hno150⟩, ht2⟩
      exact ⟨hc, hi, ha, ht2, hlt300, hno150⟩
    · rintro ⟨hc, hi, ha, ht2, hlt300, hno150⟩
      have he : 3_000_000 ≤ f.amountFen ∨ 1_000_000 ≤ f.amountFen ∧ hasPlot := by
        rcases ht2 with h20 | ⟨h10, hp⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hp⟩
      exact ⟨⟨⟨hc, hi, ha⟩, he⟩, ⟨hlt300, hno150⟩, ht2⟩
  · rw [h3]
    simp only [FactStatus.and_eq_established_iff, either, (atLeastStatus_iff _ _).1, hPlotE]
    constructor
    · rintro ⟨⟨⟨hc, hi, ha⟩, _⟩, ht3⟩
      exact ⟨hc, hi, ha, ht3⟩
    · rintro ⟨hc, hi, ha, ht3⟩
      have he : 3_000_000 ≤ f.amountFen ∨ 1_000_000 ≤ f.amountFen ∧ hasPlot := by
        rcases ht3 with h300 | ⟨h150, hp⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hp⟩
      exact ⟨⟨⟨hc, hi, ha⟩, he⟩, ht3⟩

/-- **定理21**：第388条之一在全部数额节点的`±1`分精确边界、离职人员第2款通道约束以及“即便索贿仍须谋取不正当利益”的排除边界。 -/
theorem art388_1_fen_boundaries_and_formerOfficial_channel_guard :
    let mkInc := fun (fen : Nat) (hasPlot : Bool) =>
      art388_1InfluenceBriberyEvaluation.expected {
        subject := some .incumbentCloseRelative
        viaIncumbentOfficialDirectAct := .established
        viaIncumbentAuthorityConvenienceOtherAct := .negated
        viaFormerOfficialOriginalInfluenceOtherAct := .negated
        illegitimateBenefitForRequester := .established
        solicitedProperty := .negated
        acceptedProperty := .established
        amountFen := fen
        aggravatingPlot := fun p =>
          if hasPlot && p == .adverseImpactOrSeriousConsequences then .established else .negated
      }
    let mkFormer := fun (subj : InfluencePeddlingSubject) (origChan illegit : FactStatus) =>
      art388_1InfluenceBriberyEvaluation.expected {
        subject := some subj
        viaIncumbentOfficialDirectAct := .established
        viaIncumbentAuthorityConvenienceOtherAct := .established
        viaFormerOfficialOriginalInfluenceOtherAct := origChan
        illegitimateBenefitForRequester := illegit
        solicitedProperty := .established
        acceptedProperty := .negated
        amountFen := 5_000_000
        aggravatingPlot := fun _ => .negated
      }
    mkInc 999_999 true = (.negated, none) ∧
    mkInc 1_000_000 true = (.established, some .largeOrSerious) ∧
    mkInc 2_999_999 false = (.negated, none) ∧
    mkInc 3_000_000 false = (.established, some .largeOrSerious) ∧
    mkInc 9_999_999 true = (.established, some .largeOrSerious) ∧
    mkInc 10_000_000 true = (.established, some .hugeOrSerious) ∧
    mkInc 19_999_999 false = (.established, some .largeOrSerious) ∧
    mkInc 20_000_000 false = (.established, some .hugeOrSerious) ∧
    mkInc 149_999_999 true = (.established, some .hugeOrSerious) ∧
    mkInc 150_000_000 true = (.established, some .especiallyHugeOrSerious) ∧
    mkInc 299_999_999 false = (.established, some .hugeOrSerious) ∧
    mkInc 300_000_000 false = (.established, some .especiallyHugeOrSerious) ∧
    -- 第388条之一第2款离职国家工作人员及其近亲属、关系密切人必须利用原职权或地位形成的便利条件
    mkFormer .formerStateFunctionary .established .established = (.established, some .largeOrSerious) ∧
    mkFormer .formerOfficialCloseRelative .established .established = (.established, some .largeOrSerious) ∧
    mkFormer .formerOfficialCloselyRelatedPerson .negated .established = (.negated, none) ∧
    -- 与第385条第1款索贿不同，第388条之一即便系索取财物，不谋取不正当利益仍不构成犯罪
    mkFormer .formerStateFunctionary .established .negated = (.negated, none) ∧
    influenceBriberyCustodialBounds.expected .largeOrSerious = ⟨0, some 36, false, false⟩ ∧
    influenceBriberyCustodialBounds.expected .hugeOrSerious = ⟨36, some 84, false, false⟩ ∧
    influenceBriberyCustodialBounds.expected .especiallyHugeOrSerious = ⟨84, some 180, false, false⟩ := by
  decide

-- 受贿罪四档与利用影响力受贿罪三档在共用数额情节输入下的档位对齐引理
private theorem passive_vs_influence_layered_alignment
    (e a300 rest3 t2 loss : FactStatus) (hLossDet : loss ≠ .undetermined) :
    let liab := FactStatus.established.and e
    let t3 := a300.or rest3
    let t4 := a300.and loss
    let rInf := layered3 liab t3 t2
      InfluenceBriberyTier.especiallyHugeOrSerious .hugeOrSerious .largeOrSerious
    let rPas := layered4 liab t4 t3 t2
      PassiveBriberyTier.especiallyHugeWithExtremeLoss .especiallyHugeOrSerious
      .hugeOrSerious .largeOrSerious
    (rInf.2 = some .largeOrSerious → rPas.2 = some .largeOrSerious) ∧
    (rInf.2 = some .hugeOrSerious → rPas.2 = some .hugeOrSerious) ∧
    (a300 ≠ .undetermined → rInf.2 = some .especiallyHugeOrSerious →
      ∃ tPas, rPas.2 = some tPas ∧
        (passiveBriberyCustodialBounds.expected tPas).allowsLife = true) := by
  cases loss with
  | undetermined => exact False.elim (hLossDet rfl)
  | established =>
    cases e <;> cases a300 <;> cases rest3 <;> cases t2 <;> decide
  | negated =>
    cases e <;> cases a300 <;> cases rest3 <;> cases t2 <;> decide

/-- **定理22（第385/386条受贿罪 vs 第388条之一利用影响力受贿罪“同槛异刑”全称分叉定理）**：
在《法释〔2016〕9号》第10条第1款参照适用规则下，对**任意**受贿数额`amountFen`、**任意**已查明加重情节`plot`及**任意**特别重大损失状态`extremeLoss`：
1. **入罪门槛完全重合**：两罪在相同数额与相同情节下的定罪状态恒等（`1_000_000`分加情节或`3_000_000`分无情节）；
2. **第一档主刑重合**：在数额较大/其他较重情节区间，两罪自由刑上限均为`36`个月且均不适用无期或死刑；
3. **第二档上限严格分叉**：在数额巨大/其他严重情节区间（如20万至300万元），利用影响力受贿罪最高有期徒刑为`84`个月（7年），严格低于受贿罪的`120`个月（10年）；
4. **第三/四档终身封顶分叉**：在数额特别巨大/其他特别严重情节区间（如300万元以上，乃至造成特别重大损失），利用影响力受贿罪起刑点为`84`个月（低于受贿罪第三档`120`个月），最高刑恒封顶于`180`个月（15年有期徒刑）且**永不适用无期徒刑或死刑**（`allowsLife = false ∧ allowsDeath = false`），而受贿罪恒开放无期徒刑（`allowsLife = true`，且造成特别重大损失时开放死刑`allowsDeath = true`）！ -/
theorem art385_vs_art388_1_threshold_alignment_and_penalty_divergence
    (amountFen : Nat)
    (plot : BribeAggravatingPlot → FactStatus)
    (extremeLoss : FactStatus)
    (hLossDet : extremeLoss ≠ .undetermined) :
    let f385 : PassiveBriberyFacts := {
      stateFunctionary := .established
      usesOfficialConvenience := .established
      isSolicitation := .negated
      illegalReceipt := .established
      benefitForOthers := .established
      inEconomicDealings := .negated
      violatesStateRegulations := .negated
      kickbackBelongsToIndividual := .negated
      amountFen := amountFen
      aggravatingPlot := plot
      causesEspeciallyHugeNationalPeopleLoss := extremeLoss
    }
    let f388_1 : InfluenceBriberyFacts := {
      subject := some .incumbentCloseRelative
      viaIncumbentOfficialDirectAct := .established
      viaIncumbentAuthorityConvenienceOtherAct := .negated
      viaFormerOfficialOriginalInfluenceOtherAct := .negated
      illegitimateBenefitForRequester := .established
      solicitedProperty := .negated
      acceptedProperty := .established
      amountFen := amountFen
      aggravatingPlot := plot
    }
    let r385 := art385PassiveBriberyEvaluation.expected f385
    let r388_1 := art388_1InfluenceBriberyEvaluation.expected f388_1
    r385.1 = r388_1.1 ∧
    (∀ tInf, r388_1.2 = some tInf →
      (influenceBriberyCustodialBounds.expected tInf).allowsLife = false ∧
      (influenceBriberyCustodialBounds.expected tInf).allowsDeath = false) ∧
    (r388_1.2 = some .largeOrSerious →
      r385.2 = some .largeOrSerious ∧
      passiveBriberyCustodialBounds.expected .largeOrSerious =
        influenceBriberyCustodialBounds.expected .largeOrSerious) ∧
    (r388_1.2 = some .hugeOrSerious →
      r385.2 = some .hugeOrSerious ∧
      (influenceBriberyCustodialBounds.expected .hugeOrSerious).maxFixedMonths = some 84 ∧
      (passiveBriberyCustodialBounds.expected .hugeOrSerious).maxFixedMonths = some 120) ∧
    (r388_1.2 = some .especiallyHugeOrSerious →
      (influenceBriberyCustodialBounds.expected .especiallyHugeOrSerious).minFixedMonths = 84 ∧
      (influenceBriberyCustodialBounds.expected .especiallyHugeOrSerious).maxFixedMonths = some 180 ∧
      ∃ tPas, r385.2 = some tPas ∧
        (passiveBriberyCustodialBounds.expected tPas).allowsLife = true) := by
  intro f385 f388_1 r385 r388_1
  have hAlign := passive_vs_influence_layered_alignment
    ((atLeastStatus 3_000_000 amountFen).or
      ((atLeastStatus 1_000_000 amountFen).and (anyBribeAggravatingPlot plot)))
    (atLeastStatus 300_000_000 amountFen)
    ((atLeastStatus 150_000_000 amountFen).and (anyBribeAggravatingPlot plot))
    ((atLeastStatus 20_000_000 amountFen).or
      ((atLeastStatus 10_000_000 amountFen).and (anyBribeAggravatingPlot plot)))
    extremeLoss hLossDet
  have h300Det : atLeastStatus 300_000_000 amountFen ≠ .undetermined := by
    unfold atLeastStatus; split <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (art385PassiveBriberyEvaluation.expected f385).1 =
      (art388_1InfluenceBriberyEvaluation.expected f388_1).1
    unfold art385PassiveBriberyEvaluation art388_1InfluenceBriberyEvaluation
    dsimp only [f385, f388_1]
    rw [layered4_fst, layered3_fst]
    rfl
  · intro tInf _
    cases tInf <;> decide
  · intro hLo
    exact ⟨hAlign.1 hLo, rfl⟩
  · intro hMid
    exact ⟨hAlign.2.1 hMid, rfl, rfl⟩
  · intro hHi
    exact ⟨rfl, rfl, hAlign.2.2 h300Det hHi⟩

-- 全模块8项加重情节、5类特定贵重财物、第1款第2通道及未决三值传播回归，封锁枚举臂与连接词变异。
example :
    -- 八项加重情节逐一可独立触发1万元入罪门槛
    ([BribeAggravatingPlot.priorPartyOrAdminDiscipline,
      .priorIntentionalCrimeProsecution,
      .proceedsUsedForIllegalActivity,
      .refusesDisclosureBlockingRecovery,
      .adverseImpactOrSeriousConsequences,
      .repeatedSolicitation,
      .illegitimateBenefitCausingPublicLoss,
      .promotionOrPostAdjustment].all fun target =>
        (art385PassiveBriberyEvaluation.expected {
          stateFunctionary := .established
          usesOfficialConvenience := .established
          isSolicitation := .negated
          illegalReceipt := .established
          benefitForOthers := .established
          inEconomicDealings := .negated
          violatesStateRegulations := .negated
          kickbackBelongsToIndividual := .negated
          amountFen := 1_000_000
          aggravatingPlot := fun p => if p == target then .established else .negated
          causesEspeciallyHugeNationalPeopleLoss := .negated
        }) == (.established, some .largeOrSerious)) = true ∧
    -- 五类特定贵重财物在票据不全时均触发价格认定，非特定财物且价值明确时不触发
    ([SpecificLuxuryCategory.jewelry, .jade, .calligraphyAndPainting, .watch, .preciousMetal].all
      fun c =>
        luxuryRequiresPriceAppraisal.expected
          ⟨.negated, some c, .negated, .established, .established⟩ == .established) = true ∧
    luxuryRequiresPriceAppraisal.expected
      ⟨.negated, none, .negated, .negated, .negated⟩ = .negated ∧
    -- 第388条之一第1款现职关系密切人利用职权地位便利条件通过其他国家工作人员履职通道同样成立犯罪
    art388_1InfluenceBriberyEvaluation.expected {
      subject := some .incumbentCloselyRelatedPerson
      viaIncumbentOfficialDirectAct := .negated
      viaIncumbentAuthorityConvenienceOtherAct := .established
      viaFormerOfficialOriginalInfluenceOtherAct := .negated
      illegitimateBenefitForRequester := .established
      solicitedProperty := .negated
      acceptedProperty := .established
      amountFen := 3_000_000
      aggravatingPlot := fun _ => .negated
    } = (.established, some .largeOrSerious) ∧
    art388_1InfluenceBriberyEvaluation.expected {
      subject := none
      viaIncumbentOfficialDirectAct := .established
      viaIncumbentAuthorityConvenienceOtherAct := .established
      viaFormerOfficialOriginalInfluenceOtherAct := .established
      illegitimateBenefitForRequester := .established
      solicitedProperty := .established
      acceptedProperty := .established
      amountFen := 5_000_000
      aggravatingPlot := fun _ => .negated
    } = (.negated, none) ∧
    -- 跨职务路径识别在主体或通过他职行为未确立、或隶属关系未决时返回none
    classifyInterOfficialOfficeRoute.expected {
      stateFunctionary := .negated
      throughOtherOfficialAct := .established
      hasOfficeSubordinationOrConstraint := .established
      usesAuthorityOrStatusConvenience := .established
      isSolicitation := .established
      acceptedProperty := .negated
      legitimateBenefitSoughtOrPromised := .established
      actualOrPromisedIllegitimateBenefit := .established
      knowingSpecificIllegitimateRequest := .established
      relayedRequestToOtherOfficial := .established
      amountFen := 5_000_000
      aggravatingPlot := fun _ => .negated
      causesEspeciallyHugeNationalPeopleLoss := .negated
    } = none ∧
    classifyInterOfficialOfficeRoute.expected {
      stateFunctionary := .established
      throughOtherOfficialAct := .established
      hasOfficeSubordinationOrConstraint := .undetermined
      usesAuthorityOrStatusConvenience := .established
      isSolicitation := .established
      acceptedProperty := .negated
      legitimateBenefitSoughtOrPromised := .established
      actualOrPromisedIllegitimateBenefit := .established
      knowingSpecificIllegitimateRequest := .established
      relayedRequestToOtherOfficial := .established
      amountFen := 5_000_000
      aggravatingPlot := fun _ => .negated
      causesEspeciallyHugeNationalPeopleLoss := .negated
    } = none ∧
    -- 单位名义收受在个人归属未决但达标未决时保持未决，在收受事实否定时返回否定
    routeUnitNamedReceipt.expected {
      stateFunctionaryUsingOffice := .established
      qualifyingStateUnit := .established
      receivedInUnitName := .established
      solicitedOrBenefitEstablished := .established
      personalPossessionPurpose := .undetermined
      proceedsBelongToIndividual := .negated
      meetsPersonalBriberyThreshold := .established
      meetsUnitBriberySeriousThreshold := .established
    } = (.undetermined, none) ∧
    routeUnitNamedReceipt.expected {
      stateFunctionaryUsingOffice := .established
      qualifyingStateUnit := .established
      receivedInUnitName := .negated
      solicitedOrBenefitEstablished := .established
      personalPossessionPurpose := .undetermined
      proceedsBelongToIndividual := .negated
      meetsPersonalBriberyThreshold := .established
      meetsUnitBriberySeriousThreshold := .established
    } = (.negated, none) := by
  decide

-- 法源条号、款号定位、解释完整性与明列词项在位性机器回归，防止任何条号或增设号漂移。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun t =>
        (t.provision.article, t.provision.paragraph)
    [bribePropertyKinds.reading,
     benefitSeekingGrounds.reading,
     benefitForOthersEstablished.reading,
     bribeAggravatingPlots.reading,
     passiveBriberyModalities.reading,
     passiveBriberyTiers.reading,
     cumulativeBribeAmountFen.reading,
     unitNameBribeCharges.reading,
     routeUnitNamedReceipt.reading,
     specificRelatedPersonBriberyIntent.reading,
     postReceiptDisposalDoesNotExcludeBribery.reading,
     passiveBriberyConcurrentMalfeasance.reading,
     art385PassiveBriberyEvaluation.reading,
     solicitationMandatoryHeavierPunishment.reading,
     passiveBriberyCustodialBounds.reading,
     passiveBriberyDeathSentenceRegimes.reading,
     evaluatePassiveBriberyDeathModality.reading,
     equityExpectedReturnBribeFen.reading,
     specificLuxuryCategories.reading,
     luxuryRequiresPriceAppraisal.reading,
     bribeItemRecognizedAmountFen.reading,
     interOfficialBriberyRoutes.reading,
     classifyInterOfficialOfficeRoute.reading,
     art388MediatedBriberyLiability.reading,
     influencePeddlingSubjects.reading,
     influenceBriberyTiers.reading,
     art388_1InfluenceBriberyEvaluation.reading,
     influenceBriberyCustodialBounds.reading].map positions =
    [[(12, "1"), (385, "1")],
     [(13, "1"), (13, "1.1"), (13, "1.2"), (13, "1.3"), (13, "2"), (385, "1")],
     [(13, "2"), (13, "1"), (13, "1.1"), (13, "1.2"), (13, "1.3"), (385, "1")],
     [(1, "3"), (1, "2.2"), (1, "2.3"), (1, "2.4"), (1, "2.5"), (1, "2.6"),
      (1, "3.1"), (1, "3.2"), (1, "3.3"), (386, "1")],
     [(385, "1"), (385, "2")],
     [(383, "1"), (383, "1.1"), (383, "1.2"), (383, "1.3"), (386, "1")],
     [(15, "2"), (15, "1"), (386, "1")],
     [(387, "1"), (385, "1")],
     [(15, "1"), (385, "1"), (387, "1")],
     [(16, "2"), (25, "1"), (385, "1")],
     [(16, "1"), (385, "1")],
     [(17, "1"), (385, "1")],
     [(385, "1"), (385, "2"), (386, "1"), (383, "1.3"),
      (1, "1"), (1, "3"), (2, "1"), (2, "3"), (3, "1"), (3, "3")],
     [(386, "1"), (385, "1")],
     [(386, "1"), (383, "1.1"), (383, "1.2"), (383, "1.3"), (45, "1")],
     [(4, "1"), (4, "2"), (4, "3"), (383, "4")],
     [(4, "2"), (4, "1"), (4, "3"), (383, "4")],
     [(11, "2"), (11, "1"), (386, "1")],
     [(12, "1"), (12, "2")],
     [(12, "2"), (12, "1")],
     [(12, "3"), (11, "1"), (12, "2"), (386, "1")],
     [(388, "1"), (385, "1")],
     [(14, "1"), (388, "1"), (385, "1")],
     [(13, "1"), (14, "1"), (388, "1"), (385, "1"), (386, "1")],
     [(.inserted 388 1, "1"), (.inserted 388 1, "2")],
     [(.inserted 388 1, "1")],
     [(10, "1"), (.inserted 388 1, "1"), (.inserted 388 1, "2"),
      (1, "1"), (1, "3"), (2, "1"), (3, "1")],
     [(.inserted 388 1, "1"), (45, "1")]] := rfl

end CnLaw.Semantics.Criminal.GeneralProvisions.BribeAcceptanceAndInfluence
