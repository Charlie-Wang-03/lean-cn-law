import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 《中华人民共和国烟草专卖法》从收购到运输的主体与许可
2015-04-24 第三次修正并施行。https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html
第7、9、10条先分烟叶，再查同一笔收购。第12、14至16条分开核对开办、
年度超产及批零许可。第21条分别查持证和承运。均不判断处罚。
第12、15条逐件核对中央或省级批准文件，不据此认定不存在其他审批。
事实未核或证据冲突用 undetermined，分类或数量缺证用 none。
-/

namespace CnLaw.Semantics.TobaccoMonopoly.SupplyPermits
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

@[legal_model, legal_non_action] inductive Leaf where
  | flueCured | listedSunAir | unlistedSunAir
  deriving DecidableEq, Repr

@[legal_model] def leafKinds :
    LegalModel (List Leaf) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 7 "1"
        "本法所称烟叶是指生产烟草制品所需的烤烟和名晾晒烟"
     methods := [.literal]
     conclusion := "按名录区分晾晒烟，生产用途另核。"
     scopeNote := "仅作本句的分类依据。" },
   [.flueCured, .listedSunAir]⟩

@[legal_model] def leafKindsTerms : LegalModel.EnumerationMapping leafKinds :=
  { entries := [("烤烟", [.flueCured]),
                ("名晾晒烟", [.listedSunAir])] }

@[legal_model] def marketKind :
    LegalModel (List Leaf) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 7 "2"
        "未列入名晾晒烟名录的其他晾晒烟可以在集市贸易市场出售。"
     methods := [.literal]
     conclusion := "集市出售许可指向名录外的其他晾晒烟。"
     scopeNote := "仅作本句的分类依据。" },
   [.unlistedSunAir]⟩

@[legal_model] def marketKindTerms : LegalModel.EnumerationMapping marketKind :=
  { entries := [("未列入名晾晒烟名录的其他晾晒烟", [.unlistedSunAir])] }

@[legal_model] def leafScope :
    LegalModel (Option Leaf → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 7 "1"
        "本法所称烟叶是指生产烟草制品所需的烤烟和名晾晒烟，名晾晒烟的名录由国务院烟草专卖行政主管部门规定。"
     methods := [.literal, .systematic]
     supporting := [⟨marketKind.reading.source, .relatedProvision, "集市出售不以生产用途为条件。"⟩]
     conclusion := "先查生产所需与法定品种，再独立查集市出售明文许可。"
     scopeNote := "第二项否定只说明第2款未给出该许可。"
     externalFacts := ["品种、主管部门名录归属和生产烟草制品所需事实。"] },
   fun kind needed =>
     match kind with
     | none => (needed.and .undetermined, .undetermined)
     | some k => (needed.and (.ofBool (decide (k ∈ leafKinds.expected))),
                  .ofBool (decide (k ∈ marketKind.expected)))⟩

theorem catalogue_switch (n : FactStatus) :
    leafScope.expected (some .flueCured) n = (n, .negated) ∧
    leafScope.expected (some .listedSunAir) n = (n, .negated) ∧
    leafScope.expected (some .unlistedSunAir) n = (.negated, .established) ∧
    leafScope.expected none n = (n.and .undetermined, .undetermined) := by
  cases n <;> decide

@[legal_model, legal_non_action] inductive Buyer where
  | company | entrustedUnit | otherUnit | individual
  deriving DecidableEq, Repr

@[legal_model] def contractParties :
    LegalModel (List Buyer) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 9 "2"
        "烟草公司或者其委托单位应当与烟叶种植者签订烟叶收购合同。"
     methods := [.literal]
     conclusion := "买方限公司或受其委托的单位。"
     scopeNote := "仅作本句的分类依据。" },
   [.company, .entrustedUnit]⟩

@[legal_model] def contractPartiesTerms : LegalModel.EnumerationMapping contractParties :=
  { entries := [("烟草公司", [.company]),
                ("其委托单位", [.entrustedUnit])] }

@[legal_model, legal_non_action] inductive Term where
  | area | price
  deriving DecidableEq, Repr

@[legal_model] def requiredTerms :
    LegalModel (List Term) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 9 "2"
        "烟叶收购合同应当约定烟叶种植面积、烟叶收购价格。"
     methods := [.literal]
     conclusion := "合同应同时约定两项内容。"
     scopeNote := "仅作本句的分类依据。" },
   [.area, .price]⟩

@[legal_model] def termMapping : LegalModel.EnumerationMapping requiredTerms :=
  { entries := [("烟叶种植面积", [.area]),
                ("烟叶收购价格", [.price])] }

@[legal_model] def contract :
    LegalModel (Option Buyer → FactStatus → FactStatus → (Term → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 9 "2"
        "烟草公司或者其委托单位应当与烟叶种植者签订烟叶收购合同。烟叶收购合同应当约定烟叶种植面积、烟叶收购价格。"
     methods := [.literal, .systematic]
     supporting := [⟨leafScope.reading.source, .relatedProvision, "取第一项核定标的。"⟩]
     conclusion := "第一项是本笔烟叶交易的签约义务，第二项核对与种植者签约且列齐条款。"
     scopeNote := "第二项只在主体和标的适用时评价，不判断合同效力。"
     externalFacts := ["买方、法定烟叶、与种植者签约和各项约定。"] },
   fun buyer leaf signed term =>
     let duty := leaf.and (match buyer with
       | none => .undetermined
       | some b => .ofBool (decide (b ∈ contractParties.expected)))
     (duty, if duty = .established then
       signed.and (FactStatus.all (requiredTerms.expected.map term)) else .undetermined)⟩

theorem contract_complete (b : Option Buyer) (leaf signed : FactStatus) (t : Term → FactStatus) :
    (contract.expected b leaf signed t).2 = .established ↔
      (b = some .company ∨ b = some .entrustedUnit) ∧ leaf = .established ∧
      signed = .established ∧ t .area = .established ∧ t .price = .established := by
  cases b with
  | none => cases leaf <;> simp [contract, FactStatus.and_eq_established_iff] <;> decide
  | some b =>
    cases b <;> cases leaf <;>
      simp [contract, contractParties, requiredTerms, FactStatus.ofBool, FactStatus.all, FactStatus.and_eq_established_iff] <;>
      decide

@[legal_model] def buyers :
    LegalModel (List Buyer) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 10 "1"
        "烟叶由烟草公司或者其委托单位按照国家规定的收购标准统一收购"
     methods := [.literal]
     conclusion := "统一收购主体和收购标准分别核实。"
     scopeNote := "仅作本句的分类依据。" },
   [.company, .entrustedUnit]⟩

@[legal_model] def buyersTerms : LegalModel.EnumerationMapping buyers :=
  { entries := [("烟草公司", [.company]),
                ("其委托单位", [.entrustedUnit])] }

@[legal_model] def excluded :
    LegalModel (List Buyer) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 10 "1"
        "其他单位和个人不得收购。"
     methods := [.literal]
     conclusion := "禁止收购指向其余单位和个人。"
     scopeNote := "仅作本句的分类依据。" },
   [.otherUnit, .individual]⟩

@[legal_model] def excludedTerms : LegalModel.EnumerationMapping excluded :=
  { entries := [("其他单位", [.otherUnit]),
                ("个人", [.individual])] }

@[legal_model] def purchase :
    LegalModel (Option Buyer → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 10 "1"
        "烟叶由烟草公司或者其委托单位按照国家规定的收购标准统一收购，其他单位和个人不得收购。"
     methods := [.literal, .systematic]
     supporting := [⟨leafScope.reading.source, .relatedProvision, "仅第一项成立时属于本法烟叶。"⟩]
     conclusion := "分别查其他主体收购禁令和统一收购的主体、国家标准两项条件。"
     scopeNote := "第二项不判断收购站点批准等其他要求。"
     externalFacts := ["买方、法定烟叶、符合国家收购标准。"] },
   fun buyer leaf standard =>
     match buyer with
     | none => (leaf.and .undetermined, .undetermined)
     | some b =>
       (leaf.and (.ofBool (decide (b ∈ excluded.expected))),
        if leaf = .established then
          (FactStatus.ofBool (decide (b ∈ buyers.expected))).and standard else .undetermined)⟩

/-- 烟叶交易分列禁购与按标准收购，买方未知时仍可由非烟叶事实排除禁购。 -/
theorem purchase_status (buyer : Option Buyer) (leaf standard : FactStatus) :
    purchase.expected buyer leaf standard =
      match buyer with
      | some .company | some .entrustedUnit =>
        (.negated, if leaf = .established then standard else .undetermined)
      | some .otherUnit | some .individual =>
        (leaf, if leaf = .established then .negated else .undetermined)
      | none => (if leaf = .negated then .negated else .undetermined, .undetermined) := by
  cases buyer with
  | none => cases leaf <;> rfl
  | some b => cases b <;> cases leaf <;> cases standard <;> rfl

theorem buyer_split (b : Buyer) (s : FactStatus) :
    purchase.expected (some b) .established s =
      if b = .company ∨ b = .entrustedUnit then (.negated, s)
      else (.established, .negated) := by
  cases b <;> cases s <;> decide

theorem unknown_buyer (s : FactStatus) (t : Term → FactStatus) :
    purchase.expected none .established s = (.undetermined, .undetermined) ∧
    contract.expected none .established s t = (.undetermined, .undetermined) := by
  constructor <;> rfl

@[legal_model] def fullPurchase :
    LegalModel (Option Buyer → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 10 "2"
        "烟草公司及其委托单位对烟叶种植者按照烟叶收购合同约定的种植面积生产的烟叶，应当按照合同约定的收购价格，全部收购，不得压级压价，并妥善处理收购烟叶发生的纠纷。"
     methods := [.literal, .systematic]
     supporting := [⟨contractParties.reading.source, .relatedProvision, "复用同一买方身份范围。"⟩]
     conclusion := "按约定面积生产触发全收义务，另核是否按约定价格全收。"
     scopeNote := "不以价格缺失免除全收义务，不评价压级压价或纠纷处理。"
     externalFacts := ["买方、烟叶范围、种植者按合同约定面积生产、实际按合同价格全收。"] },
   fun buyer leaf withinArea performed =>
     let duty := (contract.expected buyer leaf .undetermined (fun _ => .undetermined)).1.and withinArea
     (duty, if duty = .established then performed else .undetermined)⟩

theorem area_controls (b : Option Buyer) (leaf area performed : FactStatus) :
    (fullPurchase.expected b leaf area performed).1 = .established ↔
      (b = some .company ∨ b = some .entrustedUnit) ∧ leaf = .established ∧ area = .established := by
  simp only [fullPurchase, contract, FactStatus.and_eq_established_iff]
  cases b with
  | none => cases leaf <;> cases area <;> decide
  | some b => cases b <;> cases leaf <;> cases area <;> decide

/-- 只改变名录事实，其他个人的收购禁令随之改变。 -/
theorem catalogue_purchase (s : FactStatus) :
    (purchase.expected (some .individual)
      (leafScope.expected (some .listedSunAir) .established).1 s).1 = .established ∧
    (purchase.expected (some .individual)
      (leafScope.expected (some .unlistedSunAir) .established).1 s).1 = .negated ∧
    (purchase.expected (some .individual)
      (leafScope.expected none .established).1 s).1 = .undetermined := by
  cases s <;> decide

theorem agreed_price (p : FactStatus) :
    fullPurchase.expected (some .company) .established .established p = (.established, p) ∧
    fullPurchase.expected (some .company) .established .undetermined p =
      (.undetermined, .undetermined) := by
  cases p <;> decide

example : fullPurchase.expected (some .entrustedUnit) .established .established .undetermined =
    (.established, .undetermined) := by decide

@[legal_model, legal_non_action] inductive Authority where
  | central | provincial
  deriving DecidableEq, Repr

@[legal_model] def productionOffice :
    LegalModel (List Authority) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 12 "1"
        "开办烟草制品生产企业，必须经国务院烟草专卖行政主管部门批准"
     methods := [.literal]
     conclusion := "开办审批只列国务院主管部门。"
     scopeNote := "仅作本句的分类依据。" },
   [.central]⟩

@[legal_model] def productionOfficeTerms : LegalModel.EnumerationMapping productionOffice :=
  { entries := [("国务院烟草专卖行政主管部门", [.central])] }

@[legal_model] def production :
    LegalModel (Option Authority → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 12 "1"
        "开办烟草制品生产企业，必须经国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证，并经工商行政管理部门核准登记；其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续。未取得烟草专卖生产企业许可证的，工商行政管理部门不得核准登记。"
     methods := [.literal]
     conclusion := "分开核验开办所需批准、取证、登记三项和无证时禁止核准登记。"
     scopeNote := "限开办生产企业。无证已登记不能补足要件，不判断登记效力。"
     externalFacts := ["本次批准文件的机关、取得生产企业许可证、工商核准登记。未查明批准机关填空。"] },
   fun office licensed registered =>
     let approval := match office with
       | none => FactStatus.undetermined
       | some x => .ofBool (decide (x ∈ productionOffice.expected))
     (approval.and (licensed.and registered), licensed.not)⟩

/-- 开办须中央批准、领证并登记，登记禁令只取决于是否无证。 -/
theorem production_status (office : Option Authority) (licensed registered : FactStatus) :
    production.expected office licensed registered =
      let approval := match office with
        | some .central => FactStatus.established
        | some .provincial => FactStatus.negated
        | none => FactStatus.undetermined
      (FactStatus.all [approval, licensed, registered], licensed.not) := by
  cases office with
  | none => cases registered <;> rfl
  | some a => cases a <;> cases registered <;> rfl

theorem opening_iff (o : Option Authority) (l d : FactStatus) :
    (production.expected o l d).1 = .established ↔
      o = some .central ∧ l = .established ∧ d = .established := by
  cases o with
  | none => cases l <;> cases d <;> decide
  | some x => cases x <;> cases l <;> cases d <;> decide

theorem no_registration (o : Option Authority) (d : FactStatus) :
    production.expected o .negated d = (.negated, .established) := by
  cases o with
  | none => cases d <;> decide
  | some x => cases x <;> cases d <;> decide

@[legal_model, legal_non_action] inductive Product where
  | cigarette | cigar
  deriving DecidableEq, Repr

@[legal_model] def planProducts :
    LegalModel (List Product) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 14 "1"
        "烟草制品生产企业根据市场销售情况，需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准。"
     methods := [.literal]
     conclusion := "两类制品适用年度总量控制。"
     scopeNote := "仅作本句的分类依据。" },
   [.cigarette, .cigar]⟩

@[legal_model] def planProductsTerms : LegalModel.EnumerationMapping planProducts :=
  { entries := [("卷烟", [.cigarette]),
                ("雪茄烟", [.cigar])] }

@[legal_model] def annual :
    LegalModel (Option Nat → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 14 "1"
        "烟草制品生产企业根据市场销售情况，需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准。"
     methods := [.literal]
     conclusion := "拟产量严格大于计划且有市场销售需要，触发报国务院烟草专卖行政主管部门批准的要求。第二项查触发且未获该批准。"
     scopeNote := "限企业卷烟、雪茄烟年度总量。未触发本句不能推出可自行超产。"
     externalFacts := ["同一企业同一年度同一精确计量单位的计划与拟产总量、市场需要、该次中央批准。"] },
   fun plan proposed market approved =>
     let excess := match plan, proposed with
       | some n, some q => FactStatus.ofBool (decide (q > n))
       | _, _ => .undetermined
     let duty := market.and excess
     (duty, duty.and approved.not)⟩

/-- 与共享的严格上界比较使用同一口径。 -/
example (n q : Nat) :
    (annual.expected (some n) (some q) .established .negated).1 =
      .ofBool (Bound.holds ⟨.gt, n, .count, ⟨"企业年度总量", "同一单位"⟩⟩ q) := by
  exact FactStatus.established_and _

/-- 是否须报批只看市场需要和超量事实，取得批准不改变这一判断。 -/
theorem annual_approval_duty_eq (plan proposed : Option Nat) (m a : FactStatus) :
    (annual.expected plan proposed m a).1 = m.and (match plan, proposed with
      | some n, some q => FactStatus.ofBool (decide (n < q))
      | _, _ => .undetermined) := by
  cases plan <;> cases proposed <;> rfl

/-- 单独核对缺批违反。超量且有市场需要时，批准待核则违反也待核。 -/
theorem annual_missing_approval_eq (plan proposed : Option Nat) (m a : FactStatus) :
    (annual.expected plan proposed m a).2 = (m.and (match plan, proposed with
      | some n, some q => FactStatus.ofBool (decide (n < q))
      | _, _ => .undetermined)).and a.not := by
  cases plan <;> cases proposed <;> rfl

-- 若已批准且超计划至少 2 就把首项改为否，拟产 102 时会错误地得到双否。
example (a : FactStatus) :
    annual.expected (some 100) (some 100) .established a = (.negated, .negated) ∧
    annual.expected (some 100) (some 101) .established a = (.established, a.not) ∧
    annual.expected (some 100) (some 102) .established a = (.established, a.not) := by
  cases a <;> decide

example :
    annual.expected (some 100) (some 102) .established .established =
      (.established, .negated) ∧
    annual.expected (some 100) (some 102) .established .undetermined =
      (.established, .undetermined) := by decide

theorem excess_iff (n q : Nat) (m a : FactStatus) :
    (annual.expected (some n) (some q) m a).2 = .established ↔
      m = .established ∧ n < q ∧ a = .negated := by
  by_cases h : n < q
  · cases m <;> cases a <;> simp [annual, GT.gt, h] <;> decide
  · cases m <;> cases a <;> simp [annual, GT.gt, h] <;> decide

theorem plan_edges (n : Nat) (a : FactStatus) :
    annual.expected (some (n+1)) (some n) .established a = (.negated, .negated) ∧
    annual.expected (some n) (some n) .established a = (.negated, .negated) ∧
    annual.expected (some n) (some (n+1)) .established a = (.established, a.not) := by
  cases a <;> simp [annual, GT.gt, show ¬ n + 1 < n by omega] <;> decide

theorem missing_total (x : Option Nat) (m a : FactStatus) :
    (annual.expected none x m a).1 = m.and .undetermined ∧
    (annual.expected x none m a).1 = m.and .undetermined := by
  cases x <;> constructor <;> rfl

@[legal_model] def wholesaleOffices :
    LegalModel (List Authority) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 15 "1"
        "经营烟草制品批发业务的企业，必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准"
     methods := [.literal]
     conclusion := "两级均列入，具体权限依经营地域判断。"
     scopeNote := "仅作本句的分类依据。" },
   [.central, .provincial]⟩

@[legal_model] def wholesaleOfficesTerms : LegalModel.EnumerationMapping wholesaleOffices :=
  { entries := [("国务院烟草专卖行政主管部门", [.central]),
                ("省级烟草专卖行政主管部门", [.provincial])] }

@[legal_model] def wholesale :
    LegalModel (Option Authority → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 15 "1"
        "经营烟草制品批发业务的企业，必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准，取得烟草专卖批发企业许可证，并经工商行政管理部门核准登记。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"1679", "2023-07-20"⟩ 12 "1"
        "申请领取烟草专卖批发企业许可证，进行跨省、自治区、直辖市经营的，应当向省级烟草专卖行政主管部门提出申请，由省级烟草专卖行政主管部门审查签署意见，报国务院烟草专卖行政主管部门审批发证。",
        .companionNorm, "跨省由国务院主管部门审批发证。"⟩,
       ⟨.inEdition ⟨"1679", "2023-07-20"⟩ 12 "2"
        "申请领取烟草专卖批发企业许可证，在省、自治区、直辖市范围内经营的，应当向企业所在地烟草专卖行政主管部门提出申请，由企业所在地烟草专卖行政主管部门审查签署意见，报省级烟草专卖行政主管部门审批发证。",
        .companionNorm, "省内由省级审批发证。"⟩]
     conclusion := "依实施条例第12条按跨省与否分配审批权，再查批发证及登记。"
     scopeNote := "限烟草制品批发企业，只核审批发证层级及持证登记，不核申请与初审。"
     externalFacts := ["本次批准文件的机关、跨省级区域经营、批发许可证、工商核准登记。"] },
   fun office across licensed registered =>
     let competent := match office with
       | none => FactStatus.undetermined
       | some x => (FactStatus.ofBool (decide (x ∈ wholesaleOffices.expected))).and
           (if x = Authority.central then across else across.not)
     competent.and (licensed.and registered)⟩

/-- 跨省批发由中央审批，省内由省级审批，两者均须持证登记。 -/
theorem wholesale_status (office : Option Authority) (across licensed registered : FactStatus) :
    wholesale.expected office across licensed registered =
      let approval := match office with
        | some .central => across
        | some .provincial => across.not
        | none => FactStatus.undetermined
      FactStatus.all [approval, licensed, registered] := by
  cases office with
  | none => cases registered <;> rfl
  | some a => cases a <;> cases across <;> cases registered <;> rfl

theorem wholesale_iff (o : Option Authority) (c l d : FactStatus) :
    wholesale.expected o c l d = .established ↔
      ((o = some .central ∧ c = .established) ∨ (o = some .provincial ∧ c = .negated)) ∧
      l = .established ∧ d = .established := by
  cases o with
  | none => cases c <;> cases l <;> cases d <;> decide
  | some x => cases x <;> cases c <;> cases l <;> cases d <;> decide

theorem provincial_limits (c : FactStatus) :
    production.expected (some .provincial) .established .established = (.negated, .negated) ∧
    wholesale.expected (some .provincial) c .established .established = c.not := by
  cases c <;> decide

@[legal_model, legal_non_action] inductive Retailer where
  | enterprise | individual
  deriving DecidableEq, Repr

@[legal_model] def retailers :
    LegalModel (List Retailer) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 16 "1"
        "经营烟草制品零售业务的企业或者个人"
     methods := [.literal]
     conclusion := "零售申请主体同时涵盖企业与个人。"
     scopeNote := "仅作本句的分类依据。" },
   [.enterprise, .individual]⟩

@[legal_model] def retailersTerms : LegalModel.EnumerationMapping retailers :=
  { entries := [("企业", [.enterprise]),
                ("个人", [.individual])] }

/-- 顺次给出法律中的受托县工商、已设县烟草主管部门路径，
以及实施细则中的县局、地市局办理路径。每项只查相应机关条件。 -/

@[legal_model] def retail :
    LegalModel (Option Retailer → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 16 "1"
        "经营烟草制品零售业务的企业或者个人，由县级人民政府工商行政管理部门根据上一级烟草专卖行政主管部门的委托，审查批准发给烟草专卖零售许可证。已经设立县级烟草专卖行政主管部门的地方，也可以由县级烟草专卖行政主管部门审查批准发给烟草专卖零售许可证。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "stma-2020-205" "烟草专卖许可证管理办法实施细则",
          "2021-03-31", 9, "1"⟩, "申请人申请领取烟草专卖零售许可证，从事烟草制品零售业务的，由其经营场所所在地县级烟草专卖局受理、审查和审批。"⟩,
          .companionNorm, "通常办理机关。"⟩,
       ⟨⟨⟨.pending "stma-2020-205" "烟草专卖许可证管理办法实施细则",
          "2021-03-31", 9, "2"⟩, "申请人经营场所所在地未设立县级烟草专卖局的，由地市级烟草专卖局受理、审查和审批。"⟩,
          .companionNorm, "未设县局的办理机关。"⟩]
     conclusion := "也可以保留委托路径。另据细则第9条按经营场所所在地是否设县局分流。"
     scopeNote := "分列法律与细则，不推定工商职权承继或具体许可有效。"
     externalFacts := ["零售申请人身份、上一级烟草主管部门对县工商的委托、当地县级烟草主管部门设立。"] },
   fun applicant mandate county =>
     match applicant with
     | some x => if x ∈ retailers.expected then (mandate, county, county, county.not)
         else (.undetermined, .undetermined, .undetermined, .undetermined)
     | none => (.undetermined, .undetermined, .undetermined, .undetermined)⟩

theorem retail_routes (x : Retailer) (d : FactStatus) :
    retail.expected (some x) d .established = (d, .established, .established, .negated) ∧
    retail.expected (some x) d .negated = (d, .negated, .negated, .established) ∧
    retail.expected (some x) d .undetermined = (d, .undetermined, .undetermined, .undetermined) := by
  cases x <;> cases d <;> decide

theorem applicant_missing (d c : FactStatus) :
    retail.expected none d c = (.undetermined, .undetermined, .undetermined, .undetermined) := rfl

/-- 无县局、无委托时，第16条两条路径均未满足，细则仍给出地市局。 -/
theorem city_fallback (x : Retailer) :
    retail.expected (some x) .negated .negated =
      (.negated, .negated, .negated, .established) := by
  cases x <;> decide

@[legal_model, legal_non_action] inductive Issuer where
  | department | authorizedBody
  deriving DecidableEq, Repr

@[legal_model] def issuers :
    LegalModel (List Issuer) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 21 "1"
        "托运或者自运烟草专卖品必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证"
     methods := [.literal]
     conclusion := "授权机构须有本次签发权限。"
     scopeNote := "仅作本句的分类依据。" },
   [.department, .authorizedBody]⟩

@[legal_model] def issuersTerms : LegalModel.EnumerationMapping issuers :=
  { entries := [("烟草专卖行政主管部门", [.department]),
                ("烟草专卖行政主管部门授权的机构", [.authorizedBody])] }

@[legal_model] def transport :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Issuer → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_010", "2015-04-24"⟩ 21 "1"
        "托运或者自运烟草专卖品必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证；无准运证的，承运人不得承运。"
     methods := [.literal]
     conclusion := "依次判断持证义务、所持凭证是否满足要求、无证时承运人禁令。自运本身不推出存在承运人。"
     scopeNote := "限烟草专卖品。证件须按本次运输核定，不能只凭纸面存在认定有效。承运人身份独立核实。"
     externalFacts := ["托运、自运、持有本次有效准运证、签发主体类别、拟承运人身份。"] },
   fun consigned self held issuer carrier =>
     let duty := consigned.or self
     let competent := match issuer with
       | none => FactStatus.undetermined
       | some x => .ofBool (decide (x ∈ issuers.expected))
     let proof := held.and competent
     (duty, if duty = .established then proof else .undetermined,
       if carrier = .established then held.not else .undetermined)⟩

/-- 托运或自运触发持证要求，签发方未知时保留疑问，承运禁令另按承运身份及持证事实判断。 -/
theorem transport_status (consigned self held : FactStatus) (issuer : Option Issuer)
    (carrier : FactStatus) :
    transport.expected consigned self held issuer carrier =
      let valid := if issuer.isSome then held else held.and .undetermined
      (consigned.or self,
       if consigned = .established ∨ self = .established then valid else .undetermined,
       if carrier = .established then held.not else .undetermined) := by
  simp only [transport, FactStatus.or_eq_established_iff]
  cases issuer with
  | none => rfl
  | some a => cases a <;> cases held <;> rfl

theorem permit_duty (c s h k : FactStatus) (i : Option Issuer) :
    (transport.expected c s h i k).1 = .established ↔
      c = .established ∨ s = .established := by
  change c.or s = .established ↔ _
  cases c <;> cases s <;> decide

theorem issuer_check (i : Issuer) (s k : FactStatus) :
    (transport.expected .established s .established (some i) k).2.1 = .established ∧
    (transport.expected .established s .established none k).2.1 = .undetermined := by
  cases i <;> cases s <;> constructor <;> rfl

/-- 自运持证但签发方不明时，凭证是否符合要求仍待核。 -/
theorem self_transport_unknown_issuer (c k : FactStatus) :
    (transport.expected c .established .established none k).2.1 = .undetermined := by
  cases c <;> rfl

-- 仅自运时，不能把签发方缺证误判为凭证合格或不合格。
example : transport.expected .negated .established .established none .negated =
    (.established, .undetermined, .undetermined) := by decide

theorem carrier_bar (c s h k : FactStatus) (i : Option Issuer) :
    (transport.expected c s h i k).2.2 = .established ↔
      k = .established ∧ h = .negated := by
  change (if k = .established then h.not else FactStatus.undetermined) = _ ↔ _
  cases k <;> cases h <;> decide

example : transport.expected .negated .established .negated none .negated =
    (.established, .negated, .undetermined) := by decide

-- 防止相邻条文或配套规范的条号误植。这里只回归定位，判断结果由上面的定理检验。
example :
    [leafKinds.reading, marketKind.reading, leafScope.reading,
     contractParties.reading, requiredTerms.reading, contract.reading,
     buyers.reading, excluded.reading, purchase.reading, fullPurchase.reading,
     productionOffice.reading, production.reading, planProducts.reading, annual.reading,
     wholesaleOffices.reading, wholesale.reading, retailers.reading, retail.reading,
     issuers.reading, transport.reading].map (fun r => r.source.provision.article) =
      [7, 7, 7, 9, 9, 9, 10, 10, 10, 10, 12, 12, 14, 14, 15, 15, 16, 16, 21, 21] := by
  rfl

example :
    (wholesale.reading.supporting ++ retail.reading.supporting).map
      (fun s => (s.source.provision.article, s.source.provision.paragraph)) =
      [(12, "1"), (12, "2"), (9, "1"), (9, "2")] := by
  rfl

/-! ## 补充条款实质规则（第9条第1款、第12条第1款变更注销、第14条计划下达与调整） -/

/-- 第9条第1款：烟叶收购计划下达权与禁止其他单位和个人变更。 -/
@[legal_model] def leafPlanControl :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 9) "1"
    "烟叶收购计划由县级以上地方人民政府计划部门根据国务院计划部门下达的计划下达，其他单位和个人不得变更。").literalModel
    "第一项核对县级以上地方人民政府计划部门依据国务院计划部门计划下达收购计划；第二项核对非上述有权主体擅自变更收购计划的禁令触发。"
    "不推定具体收购计划数额。"
    (fun isCountyPlusPlanning basedOnStateCouncilPlan altersPlan =>
      (isCountyPlusPlanning.and basedOnStateCouncilPlan,
       isCountyPlusPlanning.not.and altersPlan))
    (externalFacts := ["主体是否为县级以上地方人民政府计划部门、是否依据国务院计划部门计划、是否变更计划。"])

theorem leafPlanControl_iff (dept based alters : FactStatus) :
    ((leafPlanControl.expected dept based alters).1 = .established ↔
      dept = .established ∧ based = .established) ∧
    ((leafPlanControl.expected dept based alters).2 = .established ↔
      dept = .negated ∧ alters = .established) := by
  cases dept <;> cases based <;> cases alters <;> decide

/-- 第12条第1款第二句：烟草制品生产企业分立、合并、撤销的审批与变更/注销登记要件。 -/
@[legal_model] def enterpriseRestructuring :
    LegalModel (FactStatus → Option Authority → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 12) "1"
    "其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续。").literalModel
    "烟草制品生产企业发生分立、合并或撤销时，须同时取得国务院烟草专卖行政主管部门批准并向工商行政管理部门办理变更或注销登记手续。"
    "限烟草制品生产企业分立、合并、撤销情形。"
    (fun restructuring office aicFiling =>
      let centralApproved := match office with
        | some .central => FactStatus.established
        | some .provincial => .negated
        | none => .undetermined
      FactStatus.all [restructuring, centralApproved, aicFiling])
    (externalFacts := ["是否发生分立合并撤销、批准机关级别及是否办理工商变更或注销登记。"])

theorem enterpriseRestructuring_iff (r : FactStatus) (o : Option Authority) (f : FactStatus) :
    (enterpriseRestructuring.expected r o f = .established ↔
      r = .established ∧ o = some .central ∧ f = .established) ∧
    (enterpriseRestructuring.expected r o f = .negated ↔
      r = .negated ∨ o = some .provincial ∨ f = .negated) := by
  cases o with
  | none => cases r <;> cases f <;> decide
  | some a => cases a <;> cases r <;> cases f <;> decide

/-- 第14条第1款（下达与禁超产）与第2款（分等级分种类卷烟产量指标调整边界）。 -/
@[legal_model] def planAllocationAndAdjustment :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "2"
    "全国烟草总公司根据国务院计划部门下达的年度总产量计划向省级烟草公司下达分等级、分种类的卷烟产量指标。省级烟草公司根据全国烟草总公司下达的分等级、分种类的卷烟产量指标，结合市场销售情况，向烟草制品生产企业下达分等级、分种类的卷烟产量指标。烟草制品生产企业可以根据市场销售情况，在该企业的年度总产量计划的范围内，对分等级、分种类的卷烟产量指标适当调整。").literalModel
    "第一项核对地方人民政府向生产企业下达超产任务的禁令触发；第二项核对企业在年度总产量计划范围内结合市场销售情况适当调整分等级分种类卷烟产量指标的许可条件。"
    "超产审批要件仍见 `annual`。"
    (fun localGovExtraQuota isManufacturer marketNeed withinAnnualTotal =>
      (localGovExtraQuota, FactStatus.all [isManufacturer, marketNeed, withinAnnualTotal]))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "1"
        "地方人民政府不得向烟草制品生产企业下达超产任务。") "第14条第1款明文禁止地方人民政府下达超产任务。"])
    (externalFacts := ["地方人民政府是否下达超产任务、企业身份、市场销售需要及是否未突破本企业年度总产量计划。"])

theorem planAllocationAndAdjustment_iff (lg mfr mkt within : FactStatus) :
    ((planAllocationAndAdjustment.expected lg mfr mkt within).1 = .established ↔
      lg = .established) ∧
    ((planAllocationAndAdjustment.expected lg mfr mkt within).2 = .established ↔
      mfr = .established ∧ mkt = .established ∧ within = .established) ∧
    ((planAllocationAndAdjustment.expected lg mfr mkt within).2 = .negated ↔
      mfr = .negated ∨ mkt = .negated ∨ within = .negated) := by
  cases lg <;> cases mfr <;> cases mkt <;> cases within <;> decide

/-! ## 逐条机器核验投影（第7、9、10、12、14、15、16、21条）

第7条第1款上游抽取未在结构化字段中保留“本法所称”，第16条上游抽取遗漏“经营烟草制品零售业务的企业或者个人”及“也可以由”，
三处均将带投影映射收窄至已抽取原文并将遗漏短语另作无投影字符映射，如实保留部分核验状态。 -/

@[legal_model, legal_non_action] inductive SupplyPermitNormClause where
  | art7p1LawScope
  | art7p1DefBody
  | art7p2MarketSale
  | art9p1PlanIssue
  | art9p1NoChange
  | art9p2SignContract
  | art9p2ContractTerms
  | art10p1UnifiedBuy
  | art10p1BanOthers
  | art10p2FullBuy
  | art12p1Opening
  | art12p1Restructure
  | art12p1NoRegWithoutLic
  | art14p1CentralPlan
  | art14p1ProvPlan
  | art14p1NoLocalExtra
  | art14p1ExceedApproval
  | art14p2CntcQuota
  | art14p2ProvQuota
  | art14p2AdjustQuota
  | art15p1Wholesale
  | art16p1RetailTargetGap
  | art16p1DelegatedAic
  | art16p1OptionalWordGap
  | art16p1CountyCond
  | art16p1CountyApprove
  | art21p1PermitDuty
  | art21p1CarrierBar
  deriving DecidableEq, Repr

-- 第7条
@[legal_model] def nvArt7p1LawScopeModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 7) "1"
    "本法所称").literalModel
    "第7条第1款烟叶定义以本法为适用范围。"
    "上游抽取未在结构化字段中体现“本法所称”，此处单独作无投影字符映射。"
    [.art7p1LawScope]

@[legal_model] def nvArt7p1LawScopeMapping : LegalModel.EnumerationMapping nvArt7p1LawScopeModel :=
  nvArt7p1LawScopeModel.mapSingleExplicit "本法所称" [.art7p1LawScope]

@[legal_model] def nvArt7p1Model : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 7) "1"
    "本法所称烟叶是指生产烟草制品所需的烤烟和名晾晒烟，名晾晒烟的名录由国务院烟草专卖行政主管部门规定。").literalModel
    "第7条第1款界定烤烟与名晾晒烟及名录规定权（不含“本法所称”范围限定）。"
    "仅核对第7条第1款已抽取部分，实质规则见 `leafScope`。"
    [.art7p1DefBody]

@[legal_model] def nvArt7p1Mapping : LegalModel.EnumerationMapping nvArt7p1Model :=
  nvArt7p1Model.mapSingleExplicit
    "烟叶是指生产烟草制品所需的烤烟和名晾晒烟，名晾晒烟的名录由国务院烟草专卖行政主管部门规定"
    [.art7p1DefBody]

@[norm_projection] def nvArt7p1Projection : LegalModel.EnumerationProjection nvArt7p1Model :=
  nvArt7p1Mapping.statement .composition "烟叶"
    (decode := nvArt7p1Mapping.decodeExact
      "是指生产烟草制品所需的烤烟和名晾晒烟，名晾晒烟的名录由国务院烟草专卖行政主管部门规定"
      "烟叶是指生产烟草制品所需的烤烟和名晾晒烟，名晾晒烟的名录由国务院烟草专卖行政主管部门规定")

@[legal_model] def nvArt7p2Model : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 7) "2"
    "未列入名晾晒烟名录的其他晾晒烟可以在集市贸易市场出售。").literalModel
    "未列入名晾晒烟名录的其他晾晒烟可以在集市贸易市场出售。"
    "仅核对第7条第2款，实质规则见 `leafScope`。"
    [.art7p2MarketSale]

@[legal_model] def nvArt7p2Mapping : LegalModel.EnumerationMapping nvArt7p2Model :=
  nvArt7p2Model.mapSingleExplicit "未列入名晾晒烟名录的其他晾晒烟可以在集市贸易市场出售" [.art7p2MarketSale]

@[norm_projection] def nvArt7p2Projection : LegalModel.EnumerationProjection nvArt7p2Model :=
  nvArt7p2Mapping.statement .permission "未列入名晾晒烟名录的其他晾晒烟"
    (decode := nvArt7p2Mapping.decodeExact "可以在集市贸易市场出售"
      "未列入名晾晒烟名录的其他晾晒烟可以在集市贸易市场出售")
    (territorialScope := some "集市贸易市场")

-- 第9条
@[legal_model] def nvArt9p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 9) "1"
    "烟叶收购计划由县级以上地方人民政府计划部门根据国务院计划部门下达的计划下达").literalModel
    "烟叶收购计划由县级以上地方人民政府计划部门依据国务院计划部门计划下达。"
    "仅核对第9条第1款第一分句，实质规则见 `leafPlanControl`。"
    [.art9p1PlanIssue]

@[legal_model] def nvArt9p1aMapping : LegalModel.EnumerationMapping nvArt9p1aModel :=
  nvArt9p1aModel.mapSingleExplicit
    "烟叶收购计划由县级以上地方人民政府计划部门根据国务院计划部门下达的计划下达"
    [.art9p1PlanIssue]

@[norm_projection] def nvArt9p1aProjection : LegalModel.EnumerationProjection nvArt9p1aModel :=
  nvArt9p1aMapping.statement .authority "县级以上地方人民政府计划部门"
    (decode := nvArt9p1aMapping.decodeExact
      "根据国务院计划部门下达的计划下达烟叶收购计划"
      "烟叶收购计划由县级以上地方人民政府计划部门根据国务院计划部门下达的计划下达")

@[legal_model] def nvArt9p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 9) "1"
    "其他单位和个人不得变更。").literalModel
    "其他单位和个人不得变更烟叶收购计划。"
    "仅核对第9条第1款第二分句，实质规则见 `leafPlanControl`。"
    [.art9p1NoChange]

@[legal_model] def nvArt9p1bMapping : LegalModel.EnumerationMapping nvArt9p1bModel :=
  nvArt9p1bModel.mapSingleExplicit "其他单位和个人不得变更" [.art9p1NoChange]

@[norm_projection] def nvArt9p1bProjection : LegalModel.EnumerationProjection nvArt9p1bModel :=
  nvArt9p1bMapping.statement .prohibition "其他单位和个人"
    (decode := nvArt9p1bMapping.decodeExact "不得变更烟叶收购计划" "其他单位和个人不得变更")

@[legal_model] def nvArt9p2aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 9) "2"
    "烟草公司或者其委托单位应当与烟叶种植者签订烟叶收购合同。").literalModel
    "烟草公司或其委托单位应当与烟叶种植者签订烟叶收购合同。"
    "仅核对第9条第2款第一句，实质规则见 `contract`。"
    [.art9p2SignContract]

@[legal_model] def nvArt9p2aMapping : LegalModel.EnumerationMapping nvArt9p2aModel :=
  nvArt9p2aModel.mapSingleExplicit "烟草公司或者其委托单位应当与烟叶种植者签订烟叶收购合同" [.art9p2SignContract]

@[norm_projection] def nvArt9p2aProjection : LegalModel.EnumerationProjection nvArt9p2aModel :=
  nvArt9p2aMapping.statement .duty "烟草公司或者其委托单位"
    (decode := nvArt9p2aMapping.decodeExact "应当与烟叶种植者签订烟叶收购合同"
      "烟草公司或者其委托单位应当与烟叶种植者签订烟叶收购合同")

@[legal_model] def nvArt9p2bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 9) "2"
    "烟叶收购合同应当约定烟叶种植面积、烟叶收购价格。").literalModel
    "烟叶收购合同应当约定种植面积与收购价格。"
    "仅核对第9条第2款第二句，实质规则见 `contract`。"
    [.art9p2ContractTerms]

@[legal_model] def nvArt9p2bMapping : LegalModel.EnumerationMapping nvArt9p2bModel :=
  nvArt9p2bModel.mapSingleExplicit "烟叶收购合同应当约定烟叶种植面积、烟叶收购价格" [.art9p2ContractTerms]

@[norm_projection] def nvArt9p2bProjection : LegalModel.EnumerationProjection nvArt9p2bModel :=
  nvArt9p2bMapping.statement .duty "烟草公司或者其委托单位"
    (decode := nvArt9p2bMapping.decodeExact "烟叶收购合同应当约定烟叶种植面积、烟叶收购价格"
      "烟叶收购合同应当约定烟叶种植面积、烟叶收购价格")

-- 第10条
@[legal_model] def nvArt10p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 10) "1"
    "烟叶由烟草公司或者其委托单位按照国家规定的收购标准统一收购").literalModel
    "烟叶由烟草公司或者其委托单位按国家收购标准统一收购。"
    "仅核对第10条第1款第一分句，实质规则见 `purchase`。"
    [.art10p1UnifiedBuy]

@[legal_model] def nvArt10p1aMapping : LegalModel.EnumerationMapping nvArt10p1aModel :=
  nvArt10p1aModel.mapSingleExplicit "烟叶由烟草公司或者其委托单位按照国家规定的收购标准统一收购" [.art10p1UnifiedBuy]

@[norm_projection] def nvArt10p1aProjection : LegalModel.EnumerationProjection nvArt10p1aModel :=
  nvArt10p1aMapping.statement .duty "烟草公司或者其委托单位"
    (decode := nvArt10p1aMapping.decodeExact "按照国家规定的收购标准统一收购烟叶"
      "烟叶由烟草公司或者其委托单位按照国家规定的收购标准统一收购")

@[legal_model] def nvArt10p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 10) "1"
    "其他单位和个人不得收购。").literalModel
    "其他单位和个人不得收购烟叶。"
    "仅核对第10条第1款第二分句，实质规则见 `purchase`。"
    [.art10p1BanOthers]

@[legal_model] def nvArt10p1bMapping : LegalModel.EnumerationMapping nvArt10p1bModel :=
  nvArt10p1bModel.mapSingleExplicit "其他单位和个人不得收购" [.art10p1BanOthers]

@[norm_projection] def nvArt10p1bProjection : LegalModel.EnumerationProjection nvArt10p1bModel :=
  nvArt10p1bMapping.statement .prohibition "其他单位和个人"
    (decode := nvArt10p1bMapping.decodeExact "不得收购烟叶" "其他单位和个人不得收购")

@[legal_model] def nvArt10p2Model : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 10) "2"
    "烟草公司及其委托单位对烟叶种植者按照烟叶收购合同约定的种植面积生产的烟叶，应当按照合同约定的收购价格，全部收购，不得压级压价，并妥善处理收购烟叶发生的纠纷。").literalModel
    "烟草公司及其委托单位对按合同约定面积生产的烟叶应按约定价全收、不压级压价并妥善处理纠纷。"
    "仅核对第10条第2款，实质规则见 `fullPurchase`。"
    [.art10p2FullBuy]

@[legal_model] def nvArt10p2Mapping : LegalModel.EnumerationMapping nvArt10p2Model :=
  nvArt10p2Model.mapSingleExplicit
    "烟草公司及其委托单位对烟叶种植者按照烟叶收购合同约定的种植面积生产的烟叶，应当按照合同约定的收购价格，全部收购，不得压级压价，并妥善处理收购烟叶发生的纠纷"
    [.art10p2FullBuy]

@[norm_projection] def nvArt10p2Projection : LegalModel.EnumerationProjection nvArt10p2Model :=
  nvArt10p2Mapping.statement .duty "烟草公司及其委托单位"
    (decode := nvArt10p2Mapping.decodeExact
      "对烟叶种植者按照烟叶收购合同约定的种植面积生产的烟叶，应当按照合同约定的收购价格，全部收购，不得压级压价，并妥善处理收购烟叶发生的纠纷"
      "烟草公司及其委托单位对烟叶种植者按照烟叶收购合同约定的种植面积生产的烟叶，应当按照合同约定的收购价格，全部收购，不得压级压价，并妥善处理收购烟叶发生的纠纷")
    (prerequisites := ["烟叶种植者按照烟叶收购合同约定的种植面积生产烟叶"])

-- 第12条
@[legal_model] def nvArt12p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 12) "1"
    "开办烟草制品生产企业，必须经国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证，并经工商行政管理部门核准登记").literalModel
    "开办烟草制品生产企业须经国务院主管部门批准、取得生产许可证并经工商核准登记。"
    "仅核对第12条第1款第一分句，实质规则见 `production`。"
    [.art12p1Opening]

@[legal_model] def nvArt12p1aMapping : LegalModel.EnumerationMapping nvArt12p1aModel :=
  nvArt12p1aModel.mapSingleExplicit
    "开办烟草制品生产企业，必须经国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证，并经工商行政管理部门核准登记"
    [.art12p1Opening]

@[norm_projection] def nvArt12p1aProjection : LegalModel.EnumerationProjection nvArt12p1aModel :=
  nvArt12p1aMapping.statement .duty "开办烟草制品生产企业的申请人"
    (decode := nvArt12p1aMapping.decodeExact
      "必须经国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证，并经工商行政管理部门核准登记"
      "开办烟草制品生产企业，必须经国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证，并经工商行政管理部门核准登记")

@[legal_model] def nvArt12p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 12) "1"
    "其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续。").literalModel
    "烟草制品生产企业分立、合并、撤销须经国务院主管部门批准并办理变更或注销登记。"
    "仅核对第12条第1款第二分句，实质规则见 `enterpriseRestructuring`。"
    [.art12p1Restructure]

@[legal_model] def nvArt12p1bMapping : LegalModel.EnumerationMapping nvArt12p1bModel :=
  nvArt12p1bModel.mapSingleExplicit
    "其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续"
    [.art12p1Restructure]

@[norm_projection] def nvArt12p1bProjection : LegalModel.EnumerationProjection nvArt12p1bModel :=
  nvArt12p1bMapping.statement .duty "烟草制品生产企业"
    (decode := nvArt12p1bMapping.decodeExact
      "其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续"
      "其分立、合并、撤销，必须经国务院烟草专卖行政主管部门批准，并向工商行政管理部门办理变更、注销登记手续")
    (prerequisites := ["企业发生分立、合并、撤销"])

@[legal_model] def nvArt12p1cModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 12) "1"
    "未取得烟草专卖生产企业许可证的，工商行政管理部门不得核准登记。").literalModel
    "未取得烟草专卖生产企业许可证的，工商行政管理部门不得核准登记。"
    "仅核对第12条第1款末句，实质规则见 `production`。"
    [.art12p1NoRegWithoutLic]

@[legal_model] def nvArt12p1cMapping : LegalModel.EnumerationMapping nvArt12p1cModel :=
  nvArt12p1cModel.mapSingleExplicit
    "未取得烟草专卖生产企业许可证的，工商行政管理部门不得核准登记"
    [.art12p1NoRegWithoutLic]

@[norm_projection] def nvArt12p1cProjection : LegalModel.EnumerationProjection nvArt12p1cModel :=
  nvArt12p1cMapping.statement .prohibition "工商行政管理部门"
    (decode := nvArt12p1cMapping.decodeExact
      "未取得烟草专卖生产企业许可证的，不得核准登记"
      "未取得烟草专卖生产企业许可证的，工商行政管理部门不得核准登记")
    (prerequisites := ["未取得烟草专卖生产企业许可证"])

-- 第14条
@[legal_model] def nvArt14p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "1"
    "省、自治区、直辖市的卷烟、雪茄烟年度总产量计划由国务院计划部门下达。").literalModel
    "省级行政区卷烟、雪茄烟年度总产量计划由国务院计划部门下达。"
    "仅核对第14条第1款第一句。"
    [.art14p1CentralPlan]

@[legal_model] def nvArt14p1aMapping : LegalModel.EnumerationMapping nvArt14p1aModel :=
  nvArt14p1aModel.mapSingleExplicit "省、自治区、直辖市的卷烟、雪茄烟年度总产量计划由国务院计划部门下达" [.art14p1CentralPlan]

@[norm_projection] def nvArt14p1aProjection : LegalModel.EnumerationProjection nvArt14p1aModel :=
  nvArt14p1aMapping.statement .authority "国务院计划部门"
    (decode := nvArt14p1aMapping.decodeExact
      "下达省、自治区、直辖市的卷烟、雪茄烟年度总产量计划"
      "省、自治区、直辖市的卷烟、雪茄烟年度总产量计划由国务院计划部门下达")
    (territorialScope := some "省、自治区、直辖市")
    (proceduralTiming := some "年度")

@[legal_model] def nvArt14p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "1"
    "烟草制品生产企业的卷烟、雪茄烟年度总产量计划，由省级烟草专卖行政主管部门根据国务院计划部门下达的计划，结合市场销售情况下达").literalModel
    "生产企业年度总产量计划由省级烟草专卖行政主管部门结合市场销售情况下达。"
    "仅核对第14条第1款第二句前半句。"
    [.art14p1ProvPlan]

@[legal_model] def nvArt14p1bMapping : LegalModel.EnumerationMapping nvArt14p1bModel :=
  nvArt14p1bModel.mapSingleExplicit
    "烟草制品生产企业的卷烟、雪茄烟年度总产量计划，由省级烟草专卖行政主管部门根据国务院计划部门下达的计划，结合市场销售情况下达"
    [.art14p1ProvPlan]

@[norm_projection] def nvArt14p1bProjection : LegalModel.EnumerationProjection nvArt14p1bModel :=
  nvArt14p1bMapping.statement .authority "省级烟草专卖行政主管部门"
    (decode := nvArt14p1bMapping.decodeExact
      "根据国务院计划部门下达的计划，结合市场销售情况下达烟草制品生产企业的卷烟、雪茄烟年度总产量计划"
      "烟草制品生产企业的卷烟、雪茄烟年度总产量计划，由省级烟草专卖行政主管部门根据国务院计划部门下达的计划，结合市场销售情况下达")
    (prerequisites := ["根据国务院计划部门下达的计划", "结合市场销售情况"])
    (proceduralTiming := some "年度")

@[legal_model] def nvArt14p1cModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "1"
    "地方人民政府不得向烟草制品生产企业下达超产任务。").literalModel
    "地方人民政府不得向烟草制品生产企业下达超产任务。"
    "仅核对第14条第1款第二句后半句，实质规则见 `planAllocationAndAdjustment`。"
    [.art14p1NoLocalExtra]

@[legal_model] def nvArt14p1cMapping : LegalModel.EnumerationMapping nvArt14p1cModel :=
  nvArt14p1cModel.mapSingleExplicit "地方人民政府不得向烟草制品生产企业下达超产任务" [.art14p1NoLocalExtra]

@[norm_projection] def nvArt14p1cProjection : LegalModel.EnumerationProjection nvArt14p1cModel :=
  nvArt14p1cMapping.statement .prohibition "地方人民政府"
    (decode := nvArt14p1cMapping.decodeExact "不得向烟草制品生产企业下达超产任务"
      "地方人民政府不得向烟草制品生产企业下达超产任务")

@[legal_model] def nvArt14p1dModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "1"
    "烟草制品生产企业根据市场销售情况，需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准。").literalModel
    "需要超年度总产量计划生产卷烟、雪茄烟的，须经国务院烟草专卖行政主管部门批准。"
    "仅核对第14条第1款末句，实质规则见 `annual`。"
    [.art14p1ExceedApproval]

@[legal_model] def nvArt14p1dMapping : LegalModel.EnumerationMapping nvArt14p1dModel :=
  nvArt14p1dModel.mapSingleExplicit
    "烟草制品生产企业根据市场销售情况，需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准"
    [.art14p1ExceedApproval]

@[norm_projection] def nvArt14p1dProjection : LegalModel.EnumerationProjection nvArt14p1dModel :=
  nvArt14p1dMapping.statement .duty "烟草制品生产企业"
    (decode := nvArt14p1dMapping.decodeExact
      "需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准"
      "烟草制品生产企业根据市场销售情况，需要超过年度总产量计划生产卷烟、雪茄烟，必须经国务院烟草专卖行政主管部门批准")
    (prerequisites := ["根据市场销售情况需要超过年度总产量计划生产"])

@[legal_model] def nvArt14p2aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "2"
    "全国烟草总公司根据国务院计划部门下达的年度总产量计划向省级烟草公司下达分等级、分种类的卷烟产量指标。").literalModel
    "全国烟草总公司向省级烟草公司下达分等级、分种类的卷烟产量指标。"
    "仅核对第14条第2款第一句。"
    [.art14p2CntcQuota]

@[legal_model] def nvArt14p2aMapping : LegalModel.EnumerationMapping nvArt14p2aModel :=
  nvArt14p2aModel.mapSingleExplicit
    "全国烟草总公司根据国务院计划部门下达的年度总产量计划向省级烟草公司下达分等级、分种类的卷烟产量指标"
    [.art14p2CntcQuota]

@[norm_projection] def nvArt14p2aProjection : LegalModel.EnumerationProjection nvArt14p2aModel :=
  nvArt14p2aMapping.statement .authority "全国烟草总公司"
    (decode := nvArt14p2aMapping.decodeExact
      "根据国务院计划部门下达的年度总产量计划向省级烟草公司下达分等级、分种类的卷烟产量指标"
      "全国烟草总公司根据国务院计划部门下达的年度总产量计划向省级烟草公司下达分等级、分种类的卷烟产量指标")
    (prerequisites := ["根据国务院计划部门下达的年度总产量计划"])
    (proceduralTiming := some "年度")

@[legal_model] def nvArt14p2bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "2"
    "省级烟草公司根据全国烟草总公司下达的分等级、分种类的卷烟产量指标，结合市场销售情况，向烟草制品生产企业下达分等级、分种类的卷烟产量指标。").literalModel
    "省级烟草公司结合市场销售情况向生产企业下达分等级、分种类的卷烟产量指标。"
    "仅核对第14条第2款第二句。"
    [.art14p2ProvQuota]

@[legal_model] def nvArt14p2bMapping : LegalModel.EnumerationMapping nvArt14p2bModel :=
  nvArt14p2bModel.mapSingleExplicit
    "省级烟草公司根据全国烟草总公司下达的分等级、分种类的卷烟产量指标，结合市场销售情况，向烟草制品生产企业下达分等级、分种类的卷烟产量指标"
    [.art14p2ProvQuota]

@[norm_projection] def nvArt14p2bProjection : LegalModel.EnumerationProjection nvArt14p2bModel :=
  nvArt14p2bMapping.statement .authority "省级烟草公司"
    (decode := nvArt14p2bMapping.decodeExact
      "根据全国烟草总公司下达的分等级、分种类的卷烟产量指标，结合市场销售情况，向烟草制品生产企业下达分等级、分种类的卷烟产量指标"
      "省级烟草公司根据全国烟草总公司下达的分等级、分种类的卷烟产量指标，结合市场销售情况，向烟草制品生产企业下达分等级、分种类的卷烟产量指标")
    (prerequisites := ["根据全国烟草总公司下达的分等级、分种类的卷烟产量指标", "结合市场销售情况"])

@[legal_model] def nvArt14p2cModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 14) "2"
    "烟草制品生产企业可以根据市场销售情况，在该企业的年度总产量计划的范围内，对分等级、分种类的卷烟产量指标适当调整。").literalModel
    "生产企业可在年度总产量计划范围内结合市场销售情况适当调整分等级、分种类的卷烟产量指标。"
    "仅核对第14条第2款末句，实质规则见 `planAllocationAndAdjustment`。"
    [.art14p2AdjustQuota]

@[legal_model] def nvArt14p2cMapping : LegalModel.EnumerationMapping nvArt14p2cModel :=
  nvArt14p2cModel.mapSingleExplicit
    "烟草制品生产企业可以根据市场销售情况，在该企业的年度总产量计划的范围内，对分等级、分种类的卷烟产量指标适当调整"
    [.art14p2AdjustQuota]

@[norm_projection] def nvArt14p2cProjection : LegalModel.EnumerationProjection nvArt14p2cModel :=
  nvArt14p2cMapping.statement .permission "烟草制品生产企业"
    (decode := nvArt14p2cMapping.decodeExact
      "可以根据市场销售情况，在该企业的年度总产量计划的范围内，对分等级、分种类的卷烟产量指标适当调整"
      "烟草制品生产企业可以根据市场销售情况，在该企业的年度总产量计划的范围内，对分等级、分种类的卷烟产量指标适当调整")
    (prerequisites := ["根据市场销售情况", "在该企业的年度总产量计划的范围内"])

-- 第15条
@[legal_model] def nvArt15p1Model : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 15) "1"
    "经营烟草制品批发业务的企业，必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准，取得烟草专卖批发企业许可证，并经工商行政管理部门核准登记。").literalModel
    "烟草制品批发企业须经中央或省级烟草主管部门批准、取得批发许可证并经工商核准登记。"
    "仅核对第15条，实质规则见 `wholesale`。"
    [.art15p1Wholesale]

@[legal_model] def nvArt15p1Mapping : LegalModel.EnumerationMapping nvArt15p1Model :=
  nvArt15p1Model.mapSingleExplicit
    "经营烟草制品批发业务的企业，必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准，取得烟草专卖批发企业许可证，并经工商行政管理部门核准登记"
    [.art15p1Wholesale]

@[norm_projection] def nvArt15p1Projection : LegalModel.EnumerationProjection nvArt15p1Model :=
  nvArt15p1Mapping.statement .duty "经营烟草制品批发业务的企业"
    (decode := nvArt15p1Mapping.decodeExact
      "必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准，取得烟草专卖批发企业许可证，并经工商行政管理部门核准登记"
      "经营烟草制品批发业务的企业，必须经国务院烟草专卖行政主管部门或者省级烟草专卖行政主管部门批准，取得烟草专卖批发企业许可证，并经工商行政管理部门核准登记")
    (prerequisites := ["经营烟草制品批发业务"])

-- 第16条：上游抽取遗漏“经营烟草制品零售业务的企业或者个人”及“也可以由”，分别作无投影字符映射
@[legal_model] def nvArt16p1TargetGapModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 16) "1"
    "经营烟草制品零售业务的企业或者个人").literalModel
    "第16条第1款适用对象为经营烟草制品零售业务的企业或者个人。"
    "上游抽取记录未保留该对象短语，此处单独作无投影字符映射；完整规则见 `retail`。"
    [.art16p1RetailTargetGap]

@[legal_model] def nvArt16p1TargetGapMapping : LegalModel.EnumerationMapping nvArt16p1TargetGapModel :=
  nvArt16p1TargetGapModel.mapSingleExplicit "经营烟草制品零售业务的企业或者个人" [.art16p1RetailTargetGap]

@[legal_model] def nvArt16p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 16) "1"
    "经营烟草制品零售业务的企业或者个人，由县级人民政府工商行政管理部门根据上一级烟草专卖行政主管部门的委托，审查批准发给烟草专卖零售许可证。").literalModel
    "县级人民政府工商行政管理部门受上一级烟草专卖行政主管部门委托，审查批准发给烟草专卖零售许可证（不含上游省略的对象短语）。"
    "仅核对第16条第1款第一句已抽取部分，完整规则见 `retail`。"
    [.art16p1DelegatedAic]

@[legal_model] def nvArt16p1aMapping : LegalModel.EnumerationMapping nvArt16p1aModel :=
  nvArt16p1aModel.mapSingleExplicit
    "由县级人民政府工商行政管理部门根据上一级烟草专卖行政主管部门的委托，审查批准发给烟草专卖零售许可证"
    [.art16p1DelegatedAic]

@[norm_projection] def nvArt16p1aProjection : LegalModel.EnumerationProjection nvArt16p1aModel :=
  nvArt16p1aMapping.statement .authority "县级人民政府工商行政管理部门"
    (decode := nvArt16p1aMapping.decodeExact
      "根据上一级烟草专卖行政主管部门的委托，审查批准发给烟草专卖零售许可证"
      "由县级人民政府工商行政管理部门根据上一级烟草专卖行政主管部门的委托，审查批准发给烟草专卖零售许可证")
    (prerequisites := ["根据上一级烟草专卖行政主管部门的委托"])

@[legal_model] def nvArt16p1OptGapModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 16) "1"
    "也可以由").literalModel
    "已设县级烟草专卖行政主管部门的地方可并列选择县局审批路径。"
    "上游抽取记录未保留“也可以由”，此处单独作无投影字符映射；双路径规则见 `retail`。"
    [.art16p1OptionalWordGap]

@[legal_model] def nvArt16p1OptGapMapping : LegalModel.EnumerationMapping nvArt16p1OptGapModel :=
  nvArt16p1OptGapModel.mapSingleExplicit "也可以由" [.art16p1OptionalWordGap]

@[legal_model] def nvArt16p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 16) "1"
    "已经设立县级烟草专卖行政主管部门的地方，也可以由县级烟草专卖行政主管部门审查批准发给烟草专卖零售许可证。").literalModel
    "已设立县级烟草专卖行政主管部门的地方由县级烟草专卖行政主管部门审查批准发给零售许可证（不含“也可以由”）。"
    "仅核对第16条第1款第二句已抽取部分，完整规则见 `retail`。"
    [.art16p1CountyCond, .art16p1CountyApprove]

@[legal_model] def nvArt16p1bMapping : LegalModel.EnumerationMapping nvArt16p1bModel :=
  nvArt16p1bModel.mapAtoms
    [("已经设立县级烟草专卖行政主管部门的地方", .art16p1CountyCond),
     ("县级烟草专卖行政主管部门审查批准发给烟草专卖零售许可证", .art16p1CountyApprove)]

@[norm_projection] def nvArt16p1bProjection : LegalModel.EnumerationProjection nvArt16p1bModel :=
  nvArt16p1bMapping.statement .authority "县级烟草专卖行政主管部门"
    (decode := fun text => do
      guard (text == "审查批准发给烟草专卖零售许可证")
      let a ← nvArt16p1bMapping.decode "已经设立县级烟草专卖行政主管部门的地方"
      let b ← nvArt16p1bMapping.decode "县级烟草专卖行政主管部门审查批准发给烟草专卖零售许可证"
      return a ++ b)
    (prerequisites := ["已经设立县级烟草专卖行政主管部门的地方"])

-- 第21条
@[legal_model] def nvArt21p1aModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 21) "1"
    "托运或者自运烟草专卖品必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证").literalModel
    "托运或者自运烟草专卖品必须持有有权机关签发的准运证。"
    "仅核对第21条第1款第一分句，实质规则见 `transport`。"
    [.art21p1PermitDuty]

@[legal_model] def nvArt21p1aMapping : LegalModel.EnumerationMapping nvArt21p1aModel :=
  nvArt21p1aModel.mapSingleExplicit
    "托运或者自运烟草专卖品必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证"
    [.art21p1PermitDuty]

@[norm_projection] def nvArt21p1aProjection : LegalModel.EnumerationProjection nvArt21p1aModel :=
  nvArt21p1aMapping.statement .duty "托运人或者自运人"
    (decode := nvArt21p1aMapping.decodeExact
      "必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证"
      "托运或者自运烟草专卖品必须持有烟草专卖行政主管部门或者烟草专卖行政主管部门授权的机构签发的准运证")
    (prerequisites := ["托运或者自运烟草专卖品"])

@[legal_model] def nvArt21p1bModel : LegalModel (List SupplyPermitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 21) "1"
    "无准运证的，承运人不得承运。").literalModel
    "无准运证的，承运人不得承运。"
    "仅核对第21条第1款第二分句，实质规则见 `transport`。"
    [.art21p1CarrierBar]

@[legal_model] def nvArt21p1bMapping : LegalModel.EnumerationMapping nvArt21p1bModel :=
  nvArt21p1bModel.mapSingleExplicit "无准运证的，承运人不得承运" [.art21p1CarrierBar]

@[norm_projection] def nvArt21p1bProjection : LegalModel.EnumerationProjection nvArt21p1bModel :=
  nvArt21p1bMapping.statement .prohibition "承运人"
    (decode := nvArt21p1bMapping.decodeExact "不得承运无准运证的烟草专卖品" "无准运证的，承运人不得承运")
    (prerequisites := ["无准运证"])

end CnLaw.Semantics.TobaccoMonopoly.SupplyPermits
