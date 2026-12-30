import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

namespace CnLaw.Semantics.VatOwnAgriculturalProducts
open CnLaw CnLaw.LawSource

@[legal_source] def art24Item1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "1.1"⟩
  quotation := "（一）农业生产者销售的自产农产品，农业机耕、排灌、病虫害防治、植物保护、农牧保险以及相关技术培训业务，家禽、牲畜、水生动物的配种和疾病防治；"

@[legal_source] def art24Para2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "2"⟩
  quotation := "前款规定的免税项目具体标准由国务院规定。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 38, "1"⟩
  quotation := "本法自2026年1月1日起施行。《中华人民共和国增值税暂行条例》同时废止。"

/- VAT Act art. 24(1)(1), first limb only; Implementing Regulation art. 26.
   https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
   https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
   MOF/STA Announcement 2026 No. 10, II(1)1 and II(2)1(4), first sentence:
   https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html
   Product classification under 2026 No. 9, Annex 1, agricultural products:
   https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zzs/202602/t479282.html
   Item-level evidence only. No determination of other relief, accounting,
   waiver, tax due, agricultural services or purchasing-side credits. -/

@[legal_model, legal_non_action] inductive Activity | planting | harvesting | raising | catching
  deriving DecidableEq, Repr

/-- One externally classified provenance. Direct means the seller itself
    performed the activity for this lot, not merely that it is a farmer.
    Purchases are ordinary cases after special attribution has been ruled out.
    Do not classify ordinary purchases of supplies as purchased produce.
    For a cooperative verify legal establishment and registration of the seller,
    producer membership in that same cooperative and production of this lot.
    Leave mixed, disputed and other special arrangements unresolved. -/
@[legal_model, legal_non_action] inductive Origin
  | direct (activity : Activity) (ownOutput : Option Bool)
  | purchasedForResale
  | producedOrProcessedFromPurchasedProduce
  | cooperative (lawfullyEstablishedAndRegistered producerIsMember producedByMember : Option Bool)
  | unresolved
  deriving DecidableEq, Repr

@[legal_model] structure Sale where
  year : Nat
  /-- Applicable versions and one verified domestic sale by an identified
      unit or individual, with evidence linked to the same seller and lot. -/
  verifiedScope : Option Bool
  /-- Sold product itself, not merely an input or a generic 9% rate. -/
  primaryUnderAnnex : Option Bool
  origin : Origin

@[legal_model, legal_non_action] inductive Finding
  | directOutput (activity : Activity)
  | cooperativeOutput
  | outsidePrimaryProducts
  | resaleExcluded
  | purchasedInputExcluded
  deriving DecidableEq, Repr

@[legal_model] def InScope (s : Sale) : Prop :=
  2026 ≤ s.year ∧ s.verifiedScope = some true

instance (s : Sale) : Decidable (InScope s) := by unfold InScope; infer_instance

/-- Non-matches concern this item only; none leaves the case for review.
    The cooperative rule does not inherit the open-ended direct-sale window. -/
@[legal_model] def assess (s : Sale) : Option Finding :=
  if InScope s then
    match s.primaryUnderAnnex with
    | none => none
    | some false => some .outsidePrimaryProducts
    | some true =>
      match s.origin with
      | .direct a (some true) => some (.directOutput a)
      | .purchasedForResale => some .resaleExcluded
      | .producedOrProcessedFromPurchasedProduce => some .purchasedInputExcluded
      | .cooperative (some true) (some true) (some true) =>
        if s.year ≤ 2027 then some .cooperativeOutput else none
      | _ => none
  else none

theorem outside (s : Sale) (h : ¬ InScope s) : assess s = none := by
  simp [assess, h]

theorem unknown_product (s : Sale) (h : s.primaryUnderAnnex = none) : assess s = none := by
  simp [assess, h]

theorem nonprimary_iff (s : Sale) :
    assess s = some .outsidePrimaryProducts ↔ InScope s ∧ s.primaryUnderAnnex = some false := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem direct_iff (s : Sale) (a : Activity) :
    assess s = some (.directOutput a) ↔ InScope s ∧ s.primaryUnderAnnex = some true ∧
      s.origin = .direct a (some true) := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  all_goals split <;> simp_all

theorem cooperative_iff (s : Sale) :
    assess s = some .cooperativeOutput ↔ InScope s ∧ s.primaryUnderAnnex = some true ∧
      s.origin = .cooperative (some true) (some true) (some true) ∧ s.year ≤ 2027 := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem resale_iff (s : Sale) :
    assess s = some .resaleExcluded ↔ InScope s ∧ s.primaryUnderAnnex = some true ∧
      s.origin = .purchasedForResale := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem purchased_input_iff (s : Sale) :
    assess s = some .purchasedInputExcluded ↔ InScope s ∧ s.primaryUnderAnnex = some true ∧
      s.origin = .producedOrProcessedFromPurchasedProduce := by
  unfold assess
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem unresolved_origin (s : Sale) (hp : s.primaryUnderAnnex = some true)
    (ho : s.origin = .unresolved) : assess s = none := by
  simp [assess, hp, ho]

theorem incomplete_direct (s : Sale) (a : Activity) (v : Option Bool)
    (hp : s.primaryUnderAnnex = some true) (ho : s.origin = .direct a v)
    (hv : v ≠ some true) : assess s = none := by
  rcases v with _ | (_ | _) <;> simp_all [assess]

theorem cooperative_refusal (s : Sale) (r m p : Option Bool)
    (hp : s.primaryUnderAnnex = some true) (ho : s.origin = .cooperative r m p) :
    assess s = none ↔ ¬ InScope s ∨ 2027 < s.year ∨
      r ≠ some true ∨ m ≠ some true ∨ p ≠ some true := by
  unfold assess
  rw [hp, ho]
  split <;> simp_all
  split <;> simp_all
  grind

@[legal_auxiliary "回归算例的销售输入构造"] private def sale (o : Origin) : Sale := ⟨2026, some true, some true, o⟩
@[legal_auxiliary "回归算例的合作社销售输入"] private def coop : Sale := sale (.cooperative (some true) (some true) (some true))
@[legal_auxiliary "回归算例的种植销售输入"] private def crop : Sale := sale (.direct .planting (some true))

example : assess crop = some (.directOutput .planting) := by decide
example : assess {crop with year := 2025} = none := by decide
example : assess {crop with year := 2028} = some (.directOutput .planting) := by decide
example : assess {crop with primaryUnderAnnex := none} = none := by decide
example : assess {crop with primaryUnderAnnex := some false} =
    some .outsidePrimaryProducts := by decide
example : assess {crop with verifiedScope := none} = none := by decide
example : assess (sale (.direct .harvesting none)) = none := by decide
example : assess (sale (.direct .raising (some false))) = none := by decide
example : assess (sale (.direct .catching (some true))) = some (.directOutput .catching) := by decide
example : assess (sale .purchasedForResale) = some .resaleExcluded := by decide
example : assess (sale .producedOrProcessedFromPurchasedProduce) =
    some .purchasedInputExcluded := by decide
example : assess (sale .unresolved) = none := by decide
example : assess coop = some .cooperativeOutput := by decide
example : assess {coop with year := 2027} = some .cooperativeOutput := by decide
example : assess {coop with year := 2028} = none := by decide
example : assess (sale (.cooperative none (some true) (some true))) = none := by decide
example : assess (sale (.cooperative (some true) (some false) (some true))) = none := by decide
example : assess (sale (.cooperative (some true) (some true) none)) = none := by decide

/-- 第24条第一款第一项首分句的项目级模型绑定：主法源为增值税法原文，
实施条例与公告为配套标准。仅判断该项项目条件，不判断最终免税、
单独核算、放弃优惠、应纳税额、农业服务或购进抵扣。 -/
@[legal_model] def assessModel : LegalModel (Sale → Option Finding) :=
  LegalModel.literal art24Item1
    "农业生产者销售自产农产品属免税项目；自产限于销售者本人直接从事植物种植、收割或动物饲养、捕捞所得，外购初级农产品及用外购农产品生产加工的初级农产品不在该项范围，农民专业合作社销售本社成员生产的初级农产品在2026—2027年按自产处理。"
    "仅核验单笔已核实境内销售的该项项目条件；产品是否属初级农产品、证据与销售者及批次的关联、适用版本由外部核定。混合、争议及其他特殊归属保留未决，不推定免税或应税。"
    assess
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 26, "1"⟩,
        "增值税法第二十四条第一款第一项所称农业生产者，是指从事农业生产的单位和个人；农产品，是指初级农产品。"⟩,
        .companionNorm, "国务院依第24条第二款规定的具体标准：农业生产者与初级农产品的口径。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.1"⟩,
        "《中华人民共和国增值税法实施条例》（以下简称增值税法实施条例）第二十六条所称从事农业生产，是指直接从事植物的种植、收割和动物的饲养、捕捞；初级农产品，是指《财政部 税务总局关于增值税征税具体范围有关事项的公告》（财政部 税务总局公告2026年第9号）附件1《适用9%增值税税率货物范围注释》中的农产品。"⟩,
        .companionNorm, "公告第二条第一项第1点：直接从事的四类农业生产活动与初级农产品范围。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.1"⟩,
        "纳税人销售外购的初级农产品，以及用外购农产品生产、加工的初级农产品，不属于本项目免征增值税的范围，应当按照规定缴纳增值税。"⟩,
        .companionNorm, "外购及用外购农产品生产加工的初级农产品排除于该项。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "2.1.4"⟩,
        "农民专业合作社销售本社成员生产的初级农产品，属于农业生产者销售的自产农产品。"⟩,
        .companionNorm, "公告第二条第二项第1点第（4）目，2026年1月1日至2027年12月31日期间适用；合作社须依法设立和登记。"⟩,
      ⟨art24Para2, .relatedProvision, "免税项目具体标准由国务院规定，实施条例与公告据此细化。"⟩,
      ⟨art38, .relatedProvision, "增值税法自2026年1月1日起施行，模型年份下限据此。"⟩])
    (externalFacts := ["销售者身份、产品初级农产品分类、生产活动与批次归属、合作社设立登记与成员关系、适用版本及证据关联。"])


attribute [legal_auxiliary "混合、争议及其他特殊归属的待核状态，非原文明列值"] Origin.unresolved
attribute [legal_auxiliary "非初级农产品的项目外结论分类，非原文明列值"] Finding.outsidePrimaryProducts

/-! ## 枚举构造子映射（接力第二块）

角色均为非动作：生产活动类别、来源归属与项目结论属条件/客体分类。
带载荷构造子列明该条适用的实际参数值（直接从事且自产确认、合作社
三要件确认），不从样本推断其他参数组合。 -/

@[legal_model] def activities : LegalModel (List Activity) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.1"⟩,
      "《中华人民共和国增值税法实施条例》（以下简称增值税法实施条例）第二十六条所称从事农业生产，是指直接从事植物的种植、收割和动物的饲养、捕捞；初级农产品，是指《财政部 税务总局关于增值税征税具体范围有关事项的公告》（财政部 税务总局公告2026年第9号）附件1《适用9%增值税税率货物范围注释》中的农产品。"⟩
    "从事农业生产限于直接从事植物种植、收割和动物饲养、捕捞四类活动。"
    "活动类别与批次归属由外部核定。"
    [.planting, .harvesting, .raising, .catching]
    (supporting := [⟨art24Item1, .relatedProvision, "第一项自产农产品的具体标准。"⟩])

@[legal_model] def activitiesMapping : LegalModel.EnumerationMapping activities :=
  activities.mapAtoms
    [("植物的种植", .planting), ("收割", .harvesting),
     ("动物的饲养", .raising), ("捕捞", .catching)]

@[legal_model] def origins : LegalModel (List Origin) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.1"⟩,
      "《中华人民共和国增值税法实施条例》（以下简称增值税法实施条例）第二十六条所称从事农业生产，是指直接从事植物的种植、收割和动物的饲养、捕捞；初级农产品，是指《财政部 税务总局关于增值税征税具体范围有关事项的公告》（财政部 税务总局公告2026年第9号）附件1《适用9%增值税税率货物范围注释》中的农产品。"⟩
    "来源归属：销售者本人直接从事四类生产活动所得、外购转售、用外购农产品生产加工、合作社成员生产。"
    "仅列明自产确认与合作社三要件确认的参数值；混合、争议归属保留待核，不推定。"
    [.direct .planting (some true), .direct .harvesting (some true),
     .direct .raising (some true), .direct .catching (some true),
     .purchasedForResale, .producedOrProcessedFromPurchasedProduce,
     .cooperative (some true) (some true) (some true)]
    (supporting := [
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.1"⟩,
        "纳税人销售外购的初级农产品，以及用外购农产品生产、加工的初级农产品，不属于本项目免征增值税的范围，应当按照规定缴纳增值税。"⟩,
        .companionNorm, "外购及用外购农产品生产加工的排除归属。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "2.1.4"⟩,
        "农民专业合作社销售本社成员生产的初级农产品，属于农业生产者销售的自产农产品。"⟩,
        .companionNorm, "合作社成员生产归属，2026—2027年适用。"⟩,
      ⟨art24Item1, .relatedProvision, "第一项自产农产品的具体标准。"⟩])

@[legal_model] def originsMapping : LegalModel.EnumerationMapping origins :=
  origins.mapAtoms
    [("直接从事植物的种植", .direct .planting (some true)),
     ("收割", .direct .harvesting (some true)),
     ("动物的饲养", .direct .raising (some true)),
     ("捕捞", .direct .catching (some true)),
     ("销售外购的初级农产品", .purchasedForResale),
     ("用外购农产品生产、加工的初级农产品", .producedOrProcessedFromPurchasedProduce),
     ("农民专业合作社销售本社成员生产的初级农产品",
      .cooperative (some true) (some true) (some true))]

@[legal_model] def findings : LegalModel (List Finding) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.1"⟩,
      "《中华人民共和国增值税法实施条例》（以下简称增值税法实施条例）第二十六条所称从事农业生产，是指直接从事植物的种植、收割和动物的饲养、捕捞；初级农产品，是指《财政部 税务总局关于增值税征税具体范围有关事项的公告》（财政部 税务总局公告2026年第9号）附件1《适用9%增值税税率货物范围注释》中的农产品。"⟩
    "项目结论：四类直接生产自产、合作社成员生产、外购转售排除、用外购农产品生产加工排除。"
    "仅该项项目结论；非初级农产品结论为范围外分类，不在本表。"
    [.directOutput .planting, .directOutput .harvesting,
     .directOutput .raising, .directOutput .catching,
     .cooperativeOutput, .resaleExcluded, .purchasedInputExcluded]
    (supporting := [
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.1"⟩,
        "纳税人销售外购的初级农产品，以及用外购农产品生产、加工的初级农产品，不属于本项目免征增值税的范围，应当按照规定缴纳增值税。"⟩,
        .companionNorm, "外购及用外购农产品生产加工的排除结论。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "2.1.4"⟩,
        "农民专业合作社销售本社成员生产的初级农产品，属于农业生产者销售的自产农产品。"⟩,
        .companionNorm, "合作社成员生产结论，2026—2027年适用。"⟩,
      ⟨art24Item1, .relatedProvision, "第一项自产农产品的具体标准。"⟩])

@[legal_model] def findingsMapping : LegalModel.EnumerationMapping findings :=
  findings.mapAtoms
    [("直接从事植物的种植", .directOutput .planting),
     ("收割", .directOutput .harvesting),
     ("动物的饲养", .directOutput .raising),
     ("捕捞", .directOutput .catching),
     ("农民专业合作社销售本社成员生产的初级农产品", .cooperativeOutput),
     ("销售外购的初级农产品", .resaleExcluded),
     ("用外购农产品生产、加工的初级农产品", .purchasedInputExcluded)]

end CnLaw.Semantics.VatOwnAgriculturalProducts
