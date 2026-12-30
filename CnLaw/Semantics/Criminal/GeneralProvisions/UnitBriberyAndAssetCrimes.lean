import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》单位受贿、对单位行贿、单位行贿、巨额财产来源不明、隐瞒境外存款与私分国有资产犯罪（第387、391、393、395、396条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，与仓库固定语料镜像逐字一致）。

配套司法解释（逐字核对官方公布与仓库司法解释镜像文本）：
1. 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）》
   （2026-05-01 施行，待登记标识 `fashi_2026_graft_ii`）第1、2、4、5、6、7、16、18、19、24条；
2. 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》
   （2016-04-18 施行，待登记标识 `fashi_2016_9`）第1至3条、第7至9条、第20条（供单位行贿转个人行贿罪及假借集体研究私分转贪污罪后的定罪量刑对照）。

阅读与核验导航：
1. **第387条单位受贿罪（《刑法修正案（十二）》两档法定刑扩容）×《解释（二）》第1条、第18条第2款**：
   核验国家机关、国有公司、企业、事业单位、人民团体在第1款“索取、非法收受他人财物，为他人谋取利益”与第2款“在经济往来中，在帐外暗中收受各种名义的回扣、手续费”双通道下的入罪条件；绑定《解释（二）》第1条“情节严重”（20万元，或10万元加5类加重情节之一，直接责任人员处36个月以下并处单位罚金）与“情节特别严重”（200万元，或100万元加5类加重情节之一，直接责任人员处36至120个月并处单位罚金）阶梯；并证成《解释（二）》第18条第2款“单位非法收受财物后，以单位名义集体私分给个人”仍按第387条单位受贿罪定罪从重处罚而不转入第396条；
2. **第391条对单位行贿罪（《刑法修正案（十二）》两档法定刑扩容）×《解释（二）》第2条**：
   建模个人行贿（20万元／10万元加6类情节之一入36个月以下档；200万元／100万元加6类情节之一入36至84个月档）与单位行贿（40万元／20万元加6类情节之一入36个月以下档；400万元／200万元加6类情节之一入36至84个月档）的 `1:2` 双主体阶梯（含向3个以上单位行贿计数门槛）及第2款单位犯罪双罚金结构；
3. **第393条单位行贿罪（《刑法修正案（十二）》两档法定刑与双罚金）×《解释（二）》第4条、第16条转个人行贿罪**：
   核验单位集体决定或实际控制人／主管人员决定且违法所得归单位所有时的两档刑幅（20万元／10万元加5类情节之一处36个月以下，200万元／100万元加5类情节之一处36至120个月，单位与直接责任人员均并处罚金）；并证成第393条后段“因行贿取得的违法所得归个人所有”与《解释（二）》第16条第2款“个人财产和单位财产高度混同，单位通过行贿获得不正当利益实际归个人所有”触发时，罪名转出第393条（上限120个月），转入第389、390条行贿罪（起点降至3万元、最高可达无期徒刑）；
4. **第395条巨额财产来源不明罪与隐瞒境外存款罪 ×《解释（二）》第5条、第6条**：
   以整数分精确核定第1款不能说明来源差额 `unexplainedDiffFen = (财产 + 支出) - (合法收入 + 已说明来源金额)`，绑定“差额巨大”（300万元以上不满1000万元，60个月以下）与“差额特别巨大”（1000万元以上，60至120个月）、差额部分强制追缴及第5条第2款两类从重情节；同时建模第2款隐瞒境外存款折合人民币300万元（`300_000_000` 分）入罪门槛、第6条第2款两类从重情节，以及第6条第3款“被追诉前主动交代并积极配合将存款转回境内”触发“情节较轻”（可转由所在单位或上级主管机关给予行政处分）的双要件合取门禁；
5. **第396条私分国有资产罪、私分罚没财物罪 ×《解释（二）》第7条、第18条第1款、第19条五路定罪分流**：
   建模《解释（二）》第7条一般国有资产（20万元／200万元）与救灾、抢险、防汛、优抚、帮扶、移民、救济、防疫、社会捐助、社会保险基金10类特定款物（10万元／100万元减半）双轨数额标准及两档罚金差异（基础档并处或单处罚金 vs. 加重档必并处罚金）；完整证成《解释（二）》第18条第1款、第18条第2款与第19条五路分流——尤其证明“虽经集体研究，但私分范围仅限于单位领导和管理层人员，且对单位其他人员隐瞒实情”时，第396条第1款国有资产私分与第19条非司法／非行政执法单位罚没财物私分均直接转化为第382、383条贪污罪（最高可至无期徒刑或死刑）。

模型边界：金额统一以整数“分”（`Nat`，`1 元 = 100 分`）表示，零浮点运算与零截断除法。未查明事实在强克林三值逻辑下保持 `.undetermined`（无法短路确定刑档时返回 `none`）。总则自首、立功、追诉时效及跨新旧解释施行案件依从旧兼从轻原则选定基准日等事项，由外部证据与总则规范另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.UnitBriberyAndAssetCrimes

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的充要等价式，供各条要件证明化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 公历整月数落入给定上下限区间（依《刑法》第99条“以上、以下、以内，包括本数”）的通用闭区间核对模型。 -/
@[legal_model] def withinMonthBounds : LegalModel ((Nat × Nat) → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
        "本法所称以上、以下、以内，包括本数。"
     methods := [.literal]
     conclusion := "法定刑幅度上下限按第99条包含本数，给定整月数须同时不低于下限且不超过上限。"
     scopeNote := "供第387、390、391、393、395、396条各档自由刑整月数上下限统一核对。"
     assumptions := ["自由刑按公历整月比较上下限，1年=12个月。"] },
   fun bounds months => decide (bounds.1 ≤ months ∧ months ≤ bounds.2)⟩

/-- “纯数额达标 ∨（数额达减半起点 ∧ 具备法定加重情节）”的强克林三值门槛模型：
纯数额已达 `fullFen` 时无需等待情节查明即短路成立（`.established`）；
数额低于 `halvedFen` 时即便情节未决亦短路否定（`.negated`）；
数额介于 `[halvedFen, fullFen)` 时严格随 `plotStatus` 三值演化。 -/
@[legal_model] def amountOrHalvedPlotGate
    (fullFen halvedFen amountFen : Nat) (plotStatus : FactStatus) : FactStatus :=
  (FactStatus.ofBool (decide (fullFen ≤ amountFen))).or
    ((FactStatus.ofBool (decide (halvedFen ≤ amountFen))).and plotStatus)

/-- 两档阶梯（基础档与加重档）在强克林三值下的选档辅助函数：
基础档未成立时返回 `(baseGate, none)`；基础档已成立时，仅在加重档确证成立或确证否定时输出唯一刑档，加重档未决时保留 `(.established, none)` 失败关闭。 -/
@[legal_model] def selectTwoTierBand {α : Type}
    (baseTier highTier : α) (coreStatus baseGate highGate : FactStatus) :
    FactStatus × Option α :=
  let conv := coreStatus.and baseGate
  if conv = .established then
    match highGate with
    | .established => (.established, some highTier)
    | .negated => (.established, some baseTier)
    | .undetermined => (.established, none)
  else
    (conv, none)

@[legal_auxiliary "布尔转三值逻辑成立的充要等价式"]
private theorem ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

-- 纯数额或减半数额加情节三值门槛成立的充要等价式
private theorem amountOrHalvedPlotGate_iff
    (fullFen halvedFen amountFen : Nat) (plotStatus : FactStatus) :
    amountOrHalvedPlotGate fullFen halvedFen amountFen plotStatus = .established ↔
      fullFen ≤ amountFen ∨ (halvedFen ≤ amountFen ∧ plotStatus = .established) := by
  simp only [amountOrHalvedPlotGate, either, FactStatus.and_eq_established_iff,
    ofBool_eq_established_iff, decide_eq_true_eq]

-- 两档选档函数首分量成立的充要等价式
private theorem selectTwoTierBand_fst_iff {α : Type}
    (baseTier highTier : α) (coreStatus baseGate highGate : FactStatus) :
    (selectTwoTierBand baseTier highTier coreStatus baseGate highGate).1 = .established ↔
      coreStatus = .established ∧ baseGate = .established := by
  cases coreStatus <;> cases baseGate <;> cases highGate <;>
    simp [selectTwoTierBand, FactStatus.and]

/-- 第387条第1款、第391条第1款及第396条第1款共同明列的五类公共部门单位范围。 -/
@[legal_model, legal_non_action] inductive PublicSectorUnitKind where
  | stateOrgan
  | stateOwnedCompany
  | enterprise
  | publicInstitution
  | peoplesOrganization
  deriving DecidableEq, Repr

@[legal_model] def publicSectorUnitKinds : LegalModel (List PublicSectorUnitKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 387 "1"
        "国家机关、国有公司、企业、事业单位、人民团体，索取、非法收受他人财物，为他人谋取利益，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 391 "1"
        "为谋取不正当利益，给予国家机关、国有公司、企业、事业单位、人民团体以财物的，或者在经济往来中，违反国家规定，给予各种名义的回扣、手续费的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第391条第1款对单位行贿罪的受贿方单位范围。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "1"
        "国家机关、国有公司、企业、事业单位、人民团体，违反国家规定，以单位名义将国有资产集体私分给个人，数额较大的，对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处或者单处罚金；数额巨大的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第396条第1款私分国有资产罪的适格单位主体范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第387、391、396条所涉国有及公共单位统一涵盖国家机关、国有公司、企业、事业单位、人民团体五类。"
     scopeNote := "其中的‘企业’依‘国有公司、企业’连称语法指国有企业；非国有公司、企业受贿适用刑法第163条。" },
   [.stateOrgan, .stateOwnedCompany, .enterprise, .publicInstitution, .peoplesOrganization]⟩

@[legal_model] def publicSectorUnitKindTerms :
    LegalModel.EnumerationMapping publicSectorUnitKinds :=
  { entries := [
      ("国家机关", [.stateOrgan]),
      ("国有公司", [.stateOwnedCompany]),
      ("企业", [.enterprise]),
      ("事业单位", [.publicInstitution]),
      ("人民团体", [.peoplesOrganization])] }

/-! ## 一、第387条：单位受贿罪双通道、修正案（十二）两档刑幅与收受财物后集体私分从重规则 -/

/-- 第387条第1款与第2款规定的两类单位受贿行为通道。 -/
@[legal_model, legal_non_action] inductive Art387ConductChannel where
  | solicitOrAcceptForOthersBenefit
  | offBookSecretKickbackOrFee
  deriving DecidableEq, Repr

@[legal_model] def art387ConductChannels : LegalModel (List Art387ConductChannel) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 387 "2"
        "前款所列单位，在经济往来中，在帐外暗中收受各种名义的回扣、手续费的，以受贿论，依照前款的规定处罚。"
     supporting := [
       ⟨publicSectorUnitKinds.reading.source, .relatedProvision,
        "第387条第1款索取或非法收受他人财物并为他人谋取利益的典型单位受贿通道。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位受贿包含第1款索取或非法收受财物并为他人谋取利益，以及第2款在经济往来中帐外暗中收受各种名义回扣、手续费两类通道。"
     scopeNote := "第2款帐外暗中收受回扣、手续费直接以受贿论，无须另行证明‘为他人谋取利益’；已依法如实入账的正常折扣不属本罪。" },
   [.solicitOrAcceptForOthersBenefit, .offBookSecretKickbackOrFee]⟩

@[legal_model] def art387ConductChannelTerms :
    LegalModel.EnumerationMapping art387ConductChannels :=
  { entries := [
      ("索取、非法收受他人财物，为他人谋取利益", [.solicitOrAcceptForOthersBenefit]),
      ("在经济往来中，在帐外暗中收受各种名义的回扣、手续费", [.offBookSecretKickbackOrFee])] }

/-- 《刑法修正案（十二）》扩容后第387条第1款直接责任人员的两档自由刑幅度（单位均判处罚金）。 -/
@[legal_model, legal_non_action] inductive Art387Tier where
  | seriousUpToThreeYearsOrDetention
  | especiallySeriousThreeToTenYears
  deriving DecidableEq, Repr

@[legal_model] def art387Tiers : LegalModel (List Art387Tier) :=
  ⟨{ source := publicSectorUnitKinds.reading.source
     methods := [.literal, .historical]
     conclusion := "《刑法修正案（十二）》将单位受贿罪直接责任人员法定刑由原单一五年以下有期徒刑调整为情节严重（三年以下有期徒刑或者拘役）与情节特别严重（三年以上十年以下有期徒刑）两档，并对单位判处罚金。"
     scopeNote := "第387条第1款对单位判处罚金，对直接负责的主管人员和其他直接责任人员未规定并处个人罚金（区别于第393条单位行贿罪）。" },
   [.seriousUpToThreeYearsOrDetention, .especiallySeriousThreeToTenYears]⟩

@[legal_model] def art387TierTerms : LegalModel.EnumerationMapping art387Tiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役", [.seriousUpToThreeYearsOrDetention]),
      ("处三年以上十年以下有期徒刑", [.especiallySeriousThreeToTenYears])] }

/-- 第387条两档直接责任人员自由刑整月数区间：情节严重为 0 至 36 个月，情节特别严重为 36 至 120 个月。 -/
@[legal_model] def art387MonthBounds : LegalModel (Art387Tier → Nat × Nat) :=
  ⟨{ source := publicSectorUnitKinds.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、十年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "情节严重档自由刑为0至36个整月，情节特别严重档自由刑为36至120个整月（含本数）。"
     scopeNote := "仅表征直接负责的主管人员和其他直接责任人员的自由刑整月数区间；单位罚金另对单位判处。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .seriousUpToThreeYearsOrDetention => (0, 36)
   | .especiallySeriousThreeToTenYears => (36, 120)⟩

/-- 《贪污贿赂解释（二）》第1条第1款明列的五类单位受贿数额减半入罪／升档情节。 -/
@[legal_model, legal_non_action] inductive Art387AggravatingPlot where
  | repeatedSolicitation
  | improperBenefitCausingPublicLoss
  | proceedsUsedForIllegalActivity
  | refuseDiscloseOrCooperatePreventingRecovery
  | badImpactOrOtherSeriousConsequences
  deriving DecidableEq, Repr

@[legal_model] def art387AggravatingPlots : LegalModel (List Art387AggravatingPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 1, "1"⟩,
        "单位受贿数额在二十万元以上的，或者数额在十万元以上不满二十万元，具有下列情形之一的，应当认定为刑法第三百八十七条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 1, "1.1"⟩,
        "（一）多次索贿的；"⟩,
        .authoritativeInterpretation, "第1条第1款第1项多次索贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 1, "1.2"⟩,
        "（二）为他人谋取不正当利益，致使公共财产、国家和人民利益遭受损失的；"⟩,
        .authoritativeInterpretation, "第1条第1款第2项谋取不正当利益致公共利益损失情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 1, "1.3"⟩,
        "（三）赃款赃物用于非法活动的;"⟩,
        .authoritativeInterpretation, "第1条第1款第3项赃款赃物用于非法活动情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 1, "1.4"⟩,
        "（四）拒不交代赃款赃物去向或者拒不配合追缴工作，致使无法追缴的；"⟩,
        .authoritativeInterpretation, "第1条第1款第4项拒不交代去向或拒不配合追缴致无法追缴情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 1, "1.5"⟩,
        "（五）造成恶劣影响或者其他严重后果的。"⟩,
        .authoritativeInterpretation, "第1条第1款第5项造成恶劣影响或其他严重后果情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位受贿具备多次索贿、谋取不正当利益致损、赃款用于非法活动、拒不配合致无法追缴、造成恶劣影响或其他严重后果五种情形之一的，‘情节严重’与‘情节特别严重’的数额门槛分别降至10万元与100万元。"
     scopeNote := "依第1条第2款，上述五类情形同时复用为100万元以上不满200万元升入‘情节特别严重’的法定情节。" },
   [.repeatedSolicitation,
    .improperBenefitCausingPublicLoss,
    .proceedsUsedForIllegalActivity,
    .refuseDiscloseOrCooperatePreventingRecovery,
    .badImpactOrOtherSeriousConsequences]⟩

@[legal_model] def art387AggravatingPlotTerms :
    LegalModel.EnumerationMapping art387AggravatingPlots :=
  { entries := [
      ("多次索贿的", [.repeatedSolicitation]),
      ("为他人谋取不正当利益，致使公共财产、国家和人民利益遭受损失的", [.improperBenefitCausingPublicLoss]),
      ("赃款赃物用于非法活动的", [.proceedsUsedForIllegalActivity]),
      ("拒不交代赃款赃物去向或者拒不配合追缴工作，致使无法追缴的", [.refuseDiscloseOrCooperatePreventingRecovery]),
      ("造成恶劣影响或者其他严重后果的", [.badImpactOrOtherSeriousConsequences])] }

/-- 第387条案件事实记录。 -/
@[legal_model] structure Art387Facts where
  unitKind : Option PublicSectorUnitKind
  solicitOrIllegallyAccept : FactStatus
  seekBenefitForOthers : FactStatus
  inEconomicDealings : FactStatus
  offBookSecretKickbackOrFee : FactStatus
  notForPersonalOwnership : FactStatus
  aggravatingPlot : Art387AggravatingPlot → FactStatus
  subsequentCollectiveDivisionInUnitName : FactStatus
  bribeFen : Nat

/-- 汇总《解释（二）》第1条五类加重情节的三值析取状态。 -/
@[legal_model] def art387AnyPlot (f : Art387Facts) : FactStatus :=
  (f.aggravatingPlot .repeatedSolicitation).or
    ((f.aggravatingPlot .improperBenefitCausingPublicLoss).or
      ((f.aggravatingPlot .proceedsUsedForIllegalActivity).or
        ((f.aggravatingPlot .refuseDiscloseOrCooperatePreventingRecovery).or
          (f.aggravatingPlot .badImpactOrOtherSeriousConsequences))))

/-- 第387条第1、2款双通道受贿行为三值核验。 -/
@[legal_model] def art387ConductEstablished (f : Art387Facts) : FactStatus :=
  let subjectOk := FactStatus.ofBool f.unitKind.isSome
  let para1 := f.solicitOrIllegallyAccept.and f.seekBenefitForOthers
  let para2 := f.inEconomicDealings.and f.offBookSecretKickbackOrFee
  FactStatus.all [subjectOk, f.notForPersonalOwnership, para1.or para2]

/-- 第387条结合《解释（二）》第1条、第18条第2款、第24条的综合定罪量刑模型：
返回 `(定罪状态, 直接责任人员自由刑档位, 是否对单位判处罚金, 是否因事后集体私分而依单位受贿罪从重处罚)`。
- 情节严重（`0–36` 个月 + 单位罚金）：`20_000_000` 分（20万元）以上，或 `10_000_000` 分（10万元）以上且具5类情节之一；
- 情节特别严重（`36–120` 个月 + 单位罚金）：`200_000_000` 分（200万元）以上，或 `100_000_000` 分（100万元）以上且具5类情节之一；
- 《解释（二）》第18条第2款：单位非法收受财物后以单位名义集体私分给个人的，仍以单位受贿罪定罪且标记从重处罚。 -/
@[legal_model] def art387Evaluation :
    LegalModel (Art387Facts → FactStatus × Option Art387Tier × Bool × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 1, "2"⟩,
        "单位受贿数额在二百万元以上的，或者数额在一百万元以上不满二百万元，具有前款规定的情形之一的，应当认定为刑法第三百八十七条第一款规定的“情节特别严重”。"⟩
     supporting := [
       ⟨art387AggravatingPlots.reading.source, .authoritativeInterpretation,
        "第1条第1款单位受贿‘情节严重’20万元及10万元加情节标准。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 18, "2"⟩,
        "单位非法收受财物后，以单位名义集体私分给个人，依照刑法第三百八十七条的规定，以单位受贿罪定罪从重处罚，集体私分行为作为量刑情节考虑。"⟩,
        .authoritativeInterpretation, "单位非法收受财物后集体私分给个人按单位受贿罪定罪从重处罚，不转入第396条。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》自2026年5月1日起施行。"⟩,
       ⟨publicSectorUnitKinds.reading.source, .relatedProvision, "刑法第387条第1款主法两档刑罚与单位罚金。"⟩,
       ⟨art387ConductChannels.reading.source, .relatedProvision, "刑法第387条第2款帐外暗中收受回扣、手续费以受贿论。"⟩]
     methods := [.literal, .systematic]
     conclusion := "适格公共单位实施第1款或第2款受贿行为（非个人非法占有）达20万元（或10万元加情节）构成单位受贿罪并对单位判处罚金；达200万元（或100万元加情节）升入三至十年档；事后以单位名义集体私分的，在单位受贿罪内从重处罚。"
     scopeNote := "若以单位名义收受财物但以个人非法占有为目的或财物归个人所有的（《解释（二）》第15条），由notForPersonalOwnership = .negated阻断单位受贿罪并另按个人受贿罪评价。"
     assumptions := ["金额统一按人民币整数分（1元=100分）核计。"]
     externalFacts := ["单位主体类别、收受财物或帐外暗中回扣事实、五类加重情节及是否存在收受后集体私分。"] },
   fun f =>
     let plots := art387AnyPlot f
     let seriousGate := amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen plots
     let espSeriousGate := amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen plots
     let (conv, tier) :=
       selectTwoTierBand .seriousUpToThreeYearsOrDetention .especiallySeriousThreeToTenYears
         (art387ConductEstablished f) seriousGate espSeriousGate
     if conv = .established then
       (.established, tier, true, f.subsequentCollectiveDivisionInUnitName)
     else
       (conv, none, false, .negated)⟩

/-- 第387条两档自由刑整月数区间与 ±1 月边界核验定理。 -/
theorem art387MonthBounds_edges :
    art387MonthBounds.expected .seriousUpToThreeYearsOrDetention = (0, 36) ∧
    art387MonthBounds.expected .especiallySeriousThreeToTenYears = (36, 120) ∧
    withinMonthBounds.expected (art387MonthBounds.expected .seriousUpToThreeYearsOrDetention) 0 = true ∧
    withinMonthBounds.expected (art387MonthBounds.expected .seriousUpToThreeYearsOrDetention) 36 = true ∧
    withinMonthBounds.expected (art387MonthBounds.expected .seriousUpToThreeYearsOrDetention) 37 = false ∧
    withinMonthBounds.expected (art387MonthBounds.expected .especiallySeriousThreeToTenYears) 35 = false ∧
    withinMonthBounds.expected (art387MonthBounds.expected .especiallySeriousThreeToTenYears) 36 = true ∧
    withinMonthBounds.expected (art387MonthBounds.expected .especiallySeriousThreeToTenYears) 120 = true ∧
    withinMonthBounds.expected (art387MonthBounds.expected .especiallySeriousThreeToTenYears) 121 = false := by
  decide

/-- 第387条第1款与第2款双通道入罪充要刻画定理（含第2款帐外暗中回扣无须另证“为他人谋取利益”）。 -/
theorem art387Conviction_dual_channel_iff (f : Art387Facts) :
    (art387Evaluation.expected f).1 = .established ↔
      f.unitKind.isSome = true ∧
      f.notForPersonalOwnership = .established ∧
      ((f.solicitOrIllegallyAccept = .established ∧ f.seekBenefitForOthers = .established) ∨
       (f.inEconomicDealings = .established ∧ f.offBookSecretKickbackOrFee = .established)) ∧
      (20_000_000 ≤ f.bribeFen ∨
       (10_000_000 ≤ f.bribeFen ∧ art387AnyPlot f = .established)) := by
  unfold art387Evaluation
  dsimp only
  have hSplit :
      (if
          (selectTwoTierBand Art387Tier.seriousUpToThreeYearsOrDetention
                Art387Tier.especiallySeriousThreeToTenYears (art387ConductEstablished f)
                (amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen (art387AnyPlot f))
                (amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen (art387AnyPlot f))).1 =
            .established then
          (.established,
            (selectTwoTierBand Art387Tier.seriousUpToThreeYearsOrDetention
                  Art387Tier.especiallySeriousThreeToTenYears (art387ConductEstablished f)
                  (amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen (art387AnyPlot f))
                  (amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen (art387AnyPlot f))).2,
            true, f.subsequentCollectiveDivisionInUnitName)
        else
          ((selectTwoTierBand Art387Tier.seriousUpToThreeYearsOrDetention
                Art387Tier.especiallySeriousThreeToTenYears (art387ConductEstablished f)
                (amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen (art387AnyPlot f))
                (amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen (art387AnyPlot f))).1,
            none, false, .negated)).1 =
        (selectTwoTierBand Art387Tier.seriousUpToThreeYearsOrDetention
          Art387Tier.especiallySeriousThreeToTenYears (art387ConductEstablished f)
          (amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen (art387AnyPlot f))
          (amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen (art387AnyPlot f))).1 := by
    split <;> simp_all
  rw [hSplit, selectTwoTierBand_fst_iff, amountOrHalvedPlotGate_iff]
  simp [art387ConductEstablished, FactStatus.all, FactStatus.and_eq_established_iff,
    either, ofBool_eq_established_iff, and_assoc]

/-- 第387条《刑法修正案（十二）》两档刑幅选档、单位必并处罚金及未决情节失败关闭充要刻画定理。 -/
theorem art387TierSelection_iff (f : Art387Facts) :
    ((art387Evaluation.expected f).2.1 = some .seriousUpToThreeYearsOrDetention ↔
      (art387Evaluation.expected f).1 = .established ∧
      f.bribeFen < 200_000_000 ∧
      (f.bribeFen < 100_000_000 ∨ art387AnyPlot f = .negated)) ∧
    ((art387Evaluation.expected f).2.1 = some .especiallySeriousThreeToTenYears ↔
      (art387Evaluation.expected f).1 = .established ∧
      (200_000_000 ≤ f.bribeFen ∨
       (100_000_000 ≤ f.bribeFen ∧ art387AnyPlot f = .established))) ∧
    ((art387Evaluation.expected f).2.2.1 = true ↔
      (art387Evaluation.expected f).1 = .established) := by
  have hSub : 200_000_000 ≤ f.bribeFen → 100_000_000 ≤ f.bribeFen := by omega
  have hSubBase : 100_000_000 ≤ f.bribeFen → 20_000_000 ≤ f.bribeFen := by omega
  unfold art387Evaluation selectTwoTierBand amountOrHalvedPlotGate
  dsimp only
  cases hCore : art387ConductEstablished f <;>
    cases hPlot : art387AnyPlot f <;>
    cases h200 : decide (200_000_000 ≤ f.bribeFen) <;>
    cases h100 : decide (100_000_000 ≤ f.bribeFen) <;>
    cases h20 : decide (20_000_000 ≤ f.bribeFen) <;>
    cases h10 : decide (10_000_000 ≤ f.bribeFen) <;>
    simp_all [FactStatus.ofBool, FactStatus.and, FactStatus.or] <;>
    omega

/-- 《解释（二）》第1条单位受贿数额 ±1 分精确边界（10万、20万、100万、200万四个临界点）与五类情节触发核验定理。 -/
theorem art387_fen_boundaries :
    let cleanBase : Art387Facts := {
      unitKind := some .stateOrgan
      solicitOrIllegallyAccept := .negated
      seekBenefitForOthers := .negated
      inEconomicDealings := .established
      offBookSecretKickbackOrFee := .established
      notForPersonalOwnership := .established
      aggravatingPlot := fun _ => .negated
      subsequentCollectiveDivisionInUnitName := .negated
      bribeFen := 0
    }
    let withPlot (p : Art387AggravatingPlot) (fen : Nat) : Art387Facts :=
      { cleanBase with
        aggravatingPlot := fun q => FactStatus.ofBool (decide (q = p))
        bribeFen := fen }
    -- 无加重情节：20万元（20,000,000分）与200万元（200,000,000分）±1分边界
    (art387Evaluation.expected { cleanBase with bribeFen := 19_999_999 } =
      (.negated, none, false, .negated)) ∧
    (art387Evaluation.expected { cleanBase with bribeFen := 20_000_000 } =
      (.established, some .seriousUpToThreeYearsOrDetention, true, .negated)) ∧
    (art387Evaluation.expected { cleanBase with bribeFen := 199_999_999 } =
      (.established, some .seriousUpToThreeYearsOrDetention, true, .negated)) ∧
    (art387Evaluation.expected { cleanBase with bribeFen := 200_000_000 } =
      (.established, some .especiallySeriousThreeToTenYears, true, .negated)) ∧
    -- 具备5类情节任一：10万元（10,000,000分）与100万元（100,000,000分）±1分边界
    (∀ p : Art387AggravatingPlot,
      (art387Evaluation.expected (withPlot p 9_999_999)).1 = .negated ∧
      (art387Evaluation.expected (withPlot p 10_000_000)).2.1 =
        some .seriousUpToThreeYearsOrDetention ∧
      (art387Evaluation.expected (withPlot p 99_999_999)).2.1 =
        some .seriousUpToThreeYearsOrDetention ∧
      (art387Evaluation.expected (withPlot p 100_000_000)).2.1 =
        some .especiallySeriousThreeToTenYears) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro p
  cases p <;> decide

/-- 《解释（二）》第18条第2款单位非法收受财物后以单位名义集体私分从重处罚定理：
单位受贿成立且事后以单位名义集体私分给个人时，定性保持在第387条单位受贿罪并触发从重处罚标记（最高可至十年有期徒刑）；单位受贿不成立时从重标记恒为 `.negated`。 -/
theorem art387_art18_para2_post_bribe_collective_division_iff (f : Art387Facts) :
    ((art387Evaluation.expected f).2.2.2 = .established ↔
      (art387Evaluation.expected f).1 = .established ∧
      f.subsequentCollectiveDivisionInUnitName = .established) ∧
    ((art387Evaluation.expected f).1 ≠ .established →
      (art387Evaluation.expected f).2.2.2 = .negated) := by
  unfold art387Evaluation
  dsimp only
  cases hConv :
      (selectTwoTierBand Art387Tier.seriousUpToThreeYearsOrDetention
        Art387Tier.especiallySeriousThreeToTenYears (art387ConductEstablished f)
        (amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen (art387AnyPlot f))
        (amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen (art387AnyPlot f))).1 <;>
    cases f.subsequentCollectiveDivisionInUnitName <;>
    simp

/-! ## 二、第391条：对单位行贿罪双主体 1:2 阶梯、两档刑幅与双罚金规则 -/

/-- 《解释（二）》第2条区分的对单位行贿两类犯罪主体（个人行贿 vs. 单位行贿）。 -/
@[legal_model, legal_non_action] inductive Art391OffenderKind where
  | individualOffender
  | unitOffender
  deriving DecidableEq, Repr

@[legal_model] def art391OffenderKinds : LegalModel (List Art391OffenderKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 2, "1"⟩,
        "对单位行贿，个人行贿数额在二十万元以上、单位行贿数额在四十万元以上的，或者个人行贿数额在十万元以上不满二十万元、单位行贿数额在二十万元以上不满四十万元，具有下列情形之一的，应当依照刑法第三百九十一条的规定，以对单位行贿罪追究刑事责任："⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 391 "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。",
        .relatedProvision, "刑法第391条第2款单位犯对单位行贿罪的双罚制规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对单位行贿罪涵盖自然人个人行贿与单位行贿两类主体，单位行贿的入罪及升档数额标准均为个人行贿的2倍。"
     scopeNote := "单位犯本罪时依第391条第2款对单位判处罚金，并对直接责任人员依照第1款判处自由刑并处罚金。" },
   [.individualOffender, .unitOffender]⟩

@[legal_model] def art391OffenderKindTerms :
    LegalModel.EnumerationMapping art391OffenderKinds :=
  { entries := [
      ("个人行贿", [.individualOffender]),
      ("单位行贿", [.unitOffender])] }

/-- 第391条第1款规定的两类对单位行贿行为方式。 -/
@[legal_model, legal_non_action] inductive Art391ConductChannel where
  | givePropertyToUnitForImproperBenefit
  | illegalKickbackOrFeeInEconomicDealings
  deriving DecidableEq, Repr

@[legal_model] def art391ConductChannels : LegalModel (List Art391ConductChannel) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 391 "1"
        "为谋取不正当利益，给予国家机关、国有公司、企业、事业单位、人民团体以财物的，或者在经济往来中，违反国家规定，给予各种名义的回扣、手续费的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "对单位行贿行为包括为谋取不正当利益给予五类公共单位财物，以及在经济往来中违反国家规定给予上述单位各种名义的回扣、手续费。"
     scopeNote := "行贿对象须为国家机关、国有公司、企业、事业单位、人民团体，给予国家工作人员个人的归第389、393条评价。" },
   [.givePropertyToUnitForImproperBenefit, .illegalKickbackOrFeeInEconomicDealings]⟩

@[legal_model] def art391ConductChannelTerms :
    LegalModel.EnumerationMapping art391ConductChannels :=
  { entries := [
      ("为谋取不正当利益，给予国家机关、国有公司、企业、事业单位、人民团体以财物的",
       [.givePropertyToUnitForImproperBenefit]),
      ("在经济往来中，违反国家规定，给予各种名义的回扣、手续费的",
       [.illegalKickbackOrFeeInEconomicDealings])] }

/-- 《刑法修正案（十二）》扩容后第391条第1款的两档法定刑（两档均并处罚金）。 -/
@[legal_model, legal_non_action] inductive Art391Tier where
  | basicUpToThreeYearsOrDetentionAndFine
  | seriousThreeToSevenYearsAndFine
  deriving DecidableEq, Repr

@[legal_model] def art391Tiers : LegalModel (List Art391Tier) :=
  ⟨{ source := art391ConductChannels.reading.source
     methods := [.literal, .historical]
     conclusion := "《刑法修正案（十二）》将对单位行贿罪由原单一三年以下档扩容为基础档（三年以下有期徒刑或者拘役，并处罚金）与情节严重档（三年以上七年以下有期徒刑，并处罚金）两档。"
     scopeNote := "单位犯本罪时，直接负责的主管人员和其他直接责任人员依照该两档处刑（含个人并处罚金），同时对单位另判处罚金。" },
   [.basicUpToThreeYearsOrDetentionAndFine, .seriousThreeToSevenYearsAndFine]⟩

@[legal_model] def art391TierTerms : LegalModel.EnumerationMapping art391Tiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役，并处罚金", [.basicUpToThreeYearsOrDetentionAndFine]),
      ("情节严重的，处三年以上七年以下有期徒刑，并处罚金", [.seriousThreeToSevenYearsAndFine])] }

/-- 第391条两档自由刑整月数区间：基础档 0 至 36 个月，情节严重档 36 至 84 个月。 -/
@[legal_model] def art391MonthBounds : LegalModel (Art391Tier → Nat × Nat) :=
  ⟨{ source := art391ConductChannels.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、七年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "基础档为0至36个整月，情节严重档为36至84个整月（含本数）。"
     scopeNote := "仅表征自然人行贿人或单位犯罪直接责任人员的自由刑月数区间；两档均须并处罚金。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .basicUpToThreeYearsOrDetentionAndFine => (0, 36)
   | .seriousThreeToSevenYearsAndFine => (36, 84)⟩

/-- 《解释（二）》第2条第1款明列的六类对单位行贿数额减半入罪／升档情节。 -/
@[legal_model, legal_non_action] inductive Art391AggravatingPlot where
  | bribeThreeOrMoreUnits
  | illegalProceedsUsedForBribery
  | keyFieldIllegalOrCriminalActivity
  | seekPublicOfficeOrHonoraryTitle
  | seekPositionOrRankPromotionAdjustment
  | badImpactOrOtherSeriousConsequences
  deriving DecidableEq, Repr

@[legal_model] def art391AggravatingPlots : LegalModel (List Art391AggravatingPlot) :=
  ⟨{ source := art391OffenderKinds.reading.source
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.1"⟩,
        "（一）向三个以上单位行贿的；"⟩,
        .authoritativeInterpretation, "第2条第1款第1项向三个以上单位行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.2"⟩,
        "（二）将违法所得用于行贿的；"⟩,
        .authoritativeInterpretation, "第2条第1款第2项将违法所得用于行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.3"⟩,
        "（三）在生态环境、财政金融、安全生产、食品药品、防灾救灾、社会保障、教育、医疗等领域行贿，实施违法犯罪活动的；"⟩,
        .authoritativeInterpretation, "第2条第1款第3项民生及重点监管领域行贿实施违法犯罪活动情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.4"⟩,
        "（四）为谋取公职、荣誉称号行贿的；"⟩,
        .authoritativeInterpretation, "第2条第1款第4项为谋取公职、荣誉称号行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.5"⟩,
        "（五）为谋取职务、职级晋升、调整行贿的；"⟩,
        .authoritativeInterpretation, "第2条第1款第5项为谋取职务、职级晋升、调整行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 2, "1.6"⟩,
        "（六）造成恶劣影响或者其他严重后果的。"⟩,
        .authoritativeInterpretation, "第2条第1款第6项造成恶劣影响或其他严重后果情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "对单位行贿具备向三个以上单位行贿等六类情形之一的，个人入罪／升档起点由20万元、200万元减半为10万元、100万元，单位入罪／升档起点由40万元、400万元减半为20万元、200万元。"
     scopeNote := "第1项‘三个以上单位’含3个单位本数。" },
   [.bribeThreeOrMoreUnits,
    .illegalProceedsUsedForBribery,
    .keyFieldIllegalOrCriminalActivity,
    .seekPublicOfficeOrHonoraryTitle,
    .seekPositionOrRankPromotionAdjustment,
    .badImpactOrOtherSeriousConsequences]⟩

@[legal_model] def art391AggravatingPlotTerms :
    LegalModel.EnumerationMapping art391AggravatingPlots :=
  { entries := [
      ("向三个以上单位行贿的", [.bribeThreeOrMoreUnits]),
      ("将违法所得用于行贿的", [.illegalProceedsUsedForBribery]),
      ("在生态环境、财政金融、安全生产",
       [.keyFieldIllegalOrCriminalActivity]),
      ("为谋取公职、荣誉称号行贿的", [.seekPublicOfficeOrHonoraryTitle]),
      ("为谋取职务、职级晋升、调整行贿的", [.seekPositionOrRankPromotionAdjustment]),
      ("造成恶劣影响或者其他严重后果的", [.badImpactOrOtherSeriousConsequences])] }

/-- 第391条案件事实记录（`targetUnitCount` 直接刻画受贿公共单位个数，以精确检验“向三个以上单位行贿”的计数边界）。 -/
@[legal_model] structure Art391Facts where
  offenderKind : Art391OffenderKind
  targetsPublicSectorUnits : FactStatus
  givePropertyForImproperBenefit : FactStatus
  illegalKickbackOrFeeInEconomicDealings : FactStatus
  targetUnitCount : Nat
  illegalProceedsUsedForBribery : FactStatus
  keyFieldIllegalOrCriminalActivity : FactStatus
  seekPublicOfficeOrHonoraryTitle : FactStatus
  seekPositionOrRankPromotionAdjustment : FactStatus
  badImpactOrOtherSeriousConsequences : FactStatus
  bribeFen : Nat

/-- 汇总《解释（二）》第2条六类情节（第1项由 `3 ≤ targetUnitCount` 精确判定，第2至6项取三值事实）。 -/
@[legal_model] def art391AnyPlot (f : Art391Facts) : FactStatus :=
  (FactStatus.ofBool (decide (3 ≤ f.targetUnitCount))).or
    (f.illegalProceedsUsedForBribery.or
      (f.keyFieldIllegalOrCriminalActivity.or
        (f.seekPublicOfficeOrHonoraryTitle.or
          (f.seekPositionOrRankPromotionAdjustment.or
            f.badImpactOrOtherSeriousConsequences))))

/-- 第391条结合《解释（二）》第2条双主体两档定罪量刑与罚金结构模型：
返回 `(定罪状态, 自由刑档位, 是否判处单位罚金, 是否判处自然人／直接责任人员罚金)`。 -/
@[legal_model] def art391Evaluation :
    LegalModel (Art391Facts → FactStatus × Option Art391Tier × Bool × Bool) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 2, "2"⟩,
        "对单位行贿，个人行贿数额在二百万元以上、单位行贿数额在四百万元以上的，或者个人行贿数额在一百万元以上不满二百万元、单位行贿数额在二百万元以上不满四百万元，具有前款规定的情形之一的，应当认定为刑法第三百九十一条第一款规定的“情节严重”。"⟩
     supporting := [
       ⟨art391OffenderKinds.reading.source, .authoritativeInterpretation,
        "第2条第1款个人20万／10万与单位40万／20万入罪起点。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨art391ConductChannels.reading.source, .relatedProvision, "刑法第391条第1款两档刑罚与自然人并处罚金。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 391 "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。",
        .relatedProvision, "刑法第391条第2款单位犯对单位行贿罪对单位及直接责任人员双处刑罚（双罚金）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人对单位行贿按20万（或10万加情节）入三年以下档、200万（或100万加情节）入三至七年档，仅判处个人罚金；单位对单位行贿按40万（或20万加情节）入三年以下档、400万（或200万加情节）入三至七年档，同时判处单位罚金与直接责任人员个人罚金。"
     scopeNote := "受贿对象非五类公共单位或欠缺第1款两类给付行为之一的不构成本罪。"
     assumptions := ["金额以人民币整数分计，受贿单位数量以自然数计。"]
     externalFacts := ["行贿主体是个人抑或单位、受贿方公共单位属性及数量、给付方式、五项非计数加重情节及行贿金额。"] },
   fun f =>
     let core :=
       f.targetsPublicSectorUnits.and
         (f.givePropertyForImproperBenefit.or f.illegalKickbackOrFeeInEconomicDealings)
     let plots := art391AnyPlot f
     let (baseFull, baseHalf, highFull, highHalf) :=
       match f.offenderKind with
       | .individualOffender => (20_000_000, 10_000_000, 200_000_000, 100_000_000)
       | .unitOffender => (40_000_000, 20_000_000, 400_000_000, 200_000_000)
     let baseGate := amountOrHalvedPlotGate baseFull baseHalf f.bribeFen plots
     let highGate := amountOrHalvedPlotGate highFull highHalf f.bribeFen plots
     let (conv, tier) :=
       selectTwoTierBand .basicUpToThreeYearsOrDetentionAndFine .seriousThreeToSevenYearsAndFine
         core baseGate highGate
     if conv = .established then
       (.established, tier, decide (f.offenderKind = .unitOffender), true)
     else
       (conv, none, false, false)⟩

/-- 第391条两档自由刑整月数区间与 ±1 月边界核验定理。 -/
theorem art391MonthBounds_edges :
    art391MonthBounds.expected .basicUpToThreeYearsOrDetentionAndFine = (0, 36) ∧
    art391MonthBounds.expected .seriousThreeToSevenYearsAndFine = (36, 84) ∧
    withinMonthBounds.expected (art391MonthBounds.expected .basicUpToThreeYearsOrDetentionAndFine) 0 = true ∧
    withinMonthBounds.expected (art391MonthBounds.expected .basicUpToThreeYearsOrDetentionAndFine) 36 = true ∧
    withinMonthBounds.expected (art391MonthBounds.expected .basicUpToThreeYearsOrDetentionAndFine) 37 = false ∧
    withinMonthBounds.expected (art391MonthBounds.expected .seriousThreeToSevenYearsAndFine) 35 = false ∧
    withinMonthBounds.expected (art391MonthBounds.expected .seriousThreeToSevenYearsAndFine) 36 = true ∧
    withinMonthBounds.expected (art391MonthBounds.expected .seriousThreeToSevenYearsAndFine) 84 = true ∧
    withinMonthBounds.expected (art391MonthBounds.expected .seriousThreeToSevenYearsAndFine) 85 = false := by
  decide

/-- 第391条个人行贿与单位行贿双主体入罪、升档及罚金配置充要刻画定理。 -/
theorem art391Evaluation_dual_subject_iff (f : Art391Facts) :
    ((art391Evaluation.expected { f with offenderKind := .individualOffender }).1 = .established ↔
      f.targetsPublicSectorUnits = .established ∧
      (f.givePropertyForImproperBenefit = .established ∨
       f.illegalKickbackOrFeeInEconomicDealings = .established) ∧
      (20_000_000 ≤ f.bribeFen ∨ (10_000_000 ≤ f.bribeFen ∧ art391AnyPlot f = .established))) ∧
    ((art391Evaluation.expected { f with offenderKind := .unitOffender }).1 = .established ↔
      f.targetsPublicSectorUnits = .established ∧
      (f.givePropertyForImproperBenefit = .established ∨
       f.illegalKickbackOrFeeInEconomicDealings = .established) ∧
      (40_000_000 ≤ f.bribeFen ∨ (20_000_000 ≤ f.bribeFen ∧ art391AnyPlot f = .established))) ∧
    ((art391Evaluation.expected f).1 = .established →
      (art391Evaluation.expected f).2.2 = (decide (f.offenderKind = .unitOffender), true)) := by
  have hIfFst {β γ δ : Type} (s : FactStatus) (x₁ x₂ : β) (y₁ y₂ : γ) (z₁ z₂ : δ) :
      (if s = .established then (FactStatus.established, x₁, y₁, z₁)
       else (s, x₂, y₂, z₂)).1 = s := by
    cases s <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold art391Evaluation
    dsimp only
    rw [hIfFst, selectTwoTierBand_fst_iff, amountOrHalvedPlotGate_iff]
    simp [art391AnyPlot, FactStatus.and_eq_established_iff, either, and_assoc]
  · unfold art391Evaluation
    dsimp only
    rw [hIfFst, selectTwoTierBand_fst_iff, amountOrHalvedPlotGate_iff]
    simp [art391AnyPlot, FactStatus.and_eq_established_iff, either, and_assoc]
  · unfold art391Evaluation
    cases hKind : f.offenderKind <;>
      (dsimp only [hKind]; intro hEst; split at hEst <;> simp_all)

/-- 第391条个人／单位 1:2 数额不对称、受贿单位个数 2 vs. 3 计数边界及全部 6 个金额阈值 ±1 分核验定理。 -/
theorem art391_individual_vs_unit_asymmetry_and_count_edges :
    let base (kind : Art391OffenderKind) (units : Nat) (fen : Nat) : Art391Facts := {
      offenderKind := kind
      targetsPublicSectorUnits := .established
      givePropertyForImproperBenefit := .established
      illegalKickbackOrFeeInEconomicDealings := .negated
      targetUnitCount := units
      illegalProceedsUsedForBribery := .negated
      keyFieldIllegalOrCriminalActivity := .negated
      seekPublicOfficeOrHonoraryTitle := .negated
      seekPositionOrRankPromotionAdjustment := .negated
      badImpactOrOtherSeriousConsequences := .negated
      bribeFen := fen
    }
    -- 25万元无情节：个人入罪（单罚个人罚金），单位不入罪；若单位向3个单位行贿则入罪（双罚金），2个单位仍不入罪
    art391Evaluation.expected (base .individualOffender 1 25_000_000) =
      (.established, some .basicUpToThreeYearsOrDetentionAndFine, false, true) ∧
    art391Evaluation.expected (base .unitOffender 2 25_000_000) =
      (.negated, none, false, false) ∧
    art391Evaluation.expected (base .unitOffender 3 25_000_000) =
      (.established, some .basicUpToThreeYearsOrDetentionAndFine, true, true) ∧
    -- 个人 10万／20万／100万／200万 ±1 分边界
    (art391Evaluation.expected (base .individualOffender 3 9_999_999)).1 = .negated ∧
    (art391Evaluation.expected (base .individualOffender 3 10_000_000)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .individualOffender 1 19_999_999)).1 = .negated ∧
    (art391Evaluation.expected (base .individualOffender 1 20_000_000)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .individualOffender 3 99_999_999)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .individualOffender 3 100_000_000)).2.1 =
      some .seriousThreeToSevenYearsAndFine ∧
    (art391Evaluation.expected (base .individualOffender 1 199_999_999)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .individualOffender 1 200_000_000)).2.1 =
      some .seriousThreeToSevenYearsAndFine ∧
    -- 单位 20万／40万／200万／400万 ±1 分边界
    (art391Evaluation.expected (base .unitOffender 3 19_999_999)).1 = .negated ∧
    (art391Evaluation.expected (base .unitOffender 3 20_000_000)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .unitOffender 1 39_999_999)).1 = .negated ∧
    (art391Evaluation.expected (base .unitOffender 1 40_000_000)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .unitOffender 3 199_999_999)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .unitOffender 3 200_000_000)).2.1 =
      some .seriousThreeToSevenYearsAndFine ∧
    (art391Evaluation.expected (base .unitOffender 1 399_999_999)).2.1 =
      some .basicUpToThreeYearsOrDetentionAndFine ∧
    (art391Evaluation.expected (base .unitOffender 1 400_000_000)).2.1 =
      some .seriousThreeToSevenYearsAndFine := by
  decide

/-! ## 三、第393条：单位行贿罪两档扩容与违法所得归个人／财产混同转第389、390条个人行贿罪 -/

/-- 第393条规定的两类单位向国家工作人员行贿行为通道。 -/
@[legal_model, legal_non_action] inductive Art393ConductChannel where
  | unitBriberyForImproperBenefit
  | illegalKickbackOrFeeToOfficial
  deriving DecidableEq, Repr

@[legal_model] def art393ConductChannels : LegalModel (List Art393ConductChannel) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 393 "1"
        "单位为谋取不正当利益而行贿，或者违反国家规定，给予国家工作人员以回扣、手续费，情节严重的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上十年以下有期徒刑，并处罚金。因行贿取得的违法所得归个人所有的，依照本法第三百八十九条、第三百九十条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "单位向国家工作人员行贿涵盖为谋取不正当利益而行贿，以及违反国家规定给予国家工作人员回扣、手续费两类行为。"
     scopeNote := "受贿对象须为国家工作人员；给予国家机关、国有单位本身的归第391条对单位行贿罪。" },
   [.unitBriberyForImproperBenefit, .illegalKickbackOrFeeToOfficial]⟩

@[legal_model] def art393ConductChannelTerms :
    LegalModel.EnumerationMapping art393ConductChannels :=
  { entries := [
      ("单位为谋取不正当利益而行贿", [.unitBriberyForImproperBenefit]),
      ("违反国家规定，给予国家工作人员以回扣、手续费", [.illegalKickbackOrFeeToOfficial])] }

/-- 《刑法修正案（十二）》扩容后第393条直接责任人员的两档法定刑（对单位与直接责任人员均并处罚金）。 -/
@[legal_model, legal_non_action] inductive Art393Tier where
  | seriousUpToThreeYearsOrDetentionAndFine
  | especiallySeriousThreeToTenYearsAndFine
  deriving DecidableEq, Repr

@[legal_model] def art393Tiers : LegalModel (List Art393Tier) :=
  ⟨{ source := art393ConductChannels.reading.source
     methods := [.literal, .historical]
     conclusion := "《刑法修正案（十二）》将单位行贿罪直接责任人员刑罚由原单一五年以下档扩容为情节严重（三年以下有期徒刑或者拘役，并处罚金）与情节特别严重（三年以上十年以下有期徒刑，并处罚金）两档，且均对单位判处罚金。"
     scopeNote := "仅适用于未因违法所得或实际利益归个人所有而转入第389、390条行贿罪的单位行贿案件。" },
   [.seriousUpToThreeYearsOrDetentionAndFine, .especiallySeriousThreeToTenYearsAndFine]⟩

@[legal_model] def art393TierTerms : LegalModel.EnumerationMapping art393Tiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役，并处罚金", [.seriousUpToThreeYearsOrDetentionAndFine]),
      ("情节特别严重的，处三年以上十年以下有期徒刑，并处罚金", [.especiallySeriousThreeToTenYearsAndFine])] }

/-- 第393条两档直接责任人员自由刑整月数区间：0 至 36 个月 vs. 36 至 120 个月（最高 10 年，无无期徒刑）。 -/
@[legal_model] def art393MonthBounds : LegalModel (Art393Tier → Nat × Nat) :=
  ⟨{ source := art393ConductChannels.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、十年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位行贿罪情节严重档为0至36个整月，情节特别严重档为36至120个整月，法定最高刑封顶于120个月。"
     scopeNote := "对单位及直接负责的主管人员和其他直接责任人员均须并处罚金。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .seriousUpToThreeYearsOrDetentionAndFine => (0, 36)
   | .especiallySeriousThreeToTenYearsAndFine => (36, 120)⟩

/-- 《解释（二）》第16条第1款明列的两类单位行贿意志与利益归属形态。 -/
@[legal_model, legal_non_action] inductive Art393UnitDecisionMode where
  | collectiveDecisionGainToUnit
  | controllerOrSupervisorDecisionGainToUnit
  deriving DecidableEq, Repr

@[legal_model] def art393UnitDecisionModes : LegalModel (List Art393UnitDecisionMode) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 16, "1"⟩,
        "为谋取不正当利益向国家工作人员行贿，具有下列情形之一的，以单位行贿罪定罪处罚："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 16, "1.1"⟩,
        "（一）单位集体决定，违法所得归单位所有的；"⟩,
        .authoritativeInterpretation, "第16条第1款第1项单位集体决定且违法所得归单位所有。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 16, "1.2"⟩,
        "（二）单位实际控制人或者主管人员决定，违法所得归单位所有的。"⟩,
        .authoritativeInterpretation, "第16条第1款第2项单位实际控制人或者主管人员决定且违法所得归单位所有。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不仅单位集体决定可构成单位行贿罪，单位实际控制人或者主管人员决定行贿且违法所得归单位所有的，亦归入单位行贿罪。"
     scopeNote := "若个人财产与单位财产高度混同且不正当利益实际归个人所有，则依第16条第2款排除单位行贿罪而定行贿罪。" },
   [.collectiveDecisionGainToUnit, .controllerOrSupervisorDecisionGainToUnit]⟩

@[legal_model] def art393UnitDecisionModeTerms :
    LegalModel.EnumerationMapping art393UnitDecisionModes :=
  { entries := [
      ("单位集体决定，违法所得归单位所有的", [.collectiveDecisionGainToUnit]),
      ("单位实际控制人或者主管人员决定，违法所得归单位所有的", [.controllerOrSupervisorDecisionGainToUnit])] }

/-- 单位名义或关联向国家工作人员行贿时的二元罪名路由（第393条单位行贿罪 vs. 第389、390条个人行贿罪）。 -/
@[legal_model, legal_non_action] inductive Art393BriberyChargeRoute where
  | art393UnitActiveBribery
  | art389_390PersonalBribery
  deriving DecidableEq, Repr

@[legal_model] def art393BriberyChargeRoutes : LegalModel (List Art393BriberyChargeRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 16, "2"⟩,
        "个人财产和单位财产高度混同，单位通过行贿获得不正当利益实际归个人所有的，以行贿罪定罪处罚。"⟩
     supporting := [
       ⟨art393UnitDecisionModes.reading.source, .authoritativeInterpretation,
        "第16条第1款以单位行贿罪定罪处罚的正面路由。"⟩,
       ⟨art393ConductChannels.reading.source, .relatedProvision,
        "刑法第393条后段因行贿取得的违法所得归个人所有的，依照第389、390条定罪处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "涉单位向国家工作人员行贿案件在单位行贿罪（第393条）与个人行贿罪（第389、390条）之间二元分流。"
     scopeNote := "转入个人行贿罪后不再适用第393条的20万元起点与10年封顶，而适用第390条三档法定刑（最高无期徒刑）。" },
   [.art393UnitActiveBribery, .art389_390PersonalBribery]⟩

@[legal_model] def art393BriberyChargeRouteTerms :
    LegalModel.EnumerationMapping art393BriberyChargeRoutes :=
  { entries := [
      ("以单位行贿罪定罪处罚", [.art393UnitActiveBribery]),
      ("以行贿罪定罪处罚", [.art389_390PersonalBribery])] }

/-- 《解释（二）》第4条第1款明列的五类单位行贿数额减半入罪／升档情节。 -/
@[legal_model, legal_non_action] inductive Art393AggravatingPlot where
  | bribeThreeOrMorePersons
  | illegalProceedsUsedForBribery
  | keyFieldIllegalOrCriminalActivity
  | bribeSupervisionEnforcementJudicialAffectingFairness
  | badImpactOrOtherSeriousConsequences
  deriving DecidableEq, Repr

@[legal_model] def art393AggravatingPlots : LegalModel (List Art393AggravatingPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 4, "1"⟩,
        "单位行贿数额在二十万元以上的，或者数额在十万元以上不满二十万元，具有下列情形之一的，应当认定为刑法第三百九十三条规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 4, "1.1"⟩,
        "（一）向三人以上行贿的；"⟩,
        .authoritativeInterpretation, "第4条第1款第1项向三人以上行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 4, "1.2"⟩,
        "（二）将违法所得用于行贿的；"⟩,
        .authoritativeInterpretation, "第4条第1款第2项将违法所得用于行贿情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 4, "1.3"⟩,
        "（三）在生态环境、财政金融、安全生产、食品药品、防灾救灾、社会保障、教育、医疗等领域行贿，实施违法犯罪活动的；"⟩,
        .authoritativeInterpretation, "第4条第1款第3项重点民生监管领域行贿实施违法犯罪活动情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 4, "1.4"⟩,
        "（四）对监察、行政执法、司法工作人员行贿，影响办案公正的；"⟩,
        .authoritativeInterpretation, "第4条第1款第4项对监察、行政执法、司法工作人员行贿影响办案公正情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 4, "1.5"⟩,
        "（五）造成恶劣影响或者其他严重后果的。"⟩,
        .authoritativeInterpretation, "第4条第1款第5项造成恶劣影响或其他严重后果情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位行贿具备向三人以上行贿等五类情形之一的，‘情节严重’与‘情节特别严重’数额起点分别由20万元、200万元减半为10万元、100万元。"
     scopeNote := "第1项‘三人以上’含3人本数；第4条第2款复用上述五类情形判定‘情节特别严重’。" },
   [.bribeThreeOrMorePersons,
    .illegalProceedsUsedForBribery,
    .keyFieldIllegalOrCriminalActivity,
    .bribeSupervisionEnforcementJudicialAffectingFairness,
    .badImpactOrOtherSeriousConsequences]⟩

@[legal_model] def art393AggravatingPlotTerms :
    LegalModel.EnumerationMapping art393AggravatingPlots :=
  { entries := [
      ("向三人以上行贿的", [.bribeThreeOrMorePersons]),
      ("将违法所得用于行贿的", [.illegalProceedsUsedForBribery]),
      ("在生态环境、财政金融、安全生产",
       [.keyFieldIllegalOrCriminalActivity]),
      ("对监察、行政执法、司法工作人员行贿，影响办案公正的",
       [.bribeSupervisionEnforcementJudicialAffectingFairness]),
      ("造成恶劣影响或者其他严重后果的", [.badImpactOrOtherSeriousConsequences])] }

/-- 转入第389、390条个人行贿罪时的三档法定刑幅度（供精确对比转致前后的最高刑天花板差异）。 -/
@[legal_model, legal_non_action] inductive Art390PersonalBriberyTier where
  | upToThreeYearsOrDetentionAndFine
  | threeToTenYearsAndFine
  | tenYearsUpOrLifeAndFineOrConfiscation
  deriving DecidableEq, Repr

@[legal_model] def art390PersonalBriberyTiers : LegalModel (List Art390PersonalBriberyTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "1"
        "对犯行贿罪的，处三年以下有期徒刑或者拘役，并处罚金；因行贿谋取不正当利益，情节严重的，或者使国家利益遭受重大损失的，处三年以上十年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "1"
        "为谋取不正当利益，给予国家工作人员以财物的，是行贿罪。",
        .relatedProvision, "刑法第389条第1款行贿罪基础定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人行贿罪设三年以下、三至十年、十年以上或无期徒刑三档法定刑，最高刑突破第393条的十年上限而达无期徒刑。"
     scopeNote := "供第393条后段及《解释（二）》第16条第2款转致个人行贿罪时核定刑档与无期徒刑可达性。" },
   [.upToThreeYearsOrDetentionAndFine,
    .threeToTenYearsAndFine,
    .tenYearsUpOrLifeAndFineOrConfiscation]⟩

@[legal_model] def art390PersonalBriberyTierTerms :
    LegalModel.EnumerationMapping art390PersonalBriberyTiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役，并处罚金", [.upToThreeYearsOrDetentionAndFine]),
      ("处三年以上十年以下有期徒刑，并处罚金", [.threeToTenYearsAndFine]),
      ("处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产", [.tenYearsUpOrLifeAndFineOrConfiscation])] }

/-- 第390条第1款个人行贿罪三档有期徒刑整月数上下限及是否可判处无期徒刑（单罪有期徒刑上限按第45条180个月计）。 -/
@[legal_model] def art390FixedTermBoundsAndLife :
    LegalModel (Art390PersonalBriberyTier → (Nat × Nat) × Bool) :=
  ⟨{ source := art390PersonalBriberyTiers.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、十年分界含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "个人行贿罪第一档为0至36个月（无无期），第二档为36至120个月（无无期），第三档有期徒刑为120至180个月且可选无期徒刑。"
     scopeNote := "第三档同时配置并处罚金或者没收财产。"
     assumptions := ["1年=12个月；单罪有期徒刑上限按刑法第45条15年（180个月）计。"] },
   fun
   | .upToThreeYearsOrDetentionAndFine => ((0, 36), false)
   | .threeToTenYearsAndFine => ((36, 120), false)
   | .tenYearsUpOrLifeAndFineOrConfiscation => ((120, 180), true)⟩

/-- 第393条与《解释（二）》第4条、第16条综合事实记录。 -/
@[legal_model] structure Art393Facts where
  briberyConductToOfficial : FactStatus
  collectiveUnitDecision : FactStatus
  controllerOrSupervisorDecision : FactStatus
  illegalGainBelongsToUnit : FactStatus
  illegalGainBelongsToIndividual : FactStatus
  personalAndUnitAssetsHighlyCommingled : FactStatus
  improperBenefitActuallyBelongsToIndividual : FactStatus
  bribedOfficialCount : Nat
  illegalProceedsUsedForBribery : FactStatus
  keyFieldIllegalOrCriminalActivity : FactStatus
  bribeSupervisionEnforcementJudicialAffectingFairness : FactStatus
  badImpactOrOtherSeriousConsequences : FactStatus
  bribeFen : Nat

/-- 汇总《解释（二）》第4条五类情节（第1项由 `3 ≤ bribedOfficialCount` 判定）。 -/
@[legal_model] def art393AnyPlot (f : Art393Facts) : FactStatus :=
  (FactStatus.ofBool (decide (3 ≤ f.bribedOfficialCount))).or
    (f.illegalProceedsUsedForBribery.or
      (f.keyFieldIllegalOrCriminalActivity.or
        (f.bribeSupervisionEnforcementJudicialAffectingFairness.or
          f.badImpactOrOtherSeriousConsequences)))

/-- 第393条后段与《解释（二）》第16条第1、2款的罪名归属判定模型：
1. 若 `illegalGainBelongsToIndividual`（违法所得归个人所有）或者 `personalAndUnitAssetsHighlyCommingled ∧ improperBenefitActuallyBelongsToIndividual`（个人财产与单位财产高度混同且不正当利益实际归个人所有）成立，则即便具有单位集体决定或主管人员决定形式，一律转入第389、390条个人行贿罪（`some .art389_390PersonalBribery`）；
2. 若上述两类个人归属触发条件均被否定（`.negated`），且具备单位集体决定或实际控制人／主管人员决定、违法所得归单位所有，则归入第393条单位行贿罪（`some .art393UnitActiveBribery`）。 -/
@[legal_model] def art393ChargeRouting :
    LegalModel (Art393Facts → FactStatus × Option Art393BriberyChargeRoute) :=
  ⟨{ source := art393BriberyChargeRoutes.reading.source
     supporting := [
       ⟨art393UnitDecisionModes.reading.source, .authoritativeInterpretation,
        "第16条第1款集体决定或实际控制人／主管人员决定且违法所得归单位所有的定单位行贿罪。"⟩,
       ⟨art393ConductChannels.reading.source, .relatedProvision,
        "刑法第393条后段因行贿取得的违法所得归个人所有的转依第389、390条定罪处罚。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "1"
        "为谋取不正当利益，给予国家工作人员以财物的，是行贿罪。",
        .relatedProvision, "转致目标罪名行贿罪定义。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "违法所得归个人所有或财产高度混同致不正当利益实际归个人所有构成对单位外壳的穿透门禁，优先转致个人行贿罪；仅在个人归属排除且满足单位决策与单位归属时适用单位行贿罪。"
     scopeNote := "本函数仅判定单位行贿与个人行贿的罪名归属路由，具体是否达到各该罪名的追诉数额门槛由下游量刑模型接续核定。"
     externalFacts := ["向国家工作人员行贿事实、单位决策方式、违法所得归属及个人与单位财产混同程度。"] },
   fun f =>
     let personalConvert :=
       f.illegalGainBelongsToIndividual.or
         (f.personalAndUnitAssetsHighlyCommingled.and f.improperBenefitActuallyBelongsToIndividual)
     let unitAttr :=
       (f.collectiveUnitDecision.or f.controllerOrSupervisorDecision).and f.illegalGainBelongsToUnit
     match f.briberyConductToOfficial with
     | .negated => (.negated, none)
     | .undetermined => (.undetermined, none)
     | .established =>
       match personalConvert with
       | .established => (.established, some .art389_390PersonalBribery)
       | .undetermined => (.undetermined, none)
       | .negated =>
         match unitAttr with
         | .established => (.established, some .art393UnitActiveBribery)
         | .negated => (.negated, none)
         | .undetermined => (.undetermined, none)⟩

/-- 第393条完整评估输出结构：区分单位行贿两档与转致个人行贿三档、双罚金标记及无期徒刑可达性。 -/
@[legal_model] structure Art393EvaluationOutcome where
  conviction : FactStatus
  route : Option Art393BriberyChargeRoute
  unitTier : Option Art393Tier
  personalTier : Option Art390PersonalBriberyTier
  imposesUnitFine : Bool
  imposesIndividualFine : Bool
  allowsLifeImprisonment : Bool
  deriving DecidableEq, Repr

/-- 第393条结合《解释（二）》第4条、第16条及《法释〔2016〕9号》第7至9条（个人行贿纯数额 3万／100万／500万基准）的全链路评估模型：
- 归入 `.art393UnitActiveBribery` 时：按《解释（二）》第4条 20万（或10万加情节）入 `≤ 36` 个月档、200万（或100万加情节）入 `36–120` 个月档，单位与直接责任人员双处并处罚金，`allowsLifeImprisonment = false`；
- 转入 `.art389_390PersonalBribery` 时：按《法释〔2016〕9号》第7至9条纯数额 3万元（`3_000_000` 分）入 `≤ 36` 个月档、100万元（`100_000_000` 分）入 `36–120` 个月档、500万元（`500_000_000` 分）入 `120–180` 个月或无期徒刑档（`allowsLifeImprisonment = true`），仅对个人判处财产刑（`imposesUnitFine = false`）。 -/
@[legal_model] def art393FullEvaluation :
    LegalModel (Art393Facts → Art393EvaluationOutcome) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 4, "2"⟩,
        "单位行贿数额在二百万元以上的，或者数额在一百万元以上不满二百万元，具有前款规定的情形之一的，应当认定为刑法第三百九十三条规定的“情节特别严重”。"⟩
     supporting := [
       ⟨art393AggravatingPlots.reading.source, .authoritativeInterpretation,
        "《解释（二）》第4条第1款单位行贿‘情节严重’20万元及10万元加情节标准。"⟩,
       ⟨art393BriberyChargeRoutes.reading.source, .authoritativeInterpretation,
        "《解释（二）》第16条第2款财产高度混同且不正当利益实际归个人所有的转定行贿罪。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "1"⟩,
        "为谋取不正当利益，向国家工作人员行贿，数额在三万元以上的，应当依照刑法第三百九十条的规定以行贿罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "转致个人行贿罪后的纯数额入罪基准3万元（3,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 8, "1.1"⟩,
        "（一）行贿数额在一百万元以上不满五百万元的；"⟩,
        .authoritativeInterpretation, "转致个人行贿罪后的纯数额‘情节严重’基准100万元（100,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 9, "1.1"⟩,
        "（一）行贿数额在五百万元以上的；"⟩,
        .authoritativeInterpretation, "转致个人行贿罪后的纯数额‘情节特别严重’基准500万元（500,000,000分，最高无期徒刑）。"⟩,
       ⟨art393ConductChannels.reading.source, .relatedProvision, "刑法第393条单位行贿两档双罚金与转致规定。"⟩,
       ⟨art390PersonalBriberyTiers.reading.source, .relatedProvision, "刑法第390条第1款行贿罪三档法定刑（最高无期徒刑）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位行贿按20万／10万+情节与200万／100万+情节分两档（最高10年，双罚金）；一旦违法所得归个人或财产混同致利益实际归个人而转入行贿罪，纯数额门槛降至3万，且500万以上解锁十年以上有期徒刑或无期徒刑第三档。"
     scopeNote := "转致个人行贿分支聚焦纯数额三档阶梯（3万／100万／500万）以量化单位转个人后的入罪下探与上限突破；《法释〔2016〕9号》第7条第2款1万元加情节等细项在个人行贿专题另核。"
     assumptions := ["金额以人民币整数分计，受贿国家工作人员人数以自然数计。"]
     externalFacts := ["行贿事实、利益归属与财产混同状态、受贿官员人数、其余四类加重情节及行贿金额。"] },
   fun f =>
     match art393ChargeRouting.expected f with
     | (.negated, _) => ⟨.negated, none, none, none, false, false, false⟩
     | (.undetermined, _) => ⟨.undetermined, none, none, none, false, false, false⟩
     | (_, none) => ⟨.undetermined, none, none, none, false, false, false⟩
     | (_, some .art393UnitActiveBribery) =>
       let plots := art393AnyPlot f
       let baseGate := amountOrHalvedPlotGate 20_000_000 10_000_000 f.bribeFen plots
       let highGate := amountOrHalvedPlotGate 200_000_000 100_000_000 f.bribeFen plots
       let (conv, uTier) :=
         selectTwoTierBand .seriousUpToThreeYearsOrDetentionAndFine
           .especiallySeriousThreeToTenYearsAndFine .established baseGate highGate
       if conv = .established then
         ⟨.established, some .art393UnitActiveBribery, uTier, none, true, true, false⟩
       else
         ⟨conv, none, none, none, false, false, false⟩
     | (_, some .art389_390PersonalBribery) =>
       if 500_000_000 ≤ f.bribeFen then
         ⟨.established, some .art389_390PersonalBribery, none,
          some .tenYearsUpOrLifeAndFineOrConfiscation, false, true, true⟩
       else if 100_000_000 ≤ f.bribeFen then
         ⟨.established, some .art389_390PersonalBribery, none,
          some .threeToTenYearsAndFine, false, true, false⟩
       else if 3_000_000 ≤ f.bribeFen then
         ⟨.established, some .art389_390PersonalBribery, none,
          some .upToThreeYearsOrDetentionAndFine, false, true, false⟩
       else
         ⟨.negated, none, none, none, false, false, false⟩⟩

/-- 第393条单位行贿两档（最高120个月、无无期）与第390条个人行贿三档（最高可达无期徒刑）法定刑结构对比定理。 -/
theorem art393_vs_art390_ceiling_and_dual_fine_structure :
    art393MonthBounds.expected .seriousUpToThreeYearsOrDetentionAndFine = (0, 36) ∧
    art393MonthBounds.expected .especiallySeriousThreeToTenYearsAndFine = (36, 120) ∧
    art390FixedTermBoundsAndLife.expected .upToThreeYearsOrDetentionAndFine = ((0, 36), false) ∧
    art390FixedTermBoundsAndLife.expected .threeToTenYearsAndFine = ((36, 120), false) ∧
    art390FixedTermBoundsAndLife.expected .tenYearsUpOrLifeAndFineOrConfiscation = ((120, 180), true) ∧
    withinMonthBounds.expected (art393MonthBounds.expected .especiallySeriousThreeToTenYearsAndFine) 120 = true ∧
    withinMonthBounds.expected (art393MonthBounds.expected .especiallySeriousThreeToTenYearsAndFine) 121 = false ∧
    withinMonthBounds.expected
      (art390FixedTermBoundsAndLife.expected .tenYearsUpOrLifeAndFineOrConfiscation).1 180 = true ∧
    withinMonthBounds.expected
      (art390FixedTermBoundsAndLife.expected .tenYearsUpOrLifeAndFineOrConfiscation).1 181 = false := by
  decide

/-- 第393条与《解释（二）》第16条罪名分流充要刻画定理：
精确刻画归入第393条单位行贿罪与穿透转致第389、390条个人行贿罪的充要条件。 -/
theorem art393ChargeRouting_iff (f : Art393Facts) :
    (art393ChargeRouting.expected f = (.established, some .art389_390PersonalBribery) ↔
      f.briberyConductToOfficial = .established ∧
      (f.illegalGainBelongsToIndividual = .established ∨
       (f.personalAndUnitAssetsHighlyCommingled = .established ∧
        f.improperBenefitActuallyBelongsToIndividual = .established))) ∧
    (art393ChargeRouting.expected f = (.established, some .art393UnitActiveBribery) ↔
      f.briberyConductToOfficial = .established ∧
      f.illegalGainBelongsToIndividual = .negated ∧
      (f.personalAndUnitAssetsHighlyCommingled = .negated ∨
       f.improperBenefitActuallyBelongsToIndividual = .negated) ∧
      (f.collectiveUnitDecision = .established ∨
       f.controllerOrSupervisorDecision = .established) ∧
      f.illegalGainBelongsToUnit = .established) := by
  unfold art393ChargeRouting
  dsimp only
  cases f.briberyConductToOfficial <;>
    cases f.illegalGainBelongsToIndividual <;>
    cases f.personalAndUnitAssetsHighlyCommingled <;>
    cases f.improperBenefitActuallyBelongsToIndividual <;>
    cases f.collectiveUnitDecision <;>
    cases f.controllerOrSupervisorDecision <;>
    cases f.illegalGainBelongsToUnit <;>
    simp [FactStatus.and, FactStatus.or]

/-- 第393条单位行贿分支两档选档及单位＋直接责任人员双罚金充要刻画定理。 -/
theorem art393UnitSentencing_iff (f : Art393Facts)
    (hRoute : art393ChargeRouting.expected f = (.established, some .art393UnitActiveBribery)) :
    ((art393FullEvaluation.expected f).conviction = .established ↔
      20_000_000 ≤ f.bribeFen ∨ (10_000_000 ≤ f.bribeFen ∧ art393AnyPlot f = .established)) ∧
    ((art393FullEvaluation.expected f).unitTier =
        some .especiallySeriousThreeToTenYearsAndFine ↔
      200_000_000 ≤ f.bribeFen ∨ (100_000_000 ≤ f.bribeFen ∧ art393AnyPlot f = .established)) ∧
    ((art393FullEvaluation.expected f).conviction = .established →
      (art393FullEvaluation.expected f).route = some .art393UnitActiveBribery ∧
      (art393FullEvaluation.expected f).imposesUnitFine = true ∧
      (art393FullEvaluation.expected f).imposesIndividualFine = true ∧
      (art393FullEvaluation.expected f).allowsLifeImprisonment = false) := by
  have hSub1 : 200_000_000 ≤ f.bribeFen → 20_000_000 ≤ f.bribeFen := by omega
  have hSub2 : 100_000_000 ≤ f.bribeFen → 20_000_000 ≤ f.bribeFen := by omega
  unfold art393FullEvaluation selectTwoTierBand amountOrHalvedPlotGate
  dsimp only
  rw [hRoute]
  dsimp only
  cases hP : art393AnyPlot f <;>
    cases h200 : decide (200_000_000 ≤ f.bribeFen) <;>
    cases h100 : decide (100_000_000 ≤ f.bribeFen) <;>
    cases h20 : decide (20_000_000 ≤ f.bribeFen) <;>
    cases h10 : decide (10_000_000 ≤ f.bribeFen) <;>
    simp_all [FactStatus.ofBool, FactStatus.and, FactStatus.or]

/-- 《解释（二）》第4条单位行贿数额 ±1 分边界与受贿官员人数 2 人 vs. 3 人计数边界定理。 -/
theorem art393_fen_and_official_count_boundaries :
    let unitBase (officials : Nat) (fen : Nat) : Art393Facts := {
      briberyConductToOfficial := .established
      collectiveUnitDecision := .negated
      controllerOrSupervisorDecision := .established
      illegalGainBelongsToUnit := .established
      illegalGainBelongsToIndividual := .negated
      personalAndUnitAssetsHighlyCommingled := .negated
      improperBenefitActuallyBelongsToIndividual := .negated
      bribedOfficialCount := officials
      illegalProceedsUsedForBribery := .negated
      keyFieldIllegalOrCriminalActivity := .negated
      bribeSupervisionEnforcementJudicialAffectingFairness := .negated
      badImpactOrOtherSeriousConsequences := .negated
      bribeFen := fen
    }
    -- 向2人 vs. 3人行贿在15万元与150万元处的精确分流
    (art393FullEvaluation.expected (unitBase 2 15_000_000)).conviction = .negated ∧
    (art393FullEvaluation.expected (unitBase 3 15_000_000)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 2 150_000_000)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 3 150_000_000)).unitTier =
      some .especiallySeriousThreeToTenYearsAndFine ∧
    -- 10万／20万／100万／200万四个数额节点 ±1 分边界
    (art393FullEvaluation.expected (unitBase 3 9_999_999)).conviction = .negated ∧
    (art393FullEvaluation.expected (unitBase 3 10_000_000)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 1 19_999_999)).conviction = .negated ∧
    (art393FullEvaluation.expected (unitBase 1 20_000_000)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 3 99_999_999)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 3 100_000_000)).unitTier =
      some .especiallySeriousThreeToTenYearsAndFine ∧
    (art393FullEvaluation.expected (unitBase 1 199_999_999)).unitTier =
      some .seriousUpToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (unitBase 1 200_000_000)).unitTier =
      some .especiallySeriousThreeToTenYearsAndFine := by
  decide

/-- 第393条后段与《解释（二）》第16条第2款“违法所得归个人／财产高度混同致利益归个人”转化实质后果定理：
1. **入罪门槛下探（20万元 → 3万元）**：行贿 3 万元（`3_000_000` 分，无加重情节）在单位行贿罪下不构成犯罪（`2_999_999` 分在个人行贿罪下亦不构成犯罪），但一旦个人与单位财产高度混同且不正当利益实际归个人所有，在 `3_000_000` 分即构成第389、390条行贿罪；
2. **法定最高刑上限突破（10年封顶 → 可处无期徒刑）**：行贿 500 万元（`500_000_000` 分）在单位行贿罪下最高止步于 `36–120` 个月（`allowsLifeImprisonment = false`），但一旦违法所得归个人或财产高度混同致利益实际归个人所有，即升入第390条第三档（`100_000_000` 分入三至十年档、`499_999_999` 分仍为三至十年档、`500_000_000` 分直达十年以上有期徒刑或无期徒刑，`allowsLifeImprisonment = true`）。 -/
theorem art393_personal_gain_and_commingling_conversion_impact :
    let unitShell (fen : Nat) : Art393Facts := {
      briberyConductToOfficial := .established
      collectiveUnitDecision := .established
      controllerOrSupervisorDecision := .negated
      illegalGainBelongsToUnit := .established
      illegalGainBelongsToIndividual := .negated
      personalAndUnitAssetsHighlyCommingled := .negated
      improperBenefitActuallyBelongsToIndividual := .negated
      bribedOfficialCount := 1
      illegalProceedsUsedForBribery := .negated
      keyFieldIllegalOrCriminalActivity := .negated
      bribeSupervisionEnforcementJudicialAffectingFairness := .negated
      badImpactOrOtherSeriousConsequences := .negated
      bribeFen := fen
    }
    let commingled (fen : Nat) : Art393Facts :=
      { unitShell fen with
        personalAndUnitAssetsHighlyCommingled := .established
        improperBenefitActuallyBelongsToIndividual := .established }
    let directPersonalGain (fen : Nat) : Art393Facts :=
      { unitShell fen with illegalGainBelongsToIndividual := .established }
    -- 3万元处：单位行贿不入罪 vs. 财产混同转个人行贿入罪（及 2,999,999 分下界）
    (art393FullEvaluation.expected (unitShell 3_000_000)).conviction = .negated ∧
    (art393FullEvaluation.expected (commingled 2_999_999)).conviction = .negated ∧
    (art393FullEvaluation.expected (commingled 3_000_000)).route =
      some .art389_390PersonalBribery ∧
    (art393FullEvaluation.expected (commingled 3_000_000)).personalTier =
      some .upToThreeYearsOrDetentionAndFine ∧
    -- 100万元与500万元处：转个人行贿后的第2档／第3档 ±1 分边界与无期徒刑解锁
    (art393FullEvaluation.expected (commingled 99_999_999)).personalTier =
      some .upToThreeYearsOrDetentionAndFine ∧
    (art393FullEvaluation.expected (commingled 100_000_000)).personalTier =
      some .threeToTenYearsAndFine ∧
    (art393FullEvaluation.expected (commingled 499_999_999)).personalTier =
      some .threeToTenYearsAndFine ∧
    (art393FullEvaluation.expected (unitShell 500_000_000)).allowsLifeImprisonment = false ∧
    (art393FullEvaluation.expected (commingled 500_000_000)).allowsLifeImprisonment = true ∧
    (art393FullEvaluation.expected (directPersonalGain 500_000_000)).personalTier =
      some .tenYearsUpOrLifeAndFineOrConfiscation := by
  decide

/-! ## 四、第395条：巨额财产来源不明罪（差额精确核算与追缴）及隐瞒境外存款罪（主动交代转回境内从宽门禁） -/

/-- 第395条第1款巨额财产来源不明罪的两档法定刑（均无并处罚金，差额部分予以追缴）。 -/
@[legal_model, legal_non_action] inductive Art395UnexplainedTier where
  | hugeUpToFiveYearsOrDetention
  | especiallyHugeFiveToTenYears
  deriving DecidableEq, Repr

@[legal_model] def art395UnexplainedTiers : LegalModel (List Art395UnexplainedTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 395 "1"
        "国家工作人员的财产、支出明显超过合法收入，差额巨大的，可以责令该国家工作人员说明来源，不能说明来源的，差额部分以非法所得论，处五年以下有期徒刑或者拘役；差额特别巨大的，处五年以上十年以下有期徒刑。财产的差额部分予以追缴。"
     methods := [.literal]
     conclusion := "巨额财产来源不明罪分设差额巨大（五年以下有期徒刑或者拘役）与差额特别巨大（五年以上十年以下有期徒刑）两档自由刑，并对不能说明来源的差额部分予以追缴。"
     scopeNote := "犯罪主体限于国家工作人员；已查证属贪污、受贿等具体上游犯罪所得的部分依法按各该罪定罪并从中扣除。" },
   [.hugeUpToFiveYearsOrDetention, .especiallyHugeFiveToTenYears]⟩

@[legal_model] def art395UnexplainedTierTerms :
    LegalModel.EnumerationMapping art395UnexplainedTiers :=
  { entries := [
      ("处五年以下有期徒刑或者拘役", [.hugeUpToFiveYearsOrDetention]),
      ("差额特别巨大的，处五年以上十年以下有期徒刑", [.especiallyHugeFiveToTenYears])] }

/-- 第395条第1款两档自由刑整月数区间：差额巨大 0 至 60 个月，差额特别巨大 60 至 120 个月。 -/
@[legal_model] def art395UnexplainedMonthBounds :
    LegalModel (Art395UnexplainedTier → Nat × Nat) :=
  ⟨{ source := art395UnexplainedTiers.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "五年、十年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "差额巨大档为0至60个整月，差额特别巨大档为60至120个整月（含本数）。"
     scopeNote := "本条第1款未配置罚金刑，但规定财产的差额部分予以追缴。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .hugeUpToFiveYearsOrDetention => (0, 60)
   | .especiallyHugeFiveToTenYears => (60, 120)⟩

/-- 《解释（二）》第5条第2款规定的两类巨额财产来源不明从重处罚情形。 -/
@[legal_model, legal_non_action] inductive Art395HeavyPunishmentFactor where
  | expenditureUsedForIllegalActivity
  | previouslyDisciplinedForConcealingProperty
  deriving DecidableEq, Repr

@[legal_model] def art395HeavyPunishmentFactors : LegalModel (List Art395HeavyPunishmentFactor) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 5, "2"⟩,
        "实施前款行为，具有下列情形之一的，从重处罚："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 5, "2.1"⟩,
        "（一）将支出用于非法活动的；"⟩,
        .authoritativeInterpretation, "第5条第2款第1项将支出用于非法活动从重处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 5, "2.2"⟩,
        "（二）曾因瞒报财产依纪依法被处分的。"⟩,
        .authoritativeInterpretation, "第5条第2款第2项曾因瞒报财产依纪依法被处分从重处罚。"⟩]
     methods := [.literal]
     conclusion := "犯巨额财产来源不明罪具有将支出用于非法活动或曾因瞒报财产依纪依法被处分情形之一的，在法定刑幅度内从重处罚。"
     scopeNote := "该两项为幅内从重处罚情节，不改变300万元入罪与1000万元升档的法定数额边界。" },
   [.expenditureUsedForIllegalActivity, .previouslyDisciplinedForConcealingProperty]⟩

@[legal_model] def art395HeavyPunishmentFactorTerms :
    LegalModel.EnumerationMapping art395HeavyPunishmentFactors :=
  { entries := [
      ("将支出用于非法活动的", [.expenditureUsedForIllegalActivity]),
      ("曾因瞒报财产依纪依法被处分的", [.previouslyDisciplinedForConcealingProperty])] }

/-- 第395条第1款不能说明来源财产差额（分）的精确整数核计：
`(现有财产 + 支出) - (合法收入 + 能够说明合法／特定来源的数额)`（未超出时饱和归零）。 -/
@[legal_model] def unexplainedDiffFen
    (propertyFen expenditureFen lawfulIncomeFen explainedAmountFen : Nat) : Nat :=
  (propertyFen + expenditureFen) - (lawfulIncomeFen + explainedAmountFen)

/-- 第395条第1款案件事实记录。 -/
@[legal_model] structure Art395UnexplainedFacts where
  isStateFunctionary : FactStatus
  orderedAndFailedToExplain : FactStatus
  propertyFen : Nat
  expenditureFen : Nat
  lawfulIncomeFen : Nat
  explainedAmountFen : Nat
  expenditureUsedForIllegalActivity : FactStatus
  previouslyDisciplinedForConcealingProperty : FactStatus

/-- 第395条第1款结合《解释（二）》第5条的定罪、选档、差额强制追缴及从重处罚评估模型：
返回 `(定罪状态, 自由刑档位, 应予追缴的非法所得差额分, 从重处罚状态)`。
- `300_000_000 ≤ diffFen < 1_000_000_000`（300万元以上不满1000万元）→ “差额巨大”（`0–60` 个月）；
- `1_000_000_000 ≤ diffFen`（1000万元以上）→ “差额特别巨大”（`60–120` 个月）；
- 定罪成立时强制追缴全部不能说明来源差额 `diffFen`（未定罪时本罪追缴额为 `0`）。 -/
@[legal_model] def art395UnexplainedEvaluation :
    LegalModel
      (Art395UnexplainedFacts →
        FactStatus × Option Art395UnexplainedTier × Nat × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 5, "1"⟩,
        "国家工作人员的财产、支出明显超过合法收入，不能说明来源，差额在三百万元以上不满一千万元、差额在一千万元以上的，应当分别认定为刑法第三百九十五条第一款规定的“差额巨大”、“差额特别巨大”。"⟩
     supporting := [
       ⟨art395HeavyPunishmentFactors.reading.source, .authoritativeInterpretation,
        "《解释（二）》第5条第2款两类从重处罚情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨art395UnexplainedTiers.reading.source, .relatedProvision,
        "刑法第395条第1款两档刑罚及‘财产的差额部分予以追缴’规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员经责令说明而不能说明来源的财产与支出超合法收入差额达300万元（300,000,000分）构成差额巨大（五年以下），达1000万元（1,000,000,000分）构成差额特别巨大（五至十年），差额部分全额追缴，具第5条第2款情形之一的从重处罚。"
     scopeNote := "差额不满300万元的不构成本罪，由党纪政务处分及违纪所得收缴程序另行处理。"
     assumptions := ["财产、支出、合法收入与已说明来源数额均以人民币整数分核计。"]
     externalFacts := ["国家工作人员身份、责令说明后仍不能说明来源事实、四项收支财产数额及两项从重情节。"] },
   fun f =>
     let diff :=
       unexplainedDiffFen f.propertyFen f.expenditureFen f.lawfulIncomeFen f.explainedAmountFen
     let core := f.isStateFunctionary.and f.orderedAndFailedToExplain
     if diff < 300_000_000 then
       (.negated, none, 0, .negated)
     else
       match core with
       | .negated => (.negated, none, 0, .negated)
       | .undetermined => (.undetermined, none, 0, .negated)
       | .established =>
         let tier :=
           if 1_000_000_000 ≤ diff then .especiallyHugeFiveToTenYears
           else .hugeUpToFiveYearsOrDetention
         let heavy :=
           f.expenditureUsedForIllegalActivity.or f.previouslyDisciplinedForConcealingProperty
         (.established, some tier, diff, heavy)⟩

/-- 第395条第2款隐瞒境外存款的两类法定处断路径（二年以下有期徒刑或拘役 vs. 情节较轻酌情行政处分）。 -/
@[legal_model, legal_non_action] inductive Art395OverseasDisposition where
  | criminalUpToTwoYearsOrDetention
  | minorAdministrativeSanction
  deriving DecidableEq, Repr

@[legal_model] def art395OverseasDispositions : LegalModel (List Art395OverseasDisposition) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 395 "2"
        "国家工作人员在境外的存款，应当依照国家规定申报。数额较大、隐瞒不报的，处二年以下有期徒刑或者拘役；情节较轻的，由其所在单位或者上级主管机关酌情给予行政处分。"
     methods := [.literal]
     conclusion := "国家工作人员隐瞒境外存款达数额较大的，一般处二年以下有期徒刑或者拘役；情节较轻的，可转由所在单位或上级主管机关酌情给予行政处分。"
     scopeNote := "未达数额较大（300万元）的隐瞒境外存款行为不进入刑事定罪处刑范围。" },
   [.criminalUpToTwoYearsOrDetention, .minorAdministrativeSanction]⟩

@[legal_model] def art395OverseasDispositionTerms :
    LegalModel.EnumerationMapping art395OverseasDispositions :=
  { entries := [
      ("处二年以下有期徒刑或者拘役", [.criminalUpToTwoYearsOrDetention]),
      ("情节较轻的，由其所在单位或者上级主管机关酌情给予行政处分", [.minorAdministrativeSanction])] }

/-- 第395条第2款两类处断对应的自由刑整月数区间：刑事处刑为 0 至 24 个月，行政处分路径自由刑为 0 个月。 -/
@[legal_model] def art395OverseasMonthBounds :
    LegalModel (Art395OverseasDisposition → Nat × Nat) :=
  ⟨{ source := art395OverseasDispositions.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "二年上限含本数（24个月）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "二年以下有期徒刑或者拘役对应0至24个整月；情节较轻转行政处分的不处自由刑（0至0个月）。"
     scopeNote := "第395条第2款同样未配置罚金刑。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .criminalUpToTwoYearsOrDetention => (0, 24)
   | .minorAdministrativeSanction => (0, 0)⟩

/-- 《解释（二）》第6条第2款规定的两类隐瞒境外存款从重处罚情形。 -/
@[legal_model, legal_non_action] inductive Art395OverseasHeavyFactor where
  | depositUsedForIllegalActivity
  | previouslyDisciplinedForConcealingOverseasDeposit
  deriving DecidableEq, Repr

@[legal_model] def art395OverseasHeavyFactors : LegalModel (List Art395OverseasHeavyFactor) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 6, "2"⟩,
        "实施前款行为，具有下列情形之一的，从重处罚："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 6, "2.1"⟩,
        "（一）将存款用于非法活动的；"⟩,
        .authoritativeInterpretation, "第6条第2款第1项将境外存款用于非法活动从重处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 6, "2.2"⟩,
        "（二）曾因隐瞒在境外的存款依纪依法被处分的。"⟩,
        .authoritativeInterpretation, "第6条第2款第2项曾因隐瞒境外存款依纪依法被处分从重处罚。"⟩]
     methods := [.literal]
     conclusion := "隐瞒境外存款达数额较大且将存款用于非法活动或曾因隐瞒境外存款受过纪法处分的，依法从重处罚。"
     scopeNote := "仅在境外存款折合人民币达300万元以上构成第395条第2款行为时适用。" },
   [.depositUsedForIllegalActivity, .previouslyDisciplinedForConcealingOverseasDeposit]⟩

@[legal_model] def art395OverseasHeavyFactorTerms :
    LegalModel.EnumerationMapping art395OverseasHeavyFactors :=
  { entries := [
      ("将存款用于非法活动的", [.depositUsedForIllegalActivity]),
      ("曾因隐瞒在境外的存款依纪依法被处分的", [.previouslyDisciplinedForConcealingOverseasDeposit])] }

/-- 第395条第2款隐瞒境外存款案件事实记录。 -/
@[legal_model] structure Art395OverseasFacts where
  isStateFunctionary : FactStatus
  concealedUnreported : FactStatus
  depositRmbFen : Nat
  depositUsedForIllegalActivity : FactStatus
  previouslyDisciplinedForConcealingOverseasDeposit : FactStatus
  voluntaryDisclosureBeforeProsecution : FactStatus
  activelyCooperatedRepatriatingOnshore : FactStatus

/-- 第395条第2款结合《解释（二）》第6条的综合评估模型：
返回 `(数额较大隐瞒不报构成状态, 是否达300万元门槛, 从重处罚状态, 第6条第3款‘情节较轻’从宽／行政处分门禁资格)`。
注意：《解释（二）》第6条第3款要求“在被追诉前主动交代**并**积极配合将存款转回境内”两项合取成立，方可开启认定为第395条第2款“情节较轻”的裁量门禁。 -/
@[legal_model] def art395OverseasEvaluation :
    LegalModel (Art395OverseasFacts → FactStatus × Bool × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 6, "1"⟩,
        "隐瞒在境外的存款，折合人民币数额在三百万元以上的，应当认定为刑法第三百九十五条第二款规定的“数额较大”。"⟩
     supporting := [
       ⟨art395OverseasHeavyFactors.reading.source, .authoritativeInterpretation,
        "《解释（二）》第6条第2款两类从重处罚情形。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 6, "3"⟩,
        "在被追诉前主动交代并积极配合将存款转回境内的，可以认定为刑法第三百九十五条第二款规定的“情节较轻”。"⟩,
        .authoritativeInterpretation, "《解释（二）》第6条第3款被追诉前主动交代并积极配合转回境内的‘情节较轻’认定门禁。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨art395OverseasDispositions.reading.source, .relatedProvision,
        "刑法第395条第2款二年以下有期徒刑或拘役及‘情节较轻’酌情给予行政处分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员隐瞒境外存款折合人民币300万元（300,000,000分）以上构成数额较大；具第6条第2款情形之一的从重处罚；同时满足被追诉前主动交代与积极配合转回境内两要件时，具备认定为‘情节较轻’（可转行政处分）的法定资格。"
     scopeNote := "第6条第3款使用‘可以认定’，故第四分量表征‘情节较轻’法定准入门禁资格，不替代司法机关个案自由裁量。"
     assumptions := ["外币存款已按法定基准折算为人民币整数分。"]
     externalFacts := ["国家工作人员身份、隐瞒不报事实、折合人民币金额、两项从重情节以及被追诉前主动交代与配合转回境内情况。"] },
   fun f =>
     let reachesLarge := decide (300_000_000 ≤ f.depositRmbFen)
     if !reachesLarge then
       (.negated, false, .negated, .negated)
     else
       let base := f.isStateFunctionary.and f.concealedUnreported
       match base with
       | .negated => (.negated, true, .negated, .negated)
       | .undetermined => (.undetermined, true, .negated, .negated)
       | .established =>
         let heavy :=
           f.depositUsedForIllegalActivity.or
             f.previouslyDisciplinedForConcealingOverseasDeposit
         let minorGate :=
           f.voluntaryDisclosureBeforeProsecution.and
             f.activelyCooperatedRepatriatingOnshore
         (.established, true, heavy, minorGate)⟩

/-- 第395条第1款与第2款自由刑整月数上下限及 ±1 月边界核验定理。 -/
theorem art395MonthBounds_edges :
    art395UnexplainedMonthBounds.expected .hugeUpToFiveYearsOrDetention = (0, 60) ∧
    art395UnexplainedMonthBounds.expected .especiallyHugeFiveToTenYears = (60, 120) ∧
    art395OverseasMonthBounds.expected .criminalUpToTwoYearsOrDetention = (0, 24) ∧
    art395OverseasMonthBounds.expected .minorAdministrativeSanction = (0, 0) ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .hugeUpToFiveYearsOrDetention) 60 = true ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .hugeUpToFiveYearsOrDetention) 61 = false ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .especiallyHugeFiveToTenYears) 59 = false ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .especiallyHugeFiveToTenYears) 60 = true ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .especiallyHugeFiveToTenYears) 120 = true ∧
    withinMonthBounds.expected (art395UnexplainedMonthBounds.expected .especiallyHugeFiveToTenYears) 121 = false ∧
    withinMonthBounds.expected (art395OverseasMonthBounds.expected .criminalUpToTwoYearsOrDetention) 24 = true ∧
    withinMonthBounds.expected (art395OverseasMonthBounds.expected .criminalUpToTwoYearsOrDetention) 25 = false := by
  decide

/-- 第395条第1款巨额财产来源不明罪两档定罪量刑、差额全额追缴及从重处罚充要刻画定理。 -/
theorem art395UnexplainedProperty_iff (f : Art395UnexplainedFacts) :
    let diff :=
      unexplainedDiffFen f.propertyFen f.expenditureFen f.lawfulIncomeFen f.explainedAmountFen
    ((art395UnexplainedEvaluation.expected f).1 = .established ↔
      f.isStateFunctionary = .established ∧
      f.orderedAndFailedToExplain = .established ∧
      300_000_000 ≤ diff) ∧
    ((art395UnexplainedEvaluation.expected f).2.1 = some .hugeUpToFiveYearsOrDetention ↔
      f.isStateFunctionary = .established ∧
      f.orderedAndFailedToExplain = .established ∧
      300_000_000 ≤ diff ∧ diff < 1_000_000_000) ∧
    ((art395UnexplainedEvaluation.expected f).2.1 = some .especiallyHugeFiveToTenYears ↔
      f.isStateFunctionary = .established ∧
      f.orderedAndFailedToExplain = .established ∧
      1_000_000_000 ≤ diff) ∧
    ((art395UnexplainedEvaluation.expected f).1 = .established →
      (art395UnexplainedEvaluation.expected f).2.2.1 = diff ∧
      ((art395UnexplainedEvaluation.expected f).2.2.2 = .established ↔
        f.expenditureUsedForIllegalActivity = .established ∨
        f.previouslyDisciplinedForConcealingProperty = .established)) := by
  unfold art395UnexplainedEvaluation
  dsimp only
  generalize
    unexplainedDiffFen f.propertyFen f.expenditureFen f.lawfulIncomeFen f.explainedAmountFen = diff
  by_cases h300 : diff < 300_000_000
  · simp [h300]
    omega
  · simp only [h300, ↓reduceIte]
    by_cases h1000 : 1_000_000_000 ≤ diff
    · cases f.isStateFunctionary <;>
        cases f.orderedAndFailedToExplain <;>
        cases f.expenditureUsedForIllegalActivity <;>
        cases f.previouslyDisciplinedForConcealingProperty <;>
        simp [h1000, FactStatus.and, FactStatus.or] <;>
        omega
    · cases f.isStateFunctionary <;>
        cases f.orderedAndFailedToExplain <;>
        cases f.expenditureUsedForIllegalActivity <;>
        cases f.previouslyDisciplinedForConcealingProperty <;>
        simp [h1000, FactStatus.and, FactStatus.or] <;>
        omega

/-- 《解释（二）》第5条巨额财产来源不明差额 300万元／1000万元 ±1 分精确边界与多说明 1 分即出罪定理。 -/
theorem art395UnexplainedProperty_fen_boundaries :
    let mkFacts (prop exp inc expl : Nat) : Art395UnexplainedFacts := {
      isStateFunctionary := .established
      orderedAndFailedToExplain := .established
      propertyFen := prop
      expenditureFen := exp
      lawfulIncomeFen := inc
      explainedAmountFen := expl
      expenditureUsedForIllegalActivity := .negated
      previouslyDisciplinedForConcealingProperty := .negated
    }
    -- 财产350万＋支出150万－合法收入100万－说明来源100万 = 300万（300,000,000分）：入罪并追缴300万；多说明1分即出罪（追缴0）
    art395UnexplainedEvaluation.expected (mkFacts 350_000_000 150_000_000 100_000_000 100_000_001) =
      (.negated, none, 0, .negated) ∧
    art395UnexplainedEvaluation.expected (mkFacts 350_000_000 150_000_000 100_000_000 100_000_000) =
      (.established, some .hugeUpToFiveYearsOrDetention, 300_000_000, .negated) ∧
    -- 999,999,999分 vs. 1,000,000,000分（1000万元）升档 ±1 分边界
    art395UnexplainedEvaluation.expected (mkFacts 1_099_999_999 0 100_000_000 0) =
      (.established, some .hugeUpToFiveYearsOrDetention, 999_999_999, .negated) ∧
    art395UnexplainedEvaluation.expected (mkFacts 1_100_000_000 0 100_000_000 0) =
      (.established, some .especiallyHugeFiveToTenYears, 1_000_000_000, .negated) := by
  decide

/-- 第395条第2款隐瞒境外存款入罪、从重处罚及《解释（二）》第6条第3款“主动交代＋配合转回境内”情节较轻门禁充要定理。 -/
theorem art395OverseasDeposit_iff (f : Art395OverseasFacts) :
    ((art395OverseasEvaluation.expected f).1 = .established ↔
      f.isStateFunctionary = .established ∧
      f.concealedUnreported = .established ∧
      300_000_000 ≤ f.depositRmbFen) ∧
    ((art395OverseasEvaluation.expected f).2.2.1 = .established ↔
      (art395OverseasEvaluation.expected f).1 = .established ∧
      (f.depositUsedForIllegalActivity = .established ∨
       f.previouslyDisciplinedForConcealingOverseasDeposit = .established)) ∧
    ((art395OverseasEvaluation.expected f).2.2.2 = .established ↔
      (art395OverseasEvaluation.expected f).1 = .established ∧
      f.voluntaryDisclosureBeforeProsecution = .established ∧
      f.activelyCooperatedRepatriatingOnshore = .established) := by
  unfold art395OverseasEvaluation
  dsimp only
  cases h300 : decide (300_000_000 ≤ f.depositRmbFen) <;>
    cases f.isStateFunctionary <;>
    cases f.concealedUnreported <;>
    cases f.depositUsedForIllegalActivity <;>
    cases f.previouslyDisciplinedForConcealingOverseasDeposit <;>
    cases f.voluntaryDisclosureBeforeProsecution <;>
    cases f.activelyCooperatedRepatriatingOnshore <;>
    simp_all [FactStatus.and, FactStatus.or]

/-- 《解释（二）》第6条隐瞒境外存款 300万元 ±1 分边界与“仅交代未转回／仅转回非追诉前主动交代”阻断从宽门禁定理。 -/
theorem art395OverseasDeposit_edges_and_repatriation_gate :
    let base (fen : Nat) (disclosed repatriated : FactStatus) : Art395OverseasFacts := {
      isStateFunctionary := .established
      concealedUnreported := .established
      depositRmbFen := fen
      depositUsedForIllegalActivity := .negated
      previouslyDisciplinedForConcealingOverseasDeposit := .negated
      voluntaryDisclosureBeforeProsecution := disclosed
      activelyCooperatedRepatriatingOnshore := repatriated
    }
    art395OverseasEvaluation.expected (base 299_999_999 .established .established) =
      (.negated, false, .negated, .negated) ∧
    art395OverseasEvaluation.expected (base 300_000_000 .established .negated) =
      (.established, true, .negated, .negated) ∧
    art395OverseasEvaluation.expected (base 300_000_000 .negated .established) =
      (.established, true, .negated, .negated) ∧
    art395OverseasEvaluation.expected (base 300_000_000 .established .established) =
      (.established, true, .negated, .established) := by
  decide

/-! ## 五、第396条：私分国有资产与私分罚没财物双轨数额标准及《解释（二）》第18、19条五路定罪转化 -/

/-- 第396条第1款（及第2款援引）的两档直接责任人员法定刑。 -/
@[legal_model, legal_non_action] inductive Art396Tier where
  | relativelyLargeUpToThreeYears
  | hugeThreeToSevenYearsAndFine
  deriving DecidableEq, Repr

@[legal_model] def art396Tiers : LegalModel (List Art396Tier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "1"
        "国家机关、国有公司、企业、事业单位、人民团体，违反国家规定，以单位名义将国有资产集体私分给个人，数额较大的，对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处或者单处罚金；数额巨大的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "2"
        "司法机关、行政执法机关违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，依照前款的规定处罚。",
        .relatedProvision, "刑法第396条第2款司法机关、行政执法机关私分罚没财物依照第1款两档处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "私分国有资产罪与私分罚没财物罪均只处罚直接负责的主管人员和其他直接责任人员（不对国有单位判处罚金）：数额较大档处三年以下有期徒刑或拘役、并处或单处罚金，数额巨大档处三至七年有期徒刑、并处罚金。"
     scopeNote := "第一档允许单处罚金，第二档必须并处罚金且最高有期徒刑封顶于7年（84个月）。" },
   [.relativelyLargeUpToThreeYears, .hugeThreeToSevenYearsAndFine]⟩

@[legal_model] def art396TierTerms : LegalModel.EnumerationMapping art396Tiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役，并处或者单处罚金", [.relativelyLargeUpToThreeYears]),
      ("数额巨大的，处三年以上七年以下有期徒刑，并处罚金", [.hugeThreeToSevenYearsAndFine])] }

/-- 第396条两档直接责任人员自由刑整月数区间及是否允许单处罚金（`((下限月数, 上限月数), 允许单处罚金)`）。 -/
@[legal_model] def art396BoundsAndStandaloneFine :
    LegalModel (Art396Tier → (Nat × Nat) × Bool) :=
  ⟨{ source := art396Tiers.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、七年上下限含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "数额较大档为0至36个整月且允许单处罚金（true）；数额巨大档为36至84个整月且必须并处罚金、不许单处罚金（false）。"
     scopeNote := "两档均无单位罚金，亦无十年以上或无期徒刑档（区别于转化后的第383条贪污罪）。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .relativelyLargeUpToThreeYears => ((0, 36), true)
   | .hugeThreeToSevenYearsAndFine => ((36, 84), false)⟩

/-- 《解释（二）》第7条明列的十类减半适用追诉及升档标准的特定款物类别。 -/
@[legal_model, legal_non_action] inductive Art396SpecificFundCategory where
  | disasterRelief
  | emergencyRescue
  | floodControl
  | specialCare
  | targetedAssistance
  | resettlement
  | generalRelief
  | epidemicPrevention
  | socialDonations
  | socialInsuranceFunds
  deriving DecidableEq, Repr

@[legal_model] def art396SpecificFundCategories :
    LegalModel (List Art396SpecificFundCategory) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 7, "1"⟩,
        "私分国有资产，数额在二十万元以上不满二百万元的，或者私分救灾、抢险、防汛、优抚、帮扶、移民、救济、防疫、社会捐助、社会保险基金等特定款物，数额在十万元以上不满二十万元的，应当认定为刑法第三百九十六条第一款规定的“数额较大”；数额在二百万元以上的，或者私分上述特定款物，数额在一百万元以上不满二百万元的，应当认定为刑法第三百九十六条第一款规定的“数额巨大”。"⟩
     methods := [.literal, .systematic]
     conclusion := "《解释（二）》第7条将私分特定款物的明列范围确定为救灾、抢险、防汛、优抚、帮扶、移民、救济、防疫、社会捐助、社会保险基金十类，其‘数额较大’与‘数额巨大’起点均较一般国有资产减半（10万元／100万元）。"
     scopeNote := "明确将‘社会保险基金’与‘防疫’‘帮扶’写入特定款物减半保护序列。" },
   [.disasterRelief,
    .emergencyRescue,
    .floodControl,
    .specialCare,
    .targetedAssistance,
    .resettlement,
    .generalRelief,
    .epidemicPrevention,
    .socialDonations,
    .socialInsuranceFunds]⟩

@[legal_model] def art396SpecificFundCategoryTerms :
    LegalModel.EnumerationMapping art396SpecificFundCategories :=
  { entries := [
      ("救灾", [.disasterRelief]),
      ("抢险", [.emergencyRescue]),
      ("防汛", [.floodControl]),
      ("优抚", [.specialCare]),
      ("帮扶", [.targetedAssistance]),
      ("移民", [.resettlement]),
      ("救济", [.generalRelief]),
      ("防疫", [.epidemicPrevention]),
      ("社会捐助", [.socialDonations]),
      ("社会保险基金", [.socialInsuranceFunds])] }

/-- 《解释（二）》第7条双轨数额档位映射（`isSpecificFund = true` 表示涉十类特定款物之一）：
- 一般国有资产／罚没财物（`false`）：`20_000_000 ≤ fen < 200_000_000` 为数额较大，`200_000_000 ≤ fen` 为数额巨大；
- 十类特定款物（`true`）：`10_000_000 ≤ fen < 100_000_000` 为数额较大，`100_000_000 ≤ fen` 为数额巨大。 -/
@[legal_model] def art396AmountTier : LegalModel (Bool → Nat → Option Art396Tier) :=
  ⟨{ source := art396SpecificFundCategories.reading.source
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨art396Tiers.reading.source, .relatedProvision, "刑法第396条第1款数额较大、数额巨大两档主法依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "一般国有资产按20万元（20,000,000分）、200万元（200,000,000分）分档；十类特定款物减半按10万元（10,000,000分）、100万元（100,000,000分）分档。"
     scopeNote := "依刑法第396条第2款‘依照前款的规定处罚’，司法机关、行政执法机关集体私分罚没财物同样适用上述数额阶梯。"
     assumptions := ["金额以人民币整数分核计。"] },
   fun isSpecificFund amountFen =>
     if 200_000_000 ≤ amountFen || (100_000_000 ≤ amountFen && isSpecificFund) then
       some .hugeThreeToSevenYearsAndFine
     else if 20_000_000 ≤ amountFen || (10_000_000 ≤ amountFen && isSpecificFund) then
       some .relativelyLargeUpToThreeYears
     else
       none⟩

/-- 以单位名义集体私分案件中的三类涉案财物来源（国有资产 vs. 应当上缴国家的罚没财物 vs. 单位非法收受的他人财物）。 -/
@[legal_model, legal_non_action] inductive CollectiveDivisionAssetOrigin where
  | stateAssets
  | forfeitedPropertyOwedToState
  | unitIllegallyAcceptedProperty
  deriving DecidableEq, Repr

@[legal_model] def collectiveDivisionAssetOrigins :
    LegalModel (List CollectiveDivisionAssetOrigin) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 18, "1"⟩,
        "私分国有资产虽经集体研究，但私分范围仅限于单位领导和管理层人员，且对单位其他人员隐瞒实情的，以贪污罪定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 18, "2"⟩,
        "单位非法收受财物后，以单位名义集体私分给个人，依照刑法第三百八十七条的规定，以单位受贿罪定罪从重处罚，集体私分行为作为量刑情节考虑。"⟩,
        .authoritativeInterpretation, "第18条第2款单位非法收受财物后集体私分。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 19, "1"⟩,
        "司法机关、行政执法机关以外的单位违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，对直接负责的主管人员和其他直接责任人员以滥用职权罪定罪处罚，但具有本解释第十八条第一款规定的情形的，以贪污罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第19条应当上缴国家的罚没财物集体私分。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以单位名义集体私分案件按财物性质严格区分为本单位国有资产、应当上缴国家的罚没财物、单位非法收受的外部贿赂财物三类来源。"
     scopeNote := "财物来源直接决定案件进入第396条第1款、第396条第2款／滥用职权罪抑或第387条单位受贿罪。" },
   [.stateAssets, .forfeitedPropertyOwedToState, .unitIllegallyAcceptedProperty]⟩

@[legal_model] def collectiveDivisionAssetOriginTerms :
    LegalModel.EnumerationMapping collectiveDivisionAssetOrigins :=
  { entries := [
      ("国有资产", [.stateAssets]),
      ("应当上缴国家的罚没财物", [.forfeitedPropertyOwedToState]),
      ("单位非法收受财物", [.unitIllegallyAcceptedProperty])] }

/-- 私分罚没财物时《刑法》第396条第2款与《解释（二）》第19条严格区分的两类单位职权属性。 -/
@[legal_model, legal_non_action] inductive ForfeitedDivisionUnitType where
  | judicialOrAdminEnforcementOrgan
  | nonJudicialNonAdminEnforcementUnit
  deriving DecidableEq, Repr

@[legal_model] def forfeitedDivisionUnitTypes : LegalModel (List ForfeitedDivisionUnitType) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 19, "1"⟩,
        "司法机关、行政执法机关以外的单位违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，对直接负责的主管人员和其他直接责任人员以滥用职权罪定罪处罚，但具有本解释第十八条第一款规定的情形的，以贪污罪定罪处罚。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "2"
        "司法机关、行政执法机关违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，依照前款的规定处罚。",
        .relatedProvision, "刑法第396条第2款私分罚没财物罪特殊主体限于司法机关、行政执法机关。"⟩]
     methods := [.literal, .systematic]
     conclusion := "私分罚没财物案件按主体是否为司法机关、行政执法机关二元分流：适格司法／行政执法机关适用第396条第2款，司法机关、行政执法机关以外的单位适用《解释（二）》第19条（滥用职权罪或贪污罪）。"
     scopeNote := "体现刑法第396条第2款真正身份犯边界，不得对非司法、非行政执法单位类推适用私分罚没财物罪。" },
   [.judicialOrAdminEnforcementOrgan, .nonJudicialNonAdminEnforcementUnit]⟩

@[legal_model] def forfeitedDivisionUnitTypeTerms :
    LegalModel.EnumerationMapping forfeitedDivisionUnitTypes :=
  { entries := [
      ("司法机关、行政执法机关", [.judicialOrAdminEnforcementOrgan]),
      ("司法机关、行政执法机关以外的单位", [.nonJudicialNonAdminEnforcementUnit])] }

/-- 第396条结合《解释（二）》第7条、第18条第1款、第18条第2款、第19条确立的五路定罪分流枚举。 -/
@[legal_model, legal_non_action] inductive CollectiveDivisionChargeRoute where
  | art396Para1StateAssetDivision
  | art396Para2ForfeitedPropertyDivision
  | art397AbuseOfPower
  | art382_383Graft
  | art387AggravatedUnitPassiveBribery
  deriving DecidableEq, Repr

@[legal_model] def collectiveDivisionChargeRoutes :
    LegalModel (List CollectiveDivisionChargeRoute) :=
  ⟨{ source := collectiveDivisionAssetOrigins.reading.source
     supporting := [
       ⟨art396SpecificFundCategories.reading.source, .authoritativeInterpretation,
        "《解释（二）》第7条私分国有资产适用刑法第396条第1款。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 18, "2"⟩,
        "单位非法收受财物后，以单位名义集体私分给个人，依照刑法第三百八十七条的规定，以单位受贿罪定罪从重处罚，集体私分行为作为量刑情节考虑。"⟩,
        .authoritativeInterpretation, "第18条第2款以单位受贿罪定罪从重处罚路由。"⟩,
       ⟨forfeitedDivisionUnitTypes.reading.source, .authoritativeInterpretation,
        "第19条非司法／非行政执法单位私分罚没财物定滥用职权罪或转贪污罪，对比司法／行政执法机关私分罚没财物。"⟩,
       ⟨art396Tiers.reading.source, .relatedProvision, "刑法第396条第1款私分国有资产罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "2"
        "司法机关、行政执法机关违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，依照前款的规定处罚。",
        .relatedProvision, "刑法第396条第2款司法机关、行政执法机关私分罚没财物罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "1"
        "国家工作人员利用职务上的便利，侵吞、窃取、骗取或者以其他手段非法占有公共财物的，是贪污罪。",
        .relatedProvision, "刑法第382条第1款贪污罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 397 "1"
        "国家机关工作人员滥用职权或者玩忽职守，致使公共财产、国家和人民利益遭受重大损失的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上七年以下有期徒刑。本法另有规定的，依照规定。",
        .relatedProvision, "刑法第397条第1款滥用职权罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以单位名义集体私分涉公财物案件依财物来源、单位职权性质及是否仅限领导管理层且对其他人员隐瞒实情，精确分流至私分国有资产罪、私分罚没财物罪、滥用职权罪、贪污罪、单位受贿罪（从重）五条规范路径。"
     scopeNote := "虽经集体研究但仅限领导和管理层私分且对单位其他人员隐瞒实情的，排除单位集体私分减责属性，直转贪污罪。" },
   [.art396Para1StateAssetDivision,
    .art396Para2ForfeitedPropertyDivision,
    .art397AbuseOfPower,
    .art382_383Graft,
    .art387AggravatedUnitPassiveBribery]⟩

@[legal_model] def collectiveDivisionChargeRouteTerms :
    LegalModel.EnumerationMapping collectiveDivisionChargeRoutes :=
  { entries := [
      ("私分国有资产", [.art396Para1StateAssetDivision]),
      ("司法机关、行政执法机关", [.art396Para2ForfeitedPropertyDivision]),
      ("以滥用职权罪定罪处罚", [.art397AbuseOfPower]),
      ("以贪污罪定罪处罚", [.art382_383Graft]),
      ("以单位受贿罪定罪从重处罚", [.art387AggravatedUnitPassiveBribery])] }

/-- 转入第382、383条贪污罪后的《法释〔2016〕9号》第1至3条三档法定刑幅度（供对比第396条7年上限与贪污罪无期／死刑上限）。 -/
@[legal_model, legal_non_action] inductive Art383GraftTier where
  | relativelyLargeUpToThreeYearsAndFine
  | hugeThreeToTenYearsAndFineOrConfiscation
  | especiallyHugeTenUpLifeOrDeath
  deriving DecidableEq, Repr

@[legal_model] def art383GraftTiers : LegalModel (List Art383GraftTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 3, "1"⟩,
        "贪污或者受贿数额在三百万元以上的，应当认定为刑法第三百八十三条第一款规定的“数额特别巨大”，依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 1, "1"⟩,
        "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩,
        .authoritativeInterpretation, "贪污罪数额较大档（3万元以上不满20万元，三年以下并处罚金）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 2, "1"⟩,
        "贪污或者受贿数额在二十万元以上不满三百万元的，应当认定为刑法第三百八十三条第一款规定的“数额巨大”，依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产。"⟩,
        .authoritativeInterpretation, "贪污罪数额巨大档（20万元以上不满300万元，三至十年并处罚金或没收财产）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 382 "1"
        "国家工作人员利用职务上的便利，侵吞、窃取、骗取或者以其他手段非法占有公共财物的，是贪污罪。",
        .relatedProvision, "贪污罪主法定义。"⟩]
     methods := [.literal, .systematic]
     conclusion := "转定贪污罪后按3万元、20万元、300万元分设三年以下、三至十年、十年以上或无期徒刑直至死刑三档法定刑。"
     scopeNote := "供《解释（二）》第18条第1款与第19条但书领导层隐瞒私分转致贪污罪后的量刑重度对比核验。" },
   [.relativelyLargeUpToThreeYearsAndFine,
    .hugeThreeToTenYearsAndFineOrConfiscation,
    .especiallyHugeTenUpLifeOrDeath]⟩

@[legal_model] def art383GraftTierTerms : LegalModel.EnumerationMapping art383GraftTiers :=
  { entries := [
      ("依法判处三年以下有期徒刑或者拘役，并处罚金", [.relativelyLargeUpToThreeYearsAndFine]),
      ("依法判处三年以上十年以下有期徒刑，并处罚金或者没收财产", [.hugeThreeToTenYearsAndFineOrConfiscation]),
      ("依法判处十年以上有期徒刑、无期徒刑或者死刑，并处罚金或者没收财产", [.especiallyHugeTenUpLifeOrDeath])] }

/-- 第383条贪污罪三档有期徒刑整月数上下限及是否可达无期徒刑／死刑（`((下限月数, 单罪有期徒刑上限月数), 可达无期或死刑)`）。 -/
@[legal_model] def art383GraftBoundsAndLifeDeath :
    LegalModel (Art383GraftTier → (Nat × Nat) × Bool) :=
  ⟨{ source := art383GraftTiers.reading.source
     supporting := art383GraftTiers.reading.supporting ++ [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、十年分界含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "贪污罪第一档为0至36个月（无无期／死刑），第二档为36至120个月（已高于第396条84个月上限），第三档有期徒刑为120至180个月且可判处无期徒刑或者死刑。"
     scopeNote := "死刑仅适用于刑法第383条第1款第3项‘数额特别巨大，并使国家和人民利益遭受特别重大损失’的情形。"
     assumptions := ["1年=12个月；单罪有期徒刑上限按刑法第45条15年（180个月）计。"] },
   fun
   | .relativelyLargeUpToThreeYearsAndFine => ((0, 36), false)
   | .hugeThreeToTenYearsAndFineOrConfiscation => ((36, 120), false)
   | .especiallyHugeTenUpLifeOrDeath => ((120, 180), true)⟩

/-- 第396条与《解释（二）》第7、18、19条综合集体私分案件事实记录。 -/
@[legal_model] structure CollectiveDivisionFacts where
  isEligiblePublicUnit : FactStatus
  violatedStateRegulationsInUnitName : FactStatus
  assetOrigin : CollectiveDivisionAssetOrigin
  forfeitedUnitType : ForfeitedDivisionUnitType
  specificFund : Option Art396SpecificFundCategory
  passedCollectiveStudy : FactStatus
  restrictedToLeadershipAndManagement : FactStatus
  concealedFromOtherStaff : FactStatus
  amountFen : Nat

/-- 第396条与《解释（二）》第7、18、19条综合评估结果。 -/
@[legal_model] structure CollectiveDivisionOutcome where
  routeStatus : FactStatus
  chargeRoute : Option CollectiveDivisionChargeRoute
  art396Tier : Option Art396Tier
  convertedGraftTier : Option Art383GraftTier
  allowsLifeOrDeath : Bool
  deriving DecidableEq, Repr

/-- 第396条结合《解释（二）》第7条、第18条第1款、第18条第2款、第19条的五路定罪转化与刑档评估模型：
1. `assetOrigin = .unitIllegallyAcceptedProperty`（单位非法收受财物后以单位名义集体私分）：依《解释（二）》第18条第2款直归 `.art387AggravatedUnitPassiveBribery`（以单位受贿罪定罪从重处罚，不走第396条）；
2. `assetOrigin = .stateAssets`（私分国有资产）：
   - 若 `restrictedToLeadershipAndManagement ∧ concealedFromOtherStaff` 成立（即便 `passedCollectiveStudy = .established` 虽经集体研究），依《解释（二）》第18条第1款转化为 `.art382_383Graft`（贪污罪，3万／20万／300万三档，300万以上解锁无期／死刑）；
   - 若两条件任一被否定，归 `.art396Para1StateAssetDivision`（私分国有资产罪，按第7条一般20万／200万、十类特定款物10万／100万核定两档，最高84个月）；
3. `assetOrigin = .forfeitedPropertyOwedToState`（私分应当上缴国家的罚没财物）：
   - 若主体为 `judicialOrAdminEnforcementOrgan`（司法机关、行政执法机关）：领导层隐瞒私分同样按第18条第1款实质贪污转化，公开集体私分归第396条第2款 `.art396Para2ForfeitedPropertyDivision` 并按第396条第1款两档处罚；
   - 若主体为 `nonJudicialNonAdminEnforcementUnit`（司法机关、行政执法机关以外的单位）：依《解释（二）》第19条，具第18条第1款领导层隐瞒私分情形的转化为 `.art382_383Graft`（贪污罪），否则归 `.art397AbuseOfPower`（滥用职权罪）。 -/
@[legal_model] def collectiveDivisionRoutingAndSentencing :
    LegalModel (CollectiveDivisionFacts → CollectiveDivisionOutcome) :=
  ⟨{ source := forfeitedDivisionUnitTypes.reading.source
     supporting := [
       ⟨collectiveDivisionAssetOrigins.reading.source, .authoritativeInterpretation,
        "《解释（二）》第18条第1款虽经集体研究但仅限单位领导和管理层且对其他人员隐瞒实情的定贪污罪。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 18, "2"⟩,
        "单位非法收受财物后，以单位名义集体私分给个人，依照刑法第三百八十七条的规定，以单位受贿罪定罪从重处罚，集体私分行为作为量刑情节考虑。"⟩,
        .authoritativeInterpretation, "《解释（二）》第18条第2款单位非法收受财物后集体私分定单位受贿罪从重处罚。"⟩,
       ⟨art396SpecificFundCategories.reading.source, .authoritativeInterpretation,
        "《解释（二）》第7条一般国有资产20万／200万与十类特定款物10万／100万双轨标准。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 24, "1"⟩,
        "本解释自2026年5月1日起施行。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "《解释（二）》2026-05-01施行条款。"⟩,
       ⟨art383GraftTiers.reading.source, .authoritativeInterpretation,
        "转化贪污罪后的3万／20万／300万三档标准（300万以上最高无期或死刑）。"⟩,
       ⟨art396Tiers.reading.source, .relatedProvision, "刑法第396条第1款私分国有资产罪两档法定刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 396 "2"
        "司法机关、行政执法机关违反国家规定，将应当上缴国家的罚没财物，以单位名义集体私分给个人的，依照前款的规定处罚。",
        .relatedProvision, "刑法第396条第2款司法机关、行政执法机关私分罚没财物罪。"⟩]
     methods := [.literal, .systematic, .purposive]
     conclusion := "集体研究形式不阻断贪污转化：只要同时满足‘仅限领导和管理层’与‘对其他人员隐瞒实情’，国有资产私分及非司法／非执法单位罚没财物私分均直转贪污罪；公开集体私分则按财物来源与单位身份严格分归第396条第1款、第396条第2款、滥用职权罪或单位受贿罪从重。"
     scopeNote := "归入滥用职权罪或单位受贿罪从重时，具体入罪损失／受贿金额分别依刑法第397条追诉标准或本模块art387Evaluation核定，故本结构art396Tier与convertedGraftTier字段置none。"
     assumptions := ["金额以人民币整数分核计。"]
     externalFacts := ["单位适格身份及是否为司法／行政执法机关、涉案财物来源及是否属十类特定款物、私分范围是否仅限领导管理层、是否对其他员工隐瞒实情及私分金额。"] },
   fun f =>
     let baseCore := f.isEligiblePublicUnit.and f.violatedStateRegulationsInUnitName
     match baseCore with
     | .negated => ⟨.negated, none, none, none, false⟩
     | .undetermined => ⟨.undetermined, none, none, none, false⟩
     | .established =>
       match f.assetOrigin with
       | .unitIllegallyAcceptedProperty =>
         ⟨.established, some .art387AggravatedUnitPassiveBribery, none, none, false⟩
       | .stateAssets =>
         let secretLeadership :=
           f.restrictedToLeadershipAndManagement.and f.concealedFromOtherStaff
         match secretLeadership with
         | .undetermined => ⟨.undetermined, none, none, none, false⟩
         | .established =>
           if 300_000_000 ≤ f.amountFen then
             ⟨.established, some .art382_383Graft, none,
              some .especiallyHugeTenUpLifeOrDeath, true⟩
           else if 20_000_000 ≤ f.amountFen then
             ⟨.established, some .art382_383Graft, none,
              some .hugeThreeToTenYearsAndFineOrConfiscation, false⟩
           else if 3_000_000 ≤ f.amountFen then
             ⟨.established, some .art382_383Graft, none,
              some .relativelyLargeUpToThreeYearsAndFine, false⟩
           else
             ⟨.negated, none, none, none, false⟩
         | .negated =>
           match art396AmountTier.expected f.specificFund.isSome f.amountFen with
           | some t => ⟨.established, some .art396Para1StateAssetDivision, some t, none, false⟩
           | none => ⟨.negated, none, none, none, false⟩
       | .forfeitedPropertyOwedToState =>
         match f.forfeitedUnitType with
         | .judicialOrAdminEnforcementOrgan =>
           match art396AmountTier.expected f.specificFund.isSome f.amountFen with
           | some t =>
             ⟨.established, some .art396Para2ForfeitedPropertyDivision, some t, none, false⟩
           | none => ⟨.negated, none, none, none, false⟩
         | .nonJudicialNonAdminEnforcementUnit =>
           let secretLeadership :=
             f.restrictedToLeadershipAndManagement.and f.concealedFromOtherStaff
           match secretLeadership with
           | .undetermined => ⟨.undetermined, none, none, none, false⟩
           | .established =>
             if 300_000_000 ≤ f.amountFen then
               ⟨.established, some .art382_383Graft, none,
                some .especiallyHugeTenUpLifeOrDeath, true⟩
             else if 20_000_000 ≤ f.amountFen then
               ⟨.established, some .art382_383Graft, none,
                some .hugeThreeToTenYearsAndFineOrConfiscation, false⟩
             else if 3_000_000 ≤ f.amountFen then
               ⟨.established, some .art382_383Graft, none,
                some .relativelyLargeUpToThreeYearsAndFine, false⟩
             else
               ⟨.negated, none, none, none, false⟩
           | .negated =>
             ⟨.established, some .art397AbuseOfPower, none, none, false⟩⟩

/-- 第396条两档自由刑整月数上下限、单处罚金仅限第一档及 ±1 月边界核验定理。 -/
theorem art396MonthBounds_and_fine_modality_edges :
    art396BoundsAndStandaloneFine.expected .relativelyLargeUpToThreeYears = ((0, 36), true) ∧
    art396BoundsAndStandaloneFine.expected .hugeThreeToSevenYearsAndFine = ((36, 84), false) ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .relativelyLargeUpToThreeYears).1 0 = true ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .relativelyLargeUpToThreeYears).1 36 = true ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .relativelyLargeUpToThreeYears).1 37 = false ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .hugeThreeToSevenYearsAndFine).1 35 = false ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .hugeThreeToSevenYearsAndFine).1 36 = true ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .hugeThreeToSevenYearsAndFine).1 84 = true ∧
    withinMonthBounds.expected
      (art396BoundsAndStandaloneFine.expected .hugeThreeToSevenYearsAndFine).1 85 = false := by
  decide

/-- 《解释（二）》第7条一般国有资产（20万／200万）与十类特定款物（10万／100万）双轨数额标准充要刻画定理。 -/
theorem art396AmountTier_dual_track_iff (amountFen : Nat) :
    (art396AmountTier.expected false amountFen = some .relativelyLargeUpToThreeYears ↔
      20_000_000 ≤ amountFen ∧ amountFen < 200_000_000) ∧
    (art396AmountTier.expected false amountFen = some .hugeThreeToSevenYearsAndFine ↔
      200_000_000 ≤ amountFen) ∧
    (art396AmountTier.expected true amountFen = some .relativelyLargeUpToThreeYears ↔
      10_000_000 ≤ amountFen ∧ amountFen < 100_000_000) ∧
    (art396AmountTier.expected true amountFen = some .hugeThreeToSevenYearsAndFine ↔
      100_000_000 ≤ amountFen) := by
  unfold art396AmountTier
  dsimp only
  by_cases h200 : 200_000_000 ≤ amountFen
  · have h100 : 100_000_000 ≤ amountFen := by omega
    simp [h200, h100]
  · by_cases h100 : 100_000_000 ≤ amountFen
    · have h20 : 20_000_000 ≤ amountFen := by omega
      simp [h200, h100, h20]
      omega
    · by_cases h20 : 20_000_000 ≤ amountFen
      · have h10 : 10_000_000 ≤ amountFen := by omega
        simp [h200, h100, h20, h10]
        omega
      · by_cases h10 : 10_000_000 ≤ amountFen
        · simp [h200, h100, h20, h10]
          omega
        · simp [h200, h100, h20, h10]

/-- 《解释（二）》第7条全部十类特定款物减半保护（10万、100万）与一般国有资产（20万、200万）四个数额临界点 ±1 分边界定理。 -/
theorem art396_fen_boundaries_and_specific_fund_halving :
    -- 一般国有资产 20万／200万 ±1 分边界
    art396AmountTier.expected false 19_999_999 = none ∧
    art396AmountTier.expected false 20_000_000 = some .relativelyLargeUpToThreeYears ∧
    art396AmountTier.expected false 199_999_999 = some .relativelyLargeUpToThreeYears ∧
    art396AmountTier.expected false 200_000_000 = some .hugeThreeToSevenYearsAndFine ∧
    -- 特定款物 10万／100万 ±1 分边界，且15万元与120万元处与一般国有资产形成入罪及升档分叉
    art396AmountTier.expected true 9_999_999 = none ∧
    art396AmountTier.expected true 10_000_000 = some .relativelyLargeUpToThreeYears ∧
    art396AmountTier.expected true 99_999_999 = some .relativelyLargeUpToThreeYears ∧
    art396AmountTier.expected true 100_000_000 = some .hugeThreeToSevenYearsAndFine ∧
    (∀ c : Art396SpecificFundCategory,
      art396AmountTier.expected (some c).isSome 15_000_000 = some .relativelyLargeUpToThreeYears ∧
      art396AmountTier.expected false 15_000_000 = none ∧
      art396AmountTier.expected (some c).isSome 120_000_000 = some .hugeThreeToSevenYearsAndFine ∧
      art396AmountTier.expected false 120_000_000 = some .relativelyLargeUpToThreeYears) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro c
  cases c <;> decide

/-- 第396条结合《解释（二）》第18条、第19条五路定罪路由充要刻画定理。 -/
theorem collectiveDivisionChargeRouting_five_way_iff (f : CollectiveDivisionFacts) :
    ((collectiveDivisionRoutingAndSentencing.expected f).chargeRoute =
        some .art387AggravatedUnitPassiveBribery ↔
      f.isEligiblePublicUnit = .established ∧
      f.violatedStateRegulationsInUnitName = .established ∧
      f.assetOrigin = .unitIllegallyAcceptedProperty) ∧
    ((collectiveDivisionRoutingAndSentencing.expected f).chargeRoute =
        some .art396Para1StateAssetDivision ↔
      f.isEligiblePublicUnit = .established ∧
      f.violatedStateRegulationsInUnitName = .established ∧
      f.assetOrigin = .stateAssets ∧
      (f.restrictedToLeadershipAndManagement = .negated ∨
       f.concealedFromOtherStaff = .negated) ∧
      (art396AmountTier.expected f.specificFund.isSome f.amountFen).isSome = true) ∧
    ((collectiveDivisionRoutingAndSentencing.expected f).chargeRoute =
        some .art396Para2ForfeitedPropertyDivision ↔
      f.isEligiblePublicUnit = .established ∧
      f.violatedStateRegulationsInUnitName = .established ∧
      f.assetOrigin = .forfeitedPropertyOwedToState ∧
      f.forfeitedUnitType = .judicialOrAdminEnforcementOrgan ∧
      (art396AmountTier.expected f.specificFund.isSome f.amountFen).isSome = true) ∧
    ((collectiveDivisionRoutingAndSentencing.expected f).chargeRoute =
        some .art397AbuseOfPower ↔
      f.isEligiblePublicUnit = .established ∧
      f.violatedStateRegulationsInUnitName = .established ∧
      f.assetOrigin = .forfeitedPropertyOwedToState ∧
      f.forfeitedUnitType = .nonJudicialNonAdminEnforcementUnit ∧
      (f.restrictedToLeadershipAndManagement = .negated ∨
       f.concealedFromOtherStaff = .negated)) ∧
    ((collectiveDivisionRoutingAndSentencing.expected f).chargeRoute =
        some .art382_383Graft ↔
      f.isEligiblePublicUnit = .established ∧
      f.violatedStateRegulationsInUnitName = .established ∧
      (f.assetOrigin = .stateAssets ∨
       (f.assetOrigin = .forfeitedPropertyOwedToState ∧
        f.forfeitedUnitType = .nonJudicialNonAdminEnforcementUnit)) ∧
      f.restrictedToLeadershipAndManagement = .established ∧
      f.concealedFromOtherStaff = .established ∧
      3_000_000 ≤ f.amountFen) := by
  have hGraftBranch :
      (if 300_000_000 ≤ f.amountFen then
          (⟨.established, some .art382_383Graft, none,
            some .especiallyHugeTenUpLifeOrDeath, true⟩ : CollectiveDivisionOutcome)
        else if 20_000_000 ≤ f.amountFen then
          ⟨.established, some .art382_383Graft, none,
           some .hugeThreeToTenYearsAndFineOrConfiscation, false⟩
        else if 3_000_000 ≤ f.amountFen then
          ⟨.established, some .art382_383Graft, none,
           some .relativelyLargeUpToThreeYearsAndFine, false⟩
        else
          ⟨.negated, none, none, none, false⟩).chargeRoute =
      (if 3_000_000 ≤ f.amountFen then some .art382_383Graft else none) := by
    by_cases h300 : 300_000_000 ≤ f.amountFen
    · have h3 : 3_000_000 ≤ f.amountFen := by omega
      simp [h300, h3]
    · by_cases h20 : 20_000_000 ≤ f.amountFen
      · have h3 : 3_000_000 ≤ f.amountFen := by omega
        simp [h300, h20, h3]
      · by_cases h3 : 3_000_000 ≤ f.amountFen
        · simp [h300, h20, h3]
        · simp [h300, h20, h3]
  unfold collectiveDivisionRoutingAndSentencing
  dsimp only
  cases f.isEligiblePublicUnit <;> cases f.violatedStateRegulationsInUnitName
  case established.established =>
    dsimp only [FactStatus.and]
    cases f.assetOrigin
    · cases f.restrictedToLeadershipAndManagement <;>
        cases f.concealedFromOtherStaff <;>
        dsimp only [FactStatus.and]
      · simp [hGraftBranch]
      all_goals
        cases art396AmountTier.expected f.specificFund.isSome f.amountFen <;> simp
    · cases f.forfeitedUnitType
      · cases art396AmountTier.expected f.specificFund.isSome f.amountFen <;> simp
      · cases f.restrictedToLeadershipAndManagement <;>
          cases f.concealedFromOtherStaff <;>
          dsimp only [FactStatus.and]
        · simp [hGraftBranch]
        all_goals simp
    · simp
  all_goals simp [FactStatus.and]

/-- 《解释（二）》第18条第1款与第19条“虽经集体研究，但仅限领导管理层且对其他人员隐瞒实情”直转贪污罪及上限跃升定理：
1. 即便 `passedCollectiveStudy = .established`（虽经集体研究），只要 `restrictedToLeadershipAndManagement = .established` **且** `concealedFromOtherStaff = .established`，无论是私分国有资产（第18条第1款）还是非司法／非执法单位私分罚没财物（第19条但书），均直接转化为第382、383条贪污罪：
   - 在 3 万元（`3_000_000` 分）即入贪污罪第一档（`2_999_999` 分不入罪，而公开私分一般国有资产在 3 万元不构成第396条犯罪）；
   - 在 20 万元（`20_000_000` 分）升入贪污罪 `36–120` 个月第二档（`19_999_999` 分仍处第一档）；
   - 在 300 万元（`300_000_000` 分）升入贪污罪第三档（`299_999_999` 分仍处第二档），突破第396条 84 个月上限而解锁十年以上有期徒刑、无期徒刑直至死刑（`allowsLifeOrDeath = true`）！
2. 反之，一旦不限于领导管理层或者未对其他员工隐瞒实情，私分国有资产留在第396条第1款（300 万元亦封顶于 `36–84` 个月，`allowsLifeOrDeath = false`），非司法／非执法单位私分罚没财物归入第397条滥用职权罪，司法／行政执法机关私分罚没财物归入第396条第2款。 -/
theorem art396_leadership_concealed_graft_conversion_irrespective_of_collective_study :
    let mkCase (origin : CollectiveDivisionAssetOrigin) (uType : ForfeitedDivisionUnitType)
        (study leadOnly concealed : FactStatus) (fen : Nat) : CollectiveDivisionFacts := {
      isEligiblePublicUnit := .established
      violatedStateRegulationsInUnitName := .established
      assetOrigin := origin
      forfeitedUnitType := uType
      specificFund := none
      passedCollectiveStudy := study
      restrictedToLeadershipAndManagement := leadOnly
      concealedFromOtherStaff := concealed
      amountFen := fen
    }
    -- 贪污罪三档法定刑界限核验
    art383GraftBoundsAndLifeDeath.expected .relativelyLargeUpToThreeYearsAndFine =
      ((0, 36), false) ∧
    art383GraftBoundsAndLifeDeath.expected .hugeThreeToTenYearsAndFineOrConfiscation =
      ((36, 120), false) ∧
    art383GraftBoundsAndLifeDeath.expected .especiallyHugeTenUpLifeOrDeath =
      ((120, 180), true) ∧
    -- 第18条第1款：虽经集体研究，领导层隐瞒私分国有资产在 3万／20万／300万 ±1 分边界直转贪污罪三档
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 2_999_999)).routeStatus = .negated ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 3_000_000)).convertedGraftTier =
      some .relativelyLargeUpToThreeYearsAndFine ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 19_999_999)).convertedGraftTier =
      some .relativelyLargeUpToThreeYearsAndFine ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 20_000_000)).convertedGraftTier =
      some .hugeThreeToTenYearsAndFineOrConfiscation ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 299_999_999)).convertedGraftTier =
      some .hugeThreeToTenYearsAndFineOrConfiscation ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .established 300_000_000)) =
      ⟨.established, some .art382_383Graft, none,
       some .especiallyHugeTenUpLifeOrDeath, true⟩ ∧
    -- 对比：同样300万元且经集体研究，只要未隐瞒或非仅限领导管理层，仍留第396条第1款（最高84个月，allowsLifeOrDeath = false）
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .established .negated 300_000_000)) =
      ⟨.established, some .art396Para1StateAssetDivision,
       some .hugeThreeToSevenYearsAndFine, none, false⟩ ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .stateAssets .nonJudicialNonAdminEnforcementUnit
        .established .negated .established 300_000_000)) =
      ⟨.established, some .art396Para1StateAssetDivision,
       some .hugeThreeToSevenYearsAndFine, none, false⟩ ∧
    -- 第19条非司法／非执法单位罚没财物：领导层隐瞒私分在 3万／20万／300万 ±1 分边界转贪污罪，公开私分定滥用职权罪，司法执法机关定第396条第2款
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 2_999_999)).routeStatus = .negated ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 3_000_000)).convertedGraftTier =
      some .relativelyLargeUpToThreeYearsAndFine ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 19_999_999)).convertedGraftTier =
      some .relativelyLargeUpToThreeYearsAndFine ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 20_000_000)).convertedGraftTier =
      some .hugeThreeToTenYearsAndFineOrConfiscation ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 299_999_999)).convertedGraftTier =
      some .hugeThreeToTenYearsAndFineOrConfiscation ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .established .established 300_000_000)) =
      ⟨.established, some .art382_383Graft, none,
       some .especiallyHugeTenUpLifeOrDeath, true⟩ ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .nonJudicialNonAdminEnforcementUnit
        .established .negated .negated 300_000_000)).chargeRoute =
      some .art397AbuseOfPower ∧
    (collectiveDivisionRoutingAndSentencing.expected
      (mkCase .forfeitedPropertyOwedToState .judicialOrAdminEnforcementOrgan
        .established .negated .negated 300_000_000)) =
      ⟨.established, some .art396Para2ForfeitedPropertyDivision,
       some .hugeThreeToSevenYearsAndFine, none, false⟩ := by
  decide

/-! ## 六、辅助函数未决分支、枚举词项覆盖、解释完整性与法源条号防漂移编译期回归 -/

-- 锁定 selectTwoTierBand 在未决与否定组合下的全部返回分支（阻断 match 分支折叠或 some→none 变异）。
example :
    selectTwoTierBand 1 2 .negated .established .established = (.negated, none) ∧
    selectTwoTierBand 1 2 .undetermined .established .established = (.undetermined, none) ∧
    selectTwoTierBand 1 2 .established .negated .negated = (.negated, none) ∧
    selectTwoTierBand 1 2 .established .undetermined .negated = (.undetermined, none) ∧
    selectTwoTierBand 1 2 .established .established .negated = (.established, some 1) ∧
    selectTwoTierBand 1 2 .established .established .established = (.established, some 2) ∧
    selectTwoTierBand 1 2 .established .established .undetermined = (.established, none) := by
  decide

-- 锁定第391条与第393条每项独立非计数加重情节均可单独触发减半入罪门槛。
example :
    let base391 : Art391Facts := {
      offenderKind := .individualOffender
      targetsPublicSectorUnits := .established
      givePropertyForImproperBenefit := .negated
      illegalKickbackOrFeeInEconomicDealings := .established
      targetUnitCount := 1
      illegalProceedsUsedForBribery := .negated
      keyFieldIllegalOrCriminalActivity := .negated
      seekPublicOfficeOrHonoraryTitle := .negated
      seekPositionOrRankPromotionAdjustment := .negated
      badImpactOrOtherSeriousConsequences := .negated
      bribeFen := 12_000_000
    }
    (art391Evaluation.expected { base391 with illegalProceedsUsedForBribery := .established }).1 = .established ∧
    (art391Evaluation.expected { base391 with keyFieldIllegalOrCriminalActivity := .established }).1 = .established ∧
    (art391Evaluation.expected { base391 with seekPublicOfficeOrHonoraryTitle := .established }).1 = .established ∧
    (art391Evaluation.expected { base391 with seekPositionOrRankPromotionAdjustment := .established }).1 = .established ∧
    (art391Evaluation.expected { base391 with badImpactOrOtherSeriousConsequences := .established }).1 = .established := by
  decide

example :
    let base393 : Art393Facts := {
      briberyConductToOfficial := .established
      collectiveUnitDecision := .established
      controllerOrSupervisorDecision := .negated
      illegalGainBelongsToUnit := .established
      illegalGainBelongsToIndividual := .negated
      personalAndUnitAssetsHighlyCommingled := .negated
      improperBenefitActuallyBelongsToIndividual := .negated
      bribedOfficialCount := 1
      illegalProceedsUsedForBribery := .negated
      keyFieldIllegalOrCriminalActivity := .negated
      bribeSupervisionEnforcementJudicialAffectingFairness := .negated
      badImpactOrOtherSeriousConsequences := .negated
      bribeFen := 12_000_000
    }
    (art393FullEvaluation.expected { base393 with illegalProceedsUsedForBribery := .established }).conviction = .established ∧
    (art393FullEvaluation.expected { base393 with keyFieldIllegalOrCriminalActivity := .established }).conviction = .established ∧
    (art393FullEvaluation.expected
      { base393 with bribeSupervisionEnforcementJudicialAffectingFairness := .established }).conviction = .established ∧
    (art393FullEvaluation.expected { base393 with badImpactOrOtherSeriousConsequences := .established }).conviction = .established := by
  decide

-- 锁定全部 LegalModel 主法源与支持法源的条号及款项定位，防止任何条号字面量漂移。
example :
    ([withinMonthBounds.reading.source] ++ withinMonthBounds.supporting ++
     [publicSectorUnitKinds.reading.source] ++ publicSectorUnitKinds.supporting ++
     [art387ConductChannels.reading.source] ++ art387ConductChannels.supporting ++
     [art387Tiers.reading.source] ++ art387Tiers.supporting ++
     [art387MonthBounds.reading.source] ++ art387MonthBounds.supporting ++
     [art387AggravatingPlots.reading.source] ++ art387AggravatingPlots.supporting ++
     [art387Evaluation.reading.source] ++ art387Evaluation.supporting ++
     [art391OffenderKinds.reading.source] ++ art391OffenderKinds.supporting ++
     [art391ConductChannels.reading.source] ++ art391ConductChannels.supporting ++
     [art391Tiers.reading.source] ++ art391Tiers.supporting ++
     [art391MonthBounds.reading.source] ++ art391MonthBounds.supporting ++
     [art391AggravatingPlots.reading.source] ++ art391AggravatingPlots.supporting ++
     [art391Evaluation.reading.source] ++ art391Evaluation.supporting ++
     [art393ConductChannels.reading.source] ++ art393ConductChannels.supporting ++
     [art393Tiers.reading.source] ++ art393Tiers.supporting ++
     [art393MonthBounds.reading.source] ++ art393MonthBounds.supporting ++
     [art393UnitDecisionModes.reading.source] ++ art393UnitDecisionModes.supporting ++
     [art393BriberyChargeRoutes.reading.source] ++ art393BriberyChargeRoutes.supporting ++
     [art393AggravatingPlots.reading.source] ++ art393AggravatingPlots.supporting ++
     [art390PersonalBriberyTiers.reading.source] ++ art390PersonalBriberyTiers.supporting ++
     [art390FixedTermBoundsAndLife.reading.source] ++ art390FixedTermBoundsAndLife.supporting ++
     [art393ChargeRouting.reading.source] ++ art393ChargeRouting.supporting ++
     [art393FullEvaluation.reading.source] ++ art393FullEvaluation.supporting ++
     [art395UnexplainedTiers.reading.source] ++ art395UnexplainedTiers.supporting ++
     [art395UnexplainedMonthBounds.reading.source] ++ art395UnexplainedMonthBounds.supporting ++
     [art395HeavyPunishmentFactors.reading.source] ++ art395HeavyPunishmentFactors.supporting ++
     [art395UnexplainedEvaluation.reading.source] ++ art395UnexplainedEvaluation.supporting ++
     [art395OverseasDispositions.reading.source] ++ art395OverseasDispositions.supporting ++
     [art395OverseasMonthBounds.reading.source] ++ art395OverseasMonthBounds.supporting ++
     [art395OverseasHeavyFactors.reading.source] ++ art395OverseasHeavyFactors.supporting ++
     [art395OverseasEvaluation.reading.source] ++ art395OverseasEvaluation.supporting ++
     [art396Tiers.reading.source] ++ art396Tiers.supporting ++
     [art396BoundsAndStandaloneFine.reading.source] ++ art396BoundsAndStandaloneFine.supporting ++
     [art396SpecificFundCategories.reading.source] ++ art396SpecificFundCategories.supporting ++
     [art396AmountTier.reading.source] ++ art396AmountTier.supporting ++
     [collectiveDivisionAssetOrigins.reading.source] ++ collectiveDivisionAssetOrigins.supporting ++
     [forfeitedDivisionUnitTypes.reading.source] ++ forfeitedDivisionUnitTypes.supporting ++
     [collectiveDivisionChargeRoutes.reading.source] ++ collectiveDivisionChargeRoutes.supporting ++
     [art383GraftTiers.reading.source] ++ art383GraftTiers.supporting ++
     [art383GraftBoundsAndLifeDeath.reading.source] ++ art383GraftBoundsAndLifeDeath.supporting ++
     [collectiveDivisionRoutingAndSentencing.reading.source] ++
       collectiveDivisionRoutingAndSentencing.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(99, "1"),
     (387, "1"), (391, "1"), (396, "1"),
     (387, "2"), (387, "1"),
     (387, "1"),
     (387, "1"), (99, "1"),
     (1, "1"), (1, "1.1"), (1, "1.2"), (1, "1.3"), (1, "1.4"), (1, "1.5"),
     (1, "2"), (1, "1"), (18, "2"), (24, "1"), (387, "1"), (387, "2"),
     (2, "1"), (391, "2"),
     (391, "1"),
     (391, "1"),
     (391, "1"), (99, "1"),
     (2, "1"), (2, "1.1"), (2, "1.2"), (2, "1.3"), (2, "1.4"), (2, "1.5"), (2, "1.6"),
     (2, "2"), (2, "1"), (24, "1"), (391, "1"), (391, "2"),
     (393, "1"),
     (393, "1"),
     (393, "1"), (99, "1"),
     (16, "1"), (16, "1.1"), (16, "1.2"),
     (16, "2"), (16, "1"), (393, "1"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5"),
     (390, "1"), (389, "1"),
     (390, "1"), (99, "1"),
     (16, "2"), (16, "1"), (393, "1"), (389, "1"),
     (4, "2"), (4, "1"), (16, "2"), (24, "1"), (7, "1"), (8, "1.1"), (9, "1.1"), (393, "1"), (390, "1"),
     (395, "1"),
     (395, "1"), (99, "1"),
     (5, "2"), (5, "2.1"), (5, "2.2"),
     (5, "1"), (5, "2"), (24, "1"), (395, "1"),
     (395, "2"),
     (395, "2"), (99, "1"),
     (6, "2"), (6, "2.1"), (6, "2.2"),
     (6, "1"), (6, "2"), (6, "3"), (24, "1"), (395, "2"),
     (396, "1"), (396, "2"),
     (396, "1"), (99, "1"),
     (7, "1"),
     (7, "1"), (24, "1"), (396, "1"),
     (18, "1"), (18, "2"), (19, "1"),
     (19, "1"), (396, "2"),
     (18, "1"), (7, "1"), (18, "2"), (19, "1"), (396, "1"), (396, "2"), (382, "1"), (397, "1"),
     (3, "1"), (1, "1"), (2, "1"), (382, "1"),
     (3, "1"), (1, "1"), (2, "1"), (382, "1"), (99, "1"),
     (19, "1"), (18, "1"), (18, "2"), (7, "1"), (24, "1"), (3, "1"), (396, "1"), (396, "2")] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.UnitBriberyAndAssetCrimes
