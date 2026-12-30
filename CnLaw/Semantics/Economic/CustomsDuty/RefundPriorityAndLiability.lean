import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
 # 《中华人民共和国关税法》第52—65条 · 关税退还、税收优先权、征管协力与法律责任
2024-04-26 第十四届全国人民代表大会常务委员会第九次会议通过，2024-12-01 施行，共72条；
《中华人民共和国进出口关税条例》同时废止。本专题版别键 2024-04-26，施行日 2024-12-01。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S066（i_101—i_123 对应 s_52—s_65）
及 corpus/national/cn_05_066/articles 逐条双向核对；本区间自 2024 年制定以来无修正、无条号位移。

本模块落入既有权威目录 CnLaw/Semantics/Economic/CustomsDuty，覆盖第五章后段第52—65条
的关税退还申请与三项程序义务、退还加算利息、反规避措施裁量授权、报关企业两种名义下的
连带责任、监管货物损毁灭失的纳税责任、合并分立与终止经营的报告清偿及连带责任、税款优先于
无担保债权与抵押权质权及罚款没收的三层顺位、缴库与退库、人民币计算与计征汇率、信息查询权
与协助义务及用途限制、未报告行为的警告罚款、妨碍追征与扣缴义务人罚则、以及第65条处罚转致。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范与用途限制作恒等映射不以 .not 倒置，授权、批准、认定、证明、
期间时点与除外事实作必要条失败关闭，开放列举与兜底由外部事实核定，范围外保持未定。
「自缴纳税款之日起一年内」「三个月」按公历月年计期由外部依 CnLaw.Kernel.TimePeriod 语义核定，
「三十日」为法条原文直写的固定日数期间由外部核定起算日与端点，均不硬编码 90/180/365 天近似；
「三万元以下」「百分之五十以上五倍以下」「百分之五十以上三倍以下」为金额分与正分母有理数
区间由外部核定，本模块不硬编码金额、比例或汇率数值；日期不裸用 Nat。
第66条复议前置、第67—71条处分刑责与转致附则、第72条施行日与废止条例不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.CustomsDuty.RefundPriorityAndLiability
open CnLaw CnLaw.Organization

/-- 有下列情形之一的，纳税人自缴纳税款之日起一年内，可以向海关申请退还关税。 -/
@[legal_model] def art52RefundPermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 52) "1"
       "有下列情形之一的，纳税人自缴纳税款之日起一年内，可以向海关申请退还关税："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，纳税人自缴纳税款之日起一年内，可以向海关申请退还关税。"
     scopeNote := "「可以」为裁量授权恒等映射不倒置，不推导必须申请的羁束义务；三类法定情形择一 or 主导由外部核定，镜像仅存引导句记录、三项列举入本条上游抽取事实，不收窄为封闭必选合取；「自缴纳税款之日起一年内」为公历年计期的必要条失败关闭，必要条未获确证（未定或明确否定）时返回未定，不编码为准予亦不编码为禁止；不硬编码 365 天等天数近似。"
     externalFacts := ["是否自缴纳税款之日起一年内", "是否属第52条第一款三项情形之一（已征进口关税货物原状复运出境、已征出口关税货物原状复运进境并已重新缴纳国内环节税、已征出口关税货物申报退关）", "纳税人是否向海关申请退还关税"] },
   fun withinOneYearFromPayment oneOfThreeCircumstances refundApplication => if (withinOneYearFromPayment).and (oneOfThreeCircumstances) = .established then refundApplication else .undetermined⟩

/-- 申请退还关税应当以书面形式提出，并提供原缴款凭证及相关资料。 -/
@[legal_model] def art52WrittenApplicationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 52) "2"
       "申请退还关税应当以书面形式提出，并提供原缴款凭证及相关资料。"
     methods := [.literal, .systematic]
     conclusion := "申请退还关税应当以书面形式提出，并提供原缴款凭证及相关资料。"
     scopeNote := "「应当」为羁束义务，书面形式与提供原缴款凭证及相关资料两项合取失败关闭（negated 主导）；以「申请退还关税」为必要条失败关闭，未提出申请时范围外保持未定，不编码义务亦不编码豁免；与第1款裁量授权按规范类型分列，义务不推导为申请权存在。"
     externalFacts := ["是否提出退还关税申请", "是否以书面形式提出", "是否提供原缴款凭证及相关资料"] },
   fun refundApplicationFiled writtenForm originalReceiptAndMaterials => if refundApplicationFiled = .established then (writtenForm).and (originalReceiptAndMaterials) else .undetermined⟩

/-- 海关应当自受理申请之日起三十日内查实并通知纳税人办理退还手续。 -/
@[legal_model] def art52CustomsVerificationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 52) "2"
       "海关应当自受理申请之日起三十日内查实并通知纳税人办理退还手续。"
     methods := [.literal, .systematic]
     conclusion := "海关应当自受理申请之日起三十日内查实并通知纳税人办理退还手续。"
     scopeNote := "「应当」为羁束义务，查实与通知两动作合取失败关闭（negated 主导）；以「受理申请」为必要条失败关闭，受理未核实时保持未定；「三十日」为法条原文直写的固定日数期间、由外部核定起算日与端点，不硬编码公历月年天数近似；与纳税人办理退还手续义务按主体相对性分列。"
     externalFacts := ["海关是否受理退还关税申请", "是否自受理申请之日起三十日内查实", "是否通知纳税人办理退还手续"] },
   fun applicationAccepted verifiedWithinThirtyDays taxpayerNotified => if applicationAccepted = .established then (verifiedWithinThirtyDays).and (taxpayerNotified) else .undetermined⟩

/-- 纳税人应当自收到通知之日起三个月内办理退还手续。 -/
@[legal_model] def art52TaxpayerRefundProcedureDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 52) "2"
       "纳税人应当自收到通知之日起三个月内办理退还手续。"
     methods := [.literal, .systematic]
     conclusion := "纳税人应当自收到通知之日起三个月内办理退还手续。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；以「收到通知」为必要条失败关闭，未收到通知时范围外保持未定；「三个月」为法条原文按公历月计期，期间端点复用 CnLaw.Kernel.TimePeriod 语义由外部核定，严禁硬编码 90 天近似；与海关三十日查实义务按主体与起算锚点相对性分列。"
     externalFacts := ["纳税人是否收到海关通知", "是否自收到通知之日起三个月内办理退还手续"] },
   fun noticeReceived procedureWithinThreeMonths => if noticeReceived = .established then procedureWithinThreeMonths else .undetermined⟩

/-- 按照其他有关法律、行政法规规定应当退还关税的，海关应当依法予以退还。 -/
@[legal_model] def art52OtherLawRefundDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 52) "3"
       "按照其他有关法律、行政法规规定应当退还关税的，海关应当依法予以退还。"
     methods := [.literal, .systematic]
     conclusion := "按照其他有关法律、行政法规规定应当退还关税的，海关应当依法予以退还。"
     scopeNote := "跨法转致必要条失败关闭：其他有关法律、行政法规是否规定应当退还关税由外部核定，本模型不臆造他法条文内容；「应当依法予以退还」为羁束义务恒等映射不倒置，转致未获确证（未定或明确否定）时返回未定，不编码为退还亦不编码为拒绝；与第1款依本条三项情形的裁量申请按法源相对性分列。"
     externalFacts := ["其他有关法律、行政法规是否规定应当退还关税", "是否属海关依法退还关税的事项范围", "海关是否依法予以退还"] },
   fun otherLawRefundProvided customsRefundScope lawfulRefund => if (otherLawRefundProvided).and (customsRefundScope) = .established then lawfulRefund else .undetermined⟩

/-- 按照规定退还关税的，应当加算银行同期活期存款利息。 -/
@[legal_model] def art53InterestOnRefund : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 53) "1"
       "按照规定退还关税的，应当加算银行同期活期存款利息。"
     methods := [.literal, .systematic]
     conclusion := "按照规定退还关税的，应当加算银行同期活期存款利息。"
     scopeNote := "「应当加算」为羁束义务恒等映射不倒置；以「按照规定退还关税」为必要条失败关闭，退还事实未核实时保持未定；「银行同期活期存款利息」的利率、计息期间与金额由外部核定，本模块不硬编码利率、金额分或天数近似；与第52条退还申请程序按后果类型分列。"
     externalFacts := ["是否属于按照规定退还关税的情形", "是否加算银行同期活期存款利息"] },
   fun refundAccordingToRules interestAdded => if refundAccordingToRules = .established then interestAdded else .undetermined⟩

/-- 对规避本法第二章、第三章有关规定，不具有合理商业目的而减少应纳税额的行为，国家可以采取调整关税等反规避措施。 -/
@[legal_model] def art54AntiCircumventionPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 54) "1"
       "对规避本法第二章、第三章有关规定，不具有合理商业目的而减少应纳税额的行为，国家可以采取调整关税等反规避措施。"
     methods := [.literal, .systematic]
     conclusion := "对规避本法第二章、第三章有关规定，不具有合理商业目的而减少应纳税额的行为，国家可以采取调整关税等反规避措施。"
     scopeNote := "国家「可以」为裁量授权恒等映射不倒置，不推导必须采取反规避措施的羁束义务；规避第二、三章有关规定、不具有合理商业目的、减少应纳税额三项合取为必要条失败关闭（negated 主导），必要条未获确证时返回未定；「调整关税等反规避措施」为开放列举，措施种类与幅度由外部核定，不臆造清单或税率数值；「合理商业目的」开放概念由外部核定。"
     externalFacts := ["是否规避本法第二章、第三章有关规定", "是否不具有合理商业目的", "是否因此减少应纳税额", "国家是否采取调整关税等反规避措施"] },
   fun circumventChaptersTwoThree noReasonableCommercialPurpose reducedTaxPayable adjustTariffMeasures => if ((circumventChaptersTwoThree).and (noReasonableCommercialPurpose)).and (reducedTaxPayable) = .established then adjustTariffMeasures else .undetermined⟩

/-- 报关企业接受纳税人的委托，以纳税人的名义办理报关纳税手续，因报关企业违反规定造成海关少征、漏征税款的，报关企业对少征或者漏征的税款及其滞纳金与纳税人承担纳税的连带责任。 -/
@[legal_model] def art55TaxpayerNameJointLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 55) "1"
       "报关企业接受纳税人的委托，以纳税人的名义办理报关纳税手续，因报关企业违反规定造成海关少征、漏征税款的，报关企业对少征或者漏征的税款及其滞纳金与纳税人承担纳税的连带责任。"
     methods := [.literal, .systematic]
     conclusion := "报关企业接受纳税人的委托，以纳税人的名义办理报关纳税手续，因报关企业违反规定造成海关少征、漏征税款的，报关企业对少征或者漏征的税款及其滞纳金与纳税人承担纳税的连带责任。"
     scopeNote := "四要件合取为必要条失败关闭（negated 主导）：委托、以纳税人名义办理、报关企业违反规定、造成海关少征或漏征税款；连带责任后果作恒等映射不倒置，与第2款以报关企业名义办理的连带责任按名义与构成要件相对性分列，第2款不附加「违反规定造成少征漏征」要件；「少征或者漏征」择一由外部核定，「滞纳金」数额不硬编码。"
     externalFacts := ["报关企业是否接受纳税人的委托", "是否以纳税人的名义办理报关纳税手续", "报关企业是否违反规定", "是否造成海关少征或者漏征税款", "报关企业是否对少征或者漏征的税款及其滞纳金与纳税人承担纳税的连带责任"] },
   fun entrustedByTaxpayer inTaxpayerName brokerViolation shortLevyCaused jointLiabilityForShortLevy => if ((entrustedByTaxpayer).and (inTaxpayerName)).and ((brokerViolation).and (shortLevyCaused)) = .established then jointLiabilityForShortLevy else .undetermined⟩

/-- 报关企业接受纳税人的委托，以报关企业的名义办理报关纳税手续的，报关企业与纳税人承担纳税的连带责任。 -/
@[legal_model] def art55BrokerNameJointLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 55) "2"
       "报关企业接受纳税人的委托，以报关企业的名义办理报关纳税手续的，报关企业与纳税人承担纳税的连带责任。"
     methods := [.literal, .systematic]
     conclusion := "报关企业接受纳税人的委托，以报关企业的名义办理报关纳税手续的，报关企业与纳税人承担纳税的连带责任。"
     scopeNote := "以「接受委托」与「以报关企业名义办理」两项合取为必要条失败关闭（negated 主导），连带责任后果恒等映射不倒置；与第1款不同，本款不以「违反规定造成少征、漏征税款」为要件，两款构成要件按名义术语相对性分列，不得把第1款要件并入本款或反之；范围外保持未定。"
     externalFacts := ["报关企业是否接受纳税人的委托", "是否以报关企业的名义办理报关纳税手续", "报关企业是否与纳税人承担纳税的连带责任"] },
   fun entrustedByTaxpayer inBrokerName jointLiability => if (entrustedByTaxpayer).and (inBrokerName) = .established then jointLiability else .undetermined⟩

/-- 除不可抗力外，在保管海关监管货物期间，海关监管货物损毁或者灭失的，对海关监管货物负有保管义务的单位或者个人应当承担相应的纳税责任。 -/
@[legal_model] def art56CustodyLossTaxLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 56) "1"
       "除不可抗力外，在保管海关监管货物期间，海关监管货物损毁或者灭失的，对海关监管货物负有保管义务的单位或者个人应当承担相应的纳税责任。"
     methods := [.literal, .systematic]
     conclusion := "除不可抗力外，在保管海关监管货物期间，海关监管货物损毁或者灭失的，对海关监管货物负有保管义务的单位或者个人应当承担相应的纳税责任。"
     scopeNote := "「除不可抗力外」为除外必要条，以不可抗力事实取反作失败关闭门控（不可抗力未核实时不编码责任亦不编码免责）；「损毁或者灭失」择一 or 主导（established 主导），不收窄为封闭必选合取；保管期间、负有保管义务的单位或个人与「相应的纳税责任」范围由外部核定；与第55条报关企业连带责任按责任原因相对性分列。"
     externalFacts := ["是否属不可抗力", "是否在保管海关监管货物期间", "是否属对海关监管货物负有保管义务的单位或者个人", "海关监管货物是否损毁", "海关监管货物是否灭失", "是否承担相应的纳税责任"] },
   fun forceMajeure supervisionCustodyPeriod custodyObligor damage loss correspondingTaxLiability => if (((forceMajeure).not).and (supervisionCustodyPeriod)).and ((custodyObligor).and ((damage).or (loss))) = .established then correspondingTaxLiability else .undetermined⟩

/-- 未履行纳税义务的纳税人有合并、分立情形的，在合并、分立前，应当向海关报告，依法缴清税款、滞纳金或者提供担保。 -/
@[legal_model] def art57MergerSplitReportAndSettlement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "1"
       "未履行纳税义务的纳税人有合并、分立情形的，在合并、分立前，应当向海关报告，依法缴清税款、滞纳金或者提供担保。"
     methods := [.literal, .systematic]
     conclusion := "未履行纳税义务的纳税人有合并、分立情形的，在合并、分立前，应当向海关报告，依法缴清税款、滞纳金或者提供担保。"
     scopeNote := "两分量逐分量锁死：合并、分立前的报告羁束义务与「依法缴清税款、滞纳金或者提供担保」三项择一 or 主导分列，报告义务不以清偿择一结果为前提；两者均以「未履行纳税义务」与「有合并、分立情形」合取为必要条失败关闭；三项择一不收窄为封闭必选合取，金额与担保形式由外部核定。"
     externalFacts := ["纳税人是否未履行纳税义务", "是否有合并、分立情形", "是否在合并、分立前向海关报告", "是否依法缴清税款", "是否依法缴清滞纳金", "是否提供担保"] },
   fun unfulfilledTaxDuty mergerOrSplit preEventReport taxPaid lateFeePaid securityProvided => (if (unfulfilledTaxDuty).and (mergerOrSplit) = .established then preEventReport else .undetermined, if (unfulfilledTaxDuty).and (mergerOrSplit) = .established then ((taxPaid).or (lateFeePaid)).or (securityProvided) else .undetermined)⟩

/-- 纳税人合并时未缴清税款、滞纳金或者未提供担保的，由合并后的法人或者非法人组织继续履行未履行的纳税义务。 -/
@[legal_model] def art57MergerSuccessionDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "1"
       "纳税人合并时未缴清税款、滞纳金或者未提供担保的，由合并后的法人或者非法人组织继续履行未履行的纳税义务；"
     methods := [.literal, .systematic]
     conclusion := "纳税人合并时未缴清税款、滞纳金或者未提供担保的，由合并后的法人或者非法人组织继续履行未履行的纳税义务。"
     scopeNote := "「未缴清税款、滞纳金或者未提供担保」为三项不足状态择一 or 主导（以取反表达未满足），与「合并」合取为必要条失败关闭；合并后的法人或非法人组织继续履行义务作恒等映射不倒置，与第1款分立后连带责任按法律后果与主体相对性分列；「未履行的纳税义务」范围由外部核定。"
     externalFacts := ["是否发生纳税人合并", "税款是否已缴清", "滞纳金是否已缴清", "担保是否已提供", "合并后的法人或者非法人组织是否继续履行未履行的纳税义务"] },
   fun mergerOccurred taxPaid lateFeePaid securityProvided successorContinuesDuty => if (mergerOccurred).and ((((taxPaid).not).or ((lateFeePaid).not)).or ((securityProvided).not)) = .established then successorContinuesDuty else .undetermined⟩

/-- 纳税人分立时未缴清税款、滞纳金或者未提供担保的，分立后的法人或者非法人组织对未履行的纳税义务承担连带责任。 -/
@[legal_model] def art57SplitJointLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "1"
       "纳税人分立时未缴清税款、滞纳金或者未提供担保的，分立后的法人或者非法人组织对未履行的纳税义务承担连带责任。"
     methods := [.literal, .systematic]
     conclusion := "纳税人分立时未缴清税款、滞纳金或者未提供担保的，分立后的法人或者非法人组织对未履行的纳税义务承担连带责任。"
     scopeNote := "与合并后继履行按事件类型与后果相对性分列：同样三项不足状态择一 or 主导（取反表达），但后果为分立后组织承担连带责任而非继续履行；必要条未获确证（未定或明确否定）时返回未定，不编码为连带责任亦不编码为免责；连带责任范围由外部核定。"
     externalFacts := ["是否发生纳税人分立", "税款是否已缴清", "滞纳金是否已缴清", "担保是否已提供", "分立后的法人或者非法人组织是否对未履行的纳税义务承担连带责任"] },
   fun splitOccurred taxPaid lateFeePaid securityProvided splitEntitiesJointLiability => if (splitOccurred).and ((((taxPaid).not).or ((lateFeePaid).not)).or ((securityProvided).not)) = .established then splitEntitiesJointLiability else .undetermined⟩

/-- 纳税人在减免税货物、保税货物监管期间，有合并、分立或者其他资产重组情形的，应当向海关报告。 -/
@[legal_model] def art57SupervisionRestructuringReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "2"
       "纳税人在减免税货物、保税货物监管期间，有合并、分立或者其他资产重组情形的，应当向海关报告；"
     methods := [.literal, .systematic]
     conclusion := "纳税人在减免税货物、保税货物监管期间，有合并、分立或者其他资产重组情形的，应当向海关报告。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；以「减免税货物、保税货物监管期间」与「有合并、分立或者其他资产重组情形」合取为必要条失败关闭（negated 主导）；「其他资产重组」为开放列举由外部核定，不收窄为封闭穷尽集；与第1款未履行纳税义务的合并分立报告义务按监管状态相对性分列。"
     externalFacts := ["是否在减免税货物、保税货物监管期间", "是否有合并、分立或者其他资产重组情形", "纳税人是否向海关报告"] },
   fun supervisionPeriod restructuringEvent reportToCustoms => if (supervisionPeriod).and (restructuringEvent) = .established then reportToCustoms else .undetermined⟩

/-- 按照规定需要缴税的，应当依法缴清税款、滞纳金或者提供担保。 -/
@[legal_model] def art57RestructuringPaymentDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "2"
       "按照规定需要缴税的，应当依法缴清税款、滞纳金或者提供担保；"
     methods := [.literal, .systematic]
     conclusion := "按照规定需要缴税的，应当依法缴清税款、滞纳金或者提供担保。"
     scopeNote := "以「按照规定需要缴税」为授权转致必要条失败关闭，规定内容由外部核定不臆造；「依法缴清税款、滞纳金或者提供担保」三项择一 or 主导（established 主导），不收窄为封闭必选合取；与「可以继续享受减免税、保税」分支按条件相对性分列，两分支不互推、不叠加。"
     externalFacts := ["按照规定是否需要缴税", "是否依法缴清税款", "是否依法缴清滞纳金", "是否提供担保"] },
   fun rulesRequirePayment taxPaid lateFeePaid securityProvided => if rulesRequirePayment = .established then ((taxPaid).or (lateFeePaid)).or (securityProvided) else .undetermined⟩

/-- 按照规定可以继续享受减免税、保税的，应当向海关办理变更纳税人的手续。 -/
@[legal_model] def art57PreferenceContinuationProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "2"
       "按照规定可以继续享受减免税、保税的，应当向海关办理变更纳税人的手续。"
     methods := [.literal, .systematic]
     conclusion := "按照规定可以继续享受减免税、保税的，应当向海关办理变更纳税人的手续。"
     scopeNote := "以「按照规定可以继续享受减免税、保税」为授权转致必要条失败关闭，规定内容由外部核定；「应当办理变更纳税人的手续」为羁束义务恒等映射不倒置；与同款「按照规定需要缴税」的清偿或担保义务按条件相对性分列，必要条未获确证时返回未定，不把两分支合并为同一触发。"
     externalFacts := ["按照规定是否可以继续享受减免税、保税", "是否向海关办理变更纳税人的手续"] },
   fun rulesAllowContinuation taxpayerChangeProcedure => if rulesAllowContinuation = .established then taxpayerChangeProcedure else .undetermined⟩

/-- 纳税人未履行纳税义务或者在减免税货物、保税货物监管期间，有解散、破产或者其他依法终止经营情形的，应当在清算前向海关报告。 -/
@[legal_model] def art57PreLiquidationReportDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "3"
       "纳税人未履行纳税义务或者在减免税货物、保税货物监管期间，有解散、破产或者其他依法终止经营情形的，应当在清算前向海关报告。"
     methods := [.literal, .systematic]
     conclusion := "纳税人未履行纳税义务或者在减免税货物、保税货物监管期间，有解散、破产或者其他依法终止经营情形的，应当在清算前向海关报告。"
     scopeNote := "「未履行纳税义务或者在减免税货物、保税货物监管期间」为两项择一 or 主导（established 主导）由外部核定，与「有解散、破产或者其他依法终止经营情形」合取为必要条失败关闭；「其他依法终止经营情形」为开放列举不收窄；「清算前」为时点必要条由外部核定，不硬编码天数；与海关清缴义务按主体相对性分列。"
     externalFacts := ["纳税人是否未履行纳税义务或者处于减免税货物、保税货物监管期间", "是否有解散、破产或者其他依法终止经营情形", "是否在清算前向海关报告"] },
   fun unfulfilledOrSupervision terminationEvent preLiquidationReport => if (unfulfilledOrSupervision).and (terminationEvent) = .established then preLiquidationReport else .undetermined⟩

/-- 海关应当依法清缴税款、滞纳金。 -/
@[legal_model] def art57CustomsClearanceDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 57) "3"
       "海关应当依法清缴税款、滞纳金。"
     methods := [.literal, .systematic]
     conclusion := "海关应当依法清缴税款、滞纳金。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；以终止经营情形进入清算清缴程序为必要条失败关闭，程序未触发时范围外保持未定；清缴的税款、滞纳金金额由外部核定，不硬编码金额分或期间天数；与纳税人清算前报告义务按主体相对性分列，义务不互相推导。"
     externalFacts := ["是否进入本条第三款终止经营清算清缴程序", "海关是否依法清缴税款、滞纳金"] },
   fun terminationReported taxAndLateFeeCleared => if terminationReported = .established then taxAndLateFeeCleared else .undetermined⟩

/-- 海关征收的税款优先于无担保债权，法律另有规定的除外。 -/
@[legal_model] def art58PriorityOverUnsecuredClaims : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 58) "1"
       "海关征收的税款优先于无担保债权，法律另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "海关征收的税款优先于无担保债权，法律另有规定的除外。"
     scopeNote := "「法律另有规定的除外」为除外必要条，以该事实取反作失败关闭门控（另有规定未核实时不编码优先也不编码不优先，保持未定）；税款优先于无担保债权作恒等映射不倒置；与第1款第二句抵押权、质权顺位及第2款罚款没收顺位按权利客体相对性分列，不合并为单一全局优先谓词。"
     externalFacts := ["法律是否另有规定", "海关征收的税款是否优先于无担保债权"] },
   fun lawOtherwiseProvides priorityOverUnsecured => if (lawOtherwiseProvides).not = .established then priorityOverUnsecured else .undetermined⟩

/-- 纳税人欠缴税款发生在纳税人以其财产设定抵押、质押之前的，税款应当先于抵押权、质权执行。 -/
@[legal_model] def art58PriorityOverMortgagePledge : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 58) "1"
       "纳税人欠缴税款发生在纳税人以其财产设定抵押、质押之前的，税款应当先于抵押权、质权执行。"
     methods := [.literal, .systematic]
     conclusion := "纳税人欠缴税款发生在纳税人以其财产设定抵押、质押之前的，税款应当先于抵押权、质权执行。"
     scopeNote := "以「欠缴税款发生在设定抵押、质押之前」的时点先后为必要条失败关闭，时点由外部核定、不使用裸日期或天数近似；「应当先于抵押权、质权执行」为羁束顺位后果恒等映射不倒置，不把抵押权与质权合并为单一权利类型；与无担保债权优先按客体相对性分列。"
     externalFacts := ["纳税人欠缴税款是否发生在其以财产设定抵押、质押之前", "税款是否应当先于抵押权、质权执行"] },
   fun arrearsAroseBeforeSecurity taxBeforeSecurityEnforced => if arrearsAroseBeforeSecurity = .established then taxBeforeSecurityEnforced else .undetermined⟩

/-- 纳税人欠缴税款，同时被行政机关处以罚款、没收违法所得，其财产不足以同时支付的，应当先缴纳税款。 -/
@[legal_model] def art58PriorityOverPenalties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 58) "2"
       "纳税人欠缴税款，同时被行政机关处以罚款、没收违法所得，其财产不足以同时支付的，应当先缴纳税款。"
     methods := [.literal, .systematic]
     conclusion := "纳税人欠缴税款，同时被行政机关处以罚款、没收违法所得，其财产不足以同时支付的，应当先缴纳税款。"
     scopeNote := "三项合取为必要条失败关闭（negated 主导）：欠缴税款、同时被处以罚款或没收违法所得、财产不足以同时支付；「罚款、没收违法所得」择一由外部核定，「不足以同时支付」为财产状态由外部核定，不硬编码金额分或阈值；「应当先缴纳税款」为羁束顺位后果恒等映射不倒置，与第1款两类优先权按规范情境分列。"
     externalFacts := ["纳税人是否欠缴税款", "是否同时被行政机关处以罚款、没收违法所得", "其财产是否不足以同时支付", "是否应当先缴纳税款"] },
   fun taxArrears fineOrConfiscation propertyInsufficient taxPaidFirst => if ((taxArrears).and (fineOrConfiscation)).and (propertyInsufficient) = .established then taxPaidFirst else .undetermined⟩

/-- 税款、滞纳金应当按照国家有关规定及时缴入国库。 -/
@[legal_model] def art59TreasuryRemittanceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 59) "1"
       "税款、滞纳金应当按照国家有关规定及时缴入国库。"
     methods := [.literal, .systematic]
     conclusion := "税款、滞纳金应当按照国家有关规定及时缴入国库。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；「税款、滞纳金」择一由外部核定，「按照国家有关规定」为授权转致必要条失败关闭，「及时」为开放标准由外部核定，不臆造期限、账户或缴库流程；与第2款退库程序按资金方向相对性分列。"
     externalFacts := ["是否属税款、滞纳金", "是否按照国家有关规定", "是否及时缴入国库"] },
   fun taxOrLateFee stateRules timelyRemittance => if (taxOrLateFee).and (stateRules) = .established then timelyRemittance else .undetermined⟩

/-- 退还税款、利息涉及从国库中退库的，按照法律、行政法规有关国库管理的规定执行。 -/
@[legal_model] def art59TreasuryRefundProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 59) "2"
       "退还税款、利息涉及从国库中退库的，按照法律、行政法规有关国库管理的规定执行。"
     methods := [.literal, .systematic]
     conclusion := "退还税款、利息涉及从国库中退库的，按照法律、行政法规有关国库管理的规定执行。"
     scopeNote := "以「退还税款、利息涉及从国库中退库」为必要条失败关闭，不涉及退库时范围外保持未定；「按照法律、行政法规有关国库管理的规定执行」为授权转致恒等映射，规定内容由外部核定不臆造；与第1款缴入国库义务按资金方向相对性分列，不互推。"
     externalFacts := ["退还税款、利息是否涉及从国库中退库", "是否按照法律、行政法规有关国库管理的规定执行"] },
   fun refundFromTreasury treasuryRulesApply => if refundFromTreasury = .established then treasuryRulesApply else .undetermined⟩

/-- 税款、滞纳金、利息等应当以人民币计算。 -/
@[legal_model] def art60RmbCalculationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 60) "1"
       "税款、滞纳金、利息等应当以人民币计算。"
     methods := [.literal, .systematic]
     conclusion := "税款、滞纳金、利息等应当以人民币计算。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；「税款、滞纳金、利息等」为开放列举，「等」不收窄为封闭穷尽集，具体项目由外部核定；本条不硬编码金额分或汇率数值，与第2款外币折合按币种相对性分列。"
     externalFacts := ["是否属税款、滞纳金、利息等应计算项目", "是否以人民币计算"] },
   fun taxLateFeeInterestEtc rmbCalculation => if taxLateFeeInterestEtc = .established then rmbCalculation else .undetermined⟩

/-- 进出口货物、进境物品的价格以及有关费用以人民币以外的货币计算的，按照纳税人完成申报之日的计征汇率折合为人民币计算。 -/
@[legal_model] def art60ForeignCurrencyConversion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 60) "2"
       "进出口货物、进境物品的价格以及有关费用以人民币以外的货币计算的，按照纳税人完成申报之日的计征汇率折合为人民币计算。"
     methods := [.literal, .systematic]
     conclusion := "进出口货物、进境物品的价格以及有关费用以人民币以外的货币计算的，按照纳税人完成申报之日的计征汇率折合为人民币计算。"
     scopeNote := "以「以人民币以外的货币计算」与「纳税人完成申报之日的计征汇率」两项合取为必要条失败关闭（negated 主导）；申报之日与计征汇率由外部核定，日期不裸用 Nat、不硬编码汇率数值或天数近似；与第1款人民币计算羁束义务按币种相对性分列。"
     externalFacts := ["进出口货物、进境物品的价格以及有关费用是否以人民币以外的货币计算", "是否核定纳税人完成申报之日的计征汇率", "是否按该计征汇率折合为人民币计算"] },
   fun foreignCurrencyPricing declarationDateRate convertedToRmb => if (foreignCurrencyPricing).and (declarationDateRate) = .established then convertedToRmb else .undetermined⟩

/-- 前款所称计征汇率，是指按照海关总署规定确定的日期当日的人民币汇率中间价。 -/
@[legal_model] def art60ExchangeRateDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 60) "3"
       "前款所称计征汇率，是指按照海关总署规定确定的日期当日的人民币汇率中间价。"
     methods := [.literal, .systematic]
     conclusion := "前款所称计征汇率，是指按照海关总署规定确定的日期当日的人民币汇率中间价。"
     scopeNote := "定义性恒等映射，仅在本法本条术语作用域内核定计征汇率，不跨法合并为全局汇率类型；「按照海关总署规定确定的日期」为授权转致由外部核定，本模型不臆造日期、中间价数值或发布机构清单；定义不推导第2款折合义务的构成要件。"
     externalFacts := ["是否在本法前款所称计征汇率的术语作用域内", "是否为按照海关总署规定确定的日期当日的人民币汇率中间价"] },
   fun definitionScope midRateDefinedByGacc => if definitionScope = .established then midRateDefinedByGacc else .undetermined⟩

/-- 海关因关税征收的需要，可以依法向有关政府部门和机构查询纳税人的身份、账户、资金往来等涉及关税的信息。 -/
@[legal_model] def art61InformationQueryPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 61) "1"
       "海关因关税征收的需要，可以依法向有关政府部门和机构查询纳税人的身份、账户、资金往来等涉及关税的信息"
     methods := [.literal, .systematic]
     conclusion := "海关因关税征收的需要，可以依法向有关政府部门和机构查询纳税人的身份、账户、资金往来等涉及关税的信息。"
     scopeNote := "「可以」为裁量授权恒等映射不倒置，不推导必须查询的羁束义务；「因关税征收的需要」与「依法」两项合取为必要条失败关闭（negated 主导），必要条未获确证时返回未定；「身份、账户、资金往来等」为开放列举不收窄，具体信息范围由外部核定；与政府部门协助义务按主体相对性分列。"
     externalFacts := ["是否因关税征收的需要", "是否依法查询", "海关是否向有关政府部门和机构查询纳税人的身份、账户、资金往来等涉及关税的信息"] },
   fun tariffCollectionNeed lawfulQuery queryOfTaxpayerInfo => if (tariffCollectionNeed).and (lawfulQuery) = .established then queryOfTaxpayerInfo else .undetermined⟩

/-- 有关政府部门和机构应当在职责范围内予以协助和配合。 -/
@[legal_model] def art61AssistanceDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 61) "1"
       "有关政府部门和机构应当在职责范围内予以协助和配合"
     methods := [.literal, .systematic]
     conclusion := "有关政府部门和机构应当在职责范围内予以协助和配合。"
     scopeNote := "「应当」为羁束义务恒等映射不倒置；以「在职责范围内」为必要条失败关闭，职责范围未核实时保持未定；与海关查询裁量授权按主体与规范类型分列，授权不推导为义务、义务不推导为查询权存在；协助与配合的具体方式由外部核定。"
     externalFacts := ["是否在有关政府部门和机构的职责范围内", "是否予以协助和配合"] },
   fun withinCompetence assistanceAndCooperation => if withinCompetence = .established then assistanceAndCooperation else .undetermined⟩

/-- 海关获取的涉及关税的信息只能用于关税征收目的。 -/
@[legal_model] def art61PurposeLimitation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 61) "1"
       "海关获取的涉及关税的信息只能用于关税征收目的"
     methods := [.literal, .systematic]
     conclusion := "海关获取的涉及关税的信息只能用于关税征收目的。"
     scopeNote := "「只能用于」为用途限制型禁止规范作恒等映射不以 .not 倒置（未获取信息不会反向产生用途限制成立），以「海关获取涉及关税的信息」为触发必要条失败关闭；用于关税征收目的以外的用途事实由外部核定，本模型不枚举具体用途；与查询权、协助义务分列，不互推。"
     externalFacts := ["海关是否获取涉及关税的信息", "该信息是否只能用于关税征收目的"] },
   fun customsObtainedInfo tariffPurposeOnly => if customsObtainedInfo = .established then tariffPurposeOnly else .undetermined⟩

/-- 有下列情形之一的，由海关给予警告；情节严重的，处三万元以下的罚款。 -/
@[legal_model] def art62WarningAndFine : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 62) "1"
       "有下列情形之一的，由海关给予警告；情节严重的，处三万元以下的罚款"
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，由海关给予警告；情节严重的，处三万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：警告仅以三情形之一为必要条，罚款另需「情节严重」要件，警告不自动推导罚款、罚款也不取消警告；三情形择一 or 主导由外部核定（镜像仅存引导句记录，三项列举入上游抽取事实），不收窄为封闭必选合取；「三万元以下」为金额上限由外部核定为整数分、本模块不硬编码金额或比例数值；「情节严重」开放标准由外部核定。"
     externalFacts := ["是否属第62条三项未报告情形之一", "是否情节严重", "海关是否给予警告", "是否处三万元以下的罚款"] },
   fun oneOfThreeOmissions seriousCircumstances warning fineUpToThirtyThousand => (if oneOfThreeOmissions = .established then warning else .undetermined, if (oneOfThreeOmissions).and (seriousCircumstances) = .established then fineUpToThirtyThousand else .undetermined)⟩

/-- 纳税人欠缴应纳税款，采取转移或者藏匿财产等手段，妨碍海关依法追征欠缴的税款的，除由海关追征欠缴的税款、滞纳金外，处欠缴税款百分之五十以上五倍以下的罚款。 -/
@[legal_model] def art63EvasionOfRecoveryFine : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 63) "1"
       "纳税人欠缴应纳税款，采取转移或者藏匿财产等手段，妨碍海关依法追征欠缴的税款的，除由海关追征欠缴的税款、滞纳金外，处欠缴税款百分之五十以上五倍以下的罚款"
     methods := [.literal, .systematic]
     conclusion := "纳税人欠缴应纳税款，采取转移或者藏匿财产等手段，妨碍海关依法追征欠缴的税款的，除由海关追征欠缴的税款、滞纳金外，处欠缴税款百分之五十以上五倍以下的罚款。"
     scopeNote := "三项合取为必要条失败关闭（negated 主导）：欠缴应纳税款、采取转移或者藏匿财产等手段（择一 or 主导，且「等手段」为开放列举不收窄）、妨碍海关依法追征；后果为追征税款滞纳金并处罚款的恒等映射不倒置；「百分之五十以上五倍以下」为比例区间由外部按正分母有理数交叉相乘核定，本模块不硬编码比例或金额分；与第62条按行为类型相对性分列。"
     externalFacts := ["纳税人是否欠缴应纳税款", "是否采取转移或者藏匿财产等手段", "是否妨碍海关依法追征欠缴的税款", "是否由海关追征欠缴的税款、滞纳金并处欠缴税款百分之五十以上五倍以下的罚款"] },
   fun taxArrears transferOrConcealment obstructedRecovery recoveryAndFine => if ((taxArrears).and (transferOrConcealment)).and (obstructedRecovery) = .established then recoveryAndFine else .undetermined⟩

/-- 扣缴义务人应扣未扣、应收未收税款的，由海关向纳税人追征税款，对扣缴义务人处应扣未扣、应收未收税款百分之五十以上三倍以下的罚款。 -/
@[legal_model] def art64WithholdingAgentFine : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 64) "1"
       "扣缴义务人应扣未扣、应收未收税款的，由海关向纳税人追征税款，对扣缴义务人处应扣未扣、应收未收税款百分之五十以上三倍以下的罚款"
     methods := [.literal, .systematic]
     conclusion := "扣缴义务人应扣未扣、应收未收税款的，由海关向纳税人追征税款，对扣缴义务人处应扣未扣、应收未收税款百分之五十以上三倍以下的罚款。"
     scopeNote := "两分量逐分量锁死：向纳税人追征税款与对扣缴义务人处罚款按责任主体相对性分列，不把两项错接为同一主体；「应扣未扣、应收未收税款」择一 or 主导由外部核定，不收窄为封闭必选合取；「百分之五十以上三倍以下」为比例区间由外部按正分母有理数核定，不硬编码比例或金额分；与第63条纳税人自身妨碍追征按主体与行为类型分列。"
     externalFacts := ["扣缴义务人是否应扣未扣、应收未收税款", "海关是否向纳税人追征税款", "是否对扣缴义务人处应扣未扣、应收未收税款百分之五十以上三倍以下的罚款"] },
   fun withheldNotDeductedOrNotCollected recoveryFromTaxpayer agentFine => (if withheldNotDeductedOrNotCollected = .established then recoveryFromTaxpayer else .undetermined, if withheldNotDeductedOrNotCollected = .established then agentFine else .undetermined)⟩

/-- 对本法第六十二条、第六十三条、第六十四条规定以外其他违反本法规定的行为，由海关依照《中华人民共和国海关法》等法律、行政法规的规定处罚。 -/
@[legal_model] def art65ResidualPenaltyReferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_066", "2024-04-26"⟩ (.ordinary 65) "1"
       "对本法第六十二条、第六十三条、第六十四条规定以外其他违反本法规定的行为，由海关依照《中华人民共和国海关法》等法律、行政法规的规定处罚"
     methods := [.literal, .systematic]
     conclusion := "对本法第六十二条、第六十三条、第六十四条规定以外其他违反本法规定的行为，由海关依照《中华人民共和国海关法》等法律、行政法规的规定处罚。"
     scopeNote := "以「不属于第62、63、64条规定」与「其他违反本法规定的行为」两项合取为必要条失败关闭（negated 主导），排除范围由外部核定、不用 .not 倒置规范后果；「依照《中华人民共和国海关法》等法律、行政法规的规定处罚」为跨法转致恒等映射，处罚种类与幅度由外部核定不臆造，「等」为开放列举不收窄；第62—64条三条罚则与本条兜底按适用范围相对性分列，范围外保持未定。"
     externalFacts := ["是否属本法第六十二条、第六十三条、第六十四条规定以外的情形", "是否属其他违反本法规定的行为", "是否由海关依照《中华人民共和国海关法》等法律、行政法规的规定处罚"] },
   fun outsideArticles62To64 otherViolation penaltyUnderCustomsLaw => if (outsideArticles62To64).and (otherViolation) = .established then penaltyUnderCustomsLaw else .undetermined⟩

theorem art52_refund_permission_states :
    art52RefundPermission.expected .established .established .established = .established ∧
    art52RefundPermission.expected .established .established .negated = .negated ∧
    art52RefundPermission.expected .established .established .undetermined = .undetermined := by decide

theorem art52_refund_permission_established_iff (withinOneYearFromPayment : FactStatus) (oneOfThreeCircumstances : FactStatus) (refundApplication : FactStatus) :
    art52RefundPermission.expected withinOneYearFromPayment oneOfThreeCircumstances refundApplication = .established ↔ ((withinOneYearFromPayment = .established ∧ oneOfThreeCircumstances = .established) ∧ refundApplication = .established) := by
  cases withinOneYearFromPayment <;> cases oneOfThreeCircumstances <;> cases refundApplication <;> decide

theorem art52_refund_permission_negated_iff (withinOneYearFromPayment : FactStatus) (oneOfThreeCircumstances : FactStatus) (refundApplication : FactStatus) :
    art52RefundPermission.expected withinOneYearFromPayment oneOfThreeCircumstances refundApplication = .negated ↔ ((withinOneYearFromPayment = .established ∧ oneOfThreeCircumstances = .established) ∧ refundApplication = .negated) := by
  cases withinOneYearFromPayment <;> cases oneOfThreeCircumstances <;> cases refundApplication <;> decide

theorem art52_refund_permission_gate_undetermined_witness :
    art52RefundPermission.expected .established .undetermined .established = .undetermined ∧
    art52RefundPermission.expected .undetermined .established .established = .undetermined ∧
    art52RefundPermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art52_refund_permission_provision_article : art52RefundPermission.provision.article = .ordinary 52 := by decide

theorem art52_written_application_duty_states :
    art52WrittenApplicationDuty.expected .established .established .established = .established ∧
    art52WrittenApplicationDuty.expected .established .established .negated = .negated ∧
    art52WrittenApplicationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art52_written_application_duty_established_iff (refundApplicationFiled : FactStatus) (writtenForm : FactStatus) (originalReceiptAndMaterials : FactStatus) :
    art52WrittenApplicationDuty.expected refundApplicationFiled writtenForm originalReceiptAndMaterials = .established ↔ (refundApplicationFiled = .established ∧ (writtenForm = .established ∧ originalReceiptAndMaterials = .established)) := by
  cases refundApplicationFiled <;> cases writtenForm <;> cases originalReceiptAndMaterials <;> decide

theorem art52_written_application_duty_negated_iff (refundApplicationFiled : FactStatus) (writtenForm : FactStatus) (originalReceiptAndMaterials : FactStatus) :
    art52WrittenApplicationDuty.expected refundApplicationFiled writtenForm originalReceiptAndMaterials = .negated ↔ (refundApplicationFiled = .established ∧ (writtenForm = .negated ∨ originalReceiptAndMaterials = .negated)) := by
  cases refundApplicationFiled <;> cases writtenForm <;> cases originalReceiptAndMaterials <;> decide

theorem art52_written_application_duty_gate_undetermined_witness :
    art52WrittenApplicationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art52_written_application_duty_provision_article : art52WrittenApplicationDuty.provision.article = .ordinary 52 := by decide

theorem art52_customs_verification_duty_states :
    art52CustomsVerificationDuty.expected .established .established .established = .established ∧
    art52CustomsVerificationDuty.expected .established .established .negated = .negated ∧
    art52CustomsVerificationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art52_customs_verification_duty_established_iff (applicationAccepted : FactStatus) (verifiedWithinThirtyDays : FactStatus) (taxpayerNotified : FactStatus) :
    art52CustomsVerificationDuty.expected applicationAccepted verifiedWithinThirtyDays taxpayerNotified = .established ↔ (applicationAccepted = .established ∧ (verifiedWithinThirtyDays = .established ∧ taxpayerNotified = .established)) := by
  cases applicationAccepted <;> cases verifiedWithinThirtyDays <;> cases taxpayerNotified <;> decide

theorem art52_customs_verification_duty_negated_iff (applicationAccepted : FactStatus) (verifiedWithinThirtyDays : FactStatus) (taxpayerNotified : FactStatus) :
    art52CustomsVerificationDuty.expected applicationAccepted verifiedWithinThirtyDays taxpayerNotified = .negated ↔ (applicationAccepted = .established ∧ (verifiedWithinThirtyDays = .negated ∨ taxpayerNotified = .negated)) := by
  cases applicationAccepted <;> cases verifiedWithinThirtyDays <;> cases taxpayerNotified <;> decide

theorem art52_customs_verification_duty_gate_undetermined_witness :
    art52CustomsVerificationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art52_customs_verification_duty_provision_article : art52CustomsVerificationDuty.provision.article = .ordinary 52 := by decide

theorem art52_taxpayer_refund_procedure_duty_states :
    art52TaxpayerRefundProcedureDuty.expected .established .established = .established ∧
    art52TaxpayerRefundProcedureDuty.expected .established .negated = .negated ∧
    art52TaxpayerRefundProcedureDuty.expected .established .undetermined = .undetermined := by decide

theorem art52_taxpayer_refund_procedure_duty_established_iff (noticeReceived : FactStatus) (procedureWithinThreeMonths : FactStatus) :
    art52TaxpayerRefundProcedureDuty.expected noticeReceived procedureWithinThreeMonths = .established ↔ (noticeReceived = .established ∧ procedureWithinThreeMonths = .established) := by
  cases noticeReceived <;> cases procedureWithinThreeMonths <;> decide

theorem art52_taxpayer_refund_procedure_duty_negated_iff (noticeReceived : FactStatus) (procedureWithinThreeMonths : FactStatus) :
    art52TaxpayerRefundProcedureDuty.expected noticeReceived procedureWithinThreeMonths = .negated ↔ (noticeReceived = .established ∧ procedureWithinThreeMonths = .negated) := by
  cases noticeReceived <;> cases procedureWithinThreeMonths <;> decide

theorem art52_taxpayer_refund_procedure_duty_gate_undetermined_witness :
    art52TaxpayerRefundProcedureDuty.expected .undetermined .established = .undetermined := by decide

theorem art52_taxpayer_refund_procedure_duty_provision_article : art52TaxpayerRefundProcedureDuty.provision.article = .ordinary 52 := by decide

theorem art52_other_law_refund_duty_states :
    art52OtherLawRefundDuty.expected .established .established .established = .established ∧
    art52OtherLawRefundDuty.expected .established .established .negated = .negated ∧
    art52OtherLawRefundDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art52_other_law_refund_duty_established_iff (otherLawRefundProvided : FactStatus) (customsRefundScope : FactStatus) (lawfulRefund : FactStatus) :
    art52OtherLawRefundDuty.expected otherLawRefundProvided customsRefundScope lawfulRefund = .established ↔ ((otherLawRefundProvided = .established ∧ customsRefundScope = .established) ∧ lawfulRefund = .established) := by
  cases otherLawRefundProvided <;> cases customsRefundScope <;> cases lawfulRefund <;> decide

theorem art52_other_law_refund_duty_negated_iff (otherLawRefundProvided : FactStatus) (customsRefundScope : FactStatus) (lawfulRefund : FactStatus) :
    art52OtherLawRefundDuty.expected otherLawRefundProvided customsRefundScope lawfulRefund = .negated ↔ ((otherLawRefundProvided = .established ∧ customsRefundScope = .established) ∧ lawfulRefund = .negated) := by
  cases otherLawRefundProvided <;> cases customsRefundScope <;> cases lawfulRefund <;> decide

theorem art52_other_law_refund_duty_gate_undetermined_witness :
    art52OtherLawRefundDuty.expected .established .undetermined .established = .undetermined ∧
    art52OtherLawRefundDuty.expected .undetermined .established .established = .undetermined ∧
    art52OtherLawRefundDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art52_other_law_refund_duty_provision_article : art52OtherLawRefundDuty.provision.article = .ordinary 52 := by decide

theorem art53_interest_on_refund_states :
    art53InterestOnRefund.expected .established .established = .established ∧
    art53InterestOnRefund.expected .established .negated = .negated ∧
    art53InterestOnRefund.expected .established .undetermined = .undetermined := by decide

theorem art53_interest_on_refund_established_iff (refundAccordingToRules : FactStatus) (interestAdded : FactStatus) :
    art53InterestOnRefund.expected refundAccordingToRules interestAdded = .established ↔ (refundAccordingToRules = .established ∧ interestAdded = .established) := by
  cases refundAccordingToRules <;> cases interestAdded <;> decide

theorem art53_interest_on_refund_negated_iff (refundAccordingToRules : FactStatus) (interestAdded : FactStatus) :
    art53InterestOnRefund.expected refundAccordingToRules interestAdded = .negated ↔ (refundAccordingToRules = .established ∧ interestAdded = .negated) := by
  cases refundAccordingToRules <;> cases interestAdded <;> decide

theorem art53_interest_on_refund_gate_undetermined_witness :
    art53InterestOnRefund.expected .undetermined .established = .undetermined := by decide

theorem art53_interest_on_refund_provision_article : art53InterestOnRefund.provision.article = .ordinary 53 := by decide

theorem art54_anti_circumvention_power_states :
    art54AntiCircumventionPower.expected .established .established .established .established = .established ∧
    art54AntiCircumventionPower.expected .established .established .established .negated = .negated ∧
    art54AntiCircumventionPower.expected .established .established .established .undetermined = .undetermined := by decide

theorem art54_anti_circumvention_power_established_iff (circumventChaptersTwoThree : FactStatus) (noReasonableCommercialPurpose : FactStatus) (reducedTaxPayable : FactStatus) (adjustTariffMeasures : FactStatus) :
    art54AntiCircumventionPower.expected circumventChaptersTwoThree noReasonableCommercialPurpose reducedTaxPayable adjustTariffMeasures = .established ↔ (((circumventChaptersTwoThree = .established ∧ noReasonableCommercialPurpose = .established) ∧ reducedTaxPayable = .established) ∧ adjustTariffMeasures = .established) := by
  cases circumventChaptersTwoThree <;> cases noReasonableCommercialPurpose <;> cases reducedTaxPayable <;> cases adjustTariffMeasures <;> decide

theorem art54_anti_circumvention_power_gate_undetermined_witness :
    art54AntiCircumventionPower.expected .undetermined .established .established .established = .undetermined ∧
    art54AntiCircumventionPower.expected .established .undetermined .established .established = .undetermined ∧
    art54AntiCircumventionPower.expected .established .established .undetermined .established = .undetermined ∧
    art54AntiCircumventionPower.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art54_anti_circumvention_power_provision_article : art54AntiCircumventionPower.provision.article = .ordinary 54 := by decide

theorem art55_taxpayer_name_joint_liability_states :
    art55TaxpayerNameJointLiability.expected .established .established .established .established .established = .established ∧
    art55TaxpayerNameJointLiability.expected .established .established .established .established .negated = .negated ∧
    art55TaxpayerNameJointLiability.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art55_taxpayer_name_joint_liability_gate_undetermined_witness :
    art55TaxpayerNameJointLiability.expected .established .established .undetermined .established .established = .undetermined ∧
    art55TaxpayerNameJointLiability.expected .undetermined .established .established .established .established = .undetermined ∧
    art55TaxpayerNameJointLiability.expected .established .undetermined .established .established .established = .undetermined ∧
    art55TaxpayerNameJointLiability.expected .established .established .established .undetermined .established = .undetermined ∧
    art55TaxpayerNameJointLiability.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art55_taxpayer_name_joint_liability_provision_article : art55TaxpayerNameJointLiability.provision.article = .ordinary 55 := by decide

theorem art55_broker_name_joint_liability_states :
    art55BrokerNameJointLiability.expected .established .established .established = .established ∧
    art55BrokerNameJointLiability.expected .established .established .negated = .negated ∧
    art55BrokerNameJointLiability.expected .established .established .undetermined = .undetermined := by decide

theorem art55_broker_name_joint_liability_established_iff (entrustedByTaxpayer : FactStatus) (inBrokerName : FactStatus) (jointLiability : FactStatus) :
    art55BrokerNameJointLiability.expected entrustedByTaxpayer inBrokerName jointLiability = .established ↔ ((entrustedByTaxpayer = .established ∧ inBrokerName = .established) ∧ jointLiability = .established) := by
  cases entrustedByTaxpayer <;> cases inBrokerName <;> cases jointLiability <;> decide

theorem art55_broker_name_joint_liability_negated_iff (entrustedByTaxpayer : FactStatus) (inBrokerName : FactStatus) (jointLiability : FactStatus) :
    art55BrokerNameJointLiability.expected entrustedByTaxpayer inBrokerName jointLiability = .negated ↔ ((entrustedByTaxpayer = .established ∧ inBrokerName = .established) ∧ jointLiability = .negated) := by
  cases entrustedByTaxpayer <;> cases inBrokerName <;> cases jointLiability <;> decide

theorem art55_broker_name_joint_liability_gate_undetermined_witness :
    art55BrokerNameJointLiability.expected .undetermined .established .established = .undetermined ∧
    art55BrokerNameJointLiability.expected .established .undetermined .established = .undetermined ∧
    art55BrokerNameJointLiability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art55_broker_name_joint_liability_provision_article : art55BrokerNameJointLiability.provision.article = .ordinary 55 := by decide

theorem art56_custody_loss_tax_liability_states :
    art56CustodyLossTaxLiability.expected .negated .established .established .established .established .established = .established ∧
    art56CustodyLossTaxLiability.expected .negated .established .established .established .established .negated = .negated ∧
    art56CustodyLossTaxLiability.expected .established .established .established .established .established .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art56_custody_loss_tax_liability_gate_undetermined_witness :
    art56CustodyLossTaxLiability.expected .established .established .undetermined .established .established .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .established .established .established .undetermined .established .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .undetermined .established .established .established .established .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .established .established .established .established .undetermined .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .established .undetermined .established .established .established .established = .undetermined ∧
    art56CustodyLossTaxLiability.expected .undetermined .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art56_custody_loss_tax_liability_provision_article : art56CustodyLossTaxLiability.provision.article = .ordinary 56 := by decide

theorem art57_merger_split_report_and_settlement_states :
    (art57MergerSplitReportAndSettlement.expected .established .established .established .established .established .established).1 = .established ∧ (art57MergerSplitReportAndSettlement.expected .established .established .established .established .established .established).2 = .established ∧
    (art57MergerSplitReportAndSettlement.expected .established .established .negated .established .established .established).1 = .negated ∧ (art57MergerSplitReportAndSettlement.expected .established .established .negated .established .established .established).2 = .established ∧
    (art57MergerSplitReportAndSettlement.expected .established .established .undetermined .established .established .established).1 = .undetermined ∧ (art57MergerSplitReportAndSettlement.expected .established .established .undetermined .established .established .established).2 = .established ∧
    (art57MergerSplitReportAndSettlement.expected .established .established .established .established .established .undetermined).1 = .established ∧ (art57MergerSplitReportAndSettlement.expected .established .established .established .established .established .undetermined).2 = .established := by decide

theorem art57_merger_split_report_and_settlement_components_distinct :
    (art57MergerSplitReportAndSettlement.expected .established .established .established .negated .negated .negated).1 = .established ∧ (art57MergerSplitReportAndSettlement.expected .established .established .established .negated .negated .negated).2 = .negated := by decide

theorem art57_merger_split_report_and_settlement_gate_undetermined_witness :
    (art57MergerSplitReportAndSettlement.expected .established .undetermined .established .established .established .established).1 = .undetermined ∧ (art57MergerSplitReportAndSettlement.expected .established .undetermined .established .established .established .established).2 = .undetermined ∧
    (art57MergerSplitReportAndSettlement.expected .undetermined .established .established .established .established .established).1 = .undetermined ∧ (art57MergerSplitReportAndSettlement.expected .undetermined .established .established .established .established .established).2 = .undetermined ∧
    (art57MergerSplitReportAndSettlement.expected .undetermined .undetermined .established .established .established .established).1 = .undetermined ∧ (art57MergerSplitReportAndSettlement.expected .undetermined .undetermined .established .established .established .established).2 = .undetermined := by decide

theorem art57_merger_split_report_and_settlement_provision_article : art57MergerSplitReportAndSettlement.provision.article = .ordinary 57 := by decide

theorem art57_merger_succession_duty_states :
    art57MergerSuccessionDuty.expected .established .established .established .negated .established = .established ∧
    art57MergerSuccessionDuty.expected .established .established .established .negated .negated = .negated ∧
    art57MergerSuccessionDuty.expected .established .established .established .established .established = .undetermined ∧
    art57MergerSuccessionDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art57_merger_succession_duty_gate_undetermined_witness :
    art57MergerSuccessionDuty.expected .established .established .undetermined .established .established = .undetermined ∧
    art57MergerSuccessionDuty.expected .undetermined .established .established .established .established = .undetermined ∧
    art57MergerSuccessionDuty.expected .established .established .established .undetermined .established = .undetermined ∧
    art57MergerSuccessionDuty.expected .established .undetermined .established .established .established = .undetermined ∧
    art57MergerSuccessionDuty.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art57_merger_succession_duty_provision_article : art57MergerSuccessionDuty.provision.article = .ordinary 57 := by decide

theorem art57_split_joint_liability_states :
    art57SplitJointLiability.expected .established .established .established .negated .established = .established ∧
    art57SplitJointLiability.expected .established .established .established .negated .negated = .negated ∧
    art57SplitJointLiability.expected .established .established .established .established .established = .undetermined ∧
    art57SplitJointLiability.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art57_split_joint_liability_gate_undetermined_witness :
    art57SplitJointLiability.expected .established .established .undetermined .established .established = .undetermined ∧
    art57SplitJointLiability.expected .established .established .established .undetermined .established = .undetermined ∧
    art57SplitJointLiability.expected .undetermined .established .established .established .established = .undetermined ∧
    art57SplitJointLiability.expected .established .undetermined .established .established .established = .undetermined ∧
    art57SplitJointLiability.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art57_split_joint_liability_provision_article : art57SplitJointLiability.provision.article = .ordinary 57 := by decide

theorem art57_supervision_restructuring_report_states :
    art57SupervisionRestructuringReport.expected .established .established .established = .established ∧
    art57SupervisionRestructuringReport.expected .established .established .negated = .negated ∧
    art57SupervisionRestructuringReport.expected .established .established .undetermined = .undetermined := by decide

theorem art57_supervision_restructuring_report_established_iff (supervisionPeriod : FactStatus) (restructuringEvent : FactStatus) (reportToCustoms : FactStatus) :
    art57SupervisionRestructuringReport.expected supervisionPeriod restructuringEvent reportToCustoms = .established ↔ ((supervisionPeriod = .established ∧ restructuringEvent = .established) ∧ reportToCustoms = .established) := by
  cases supervisionPeriod <;> cases restructuringEvent <;> cases reportToCustoms <;> decide

theorem art57_supervision_restructuring_report_negated_iff (supervisionPeriod : FactStatus) (restructuringEvent : FactStatus) (reportToCustoms : FactStatus) :
    art57SupervisionRestructuringReport.expected supervisionPeriod restructuringEvent reportToCustoms = .negated ↔ ((supervisionPeriod = .established ∧ restructuringEvent = .established) ∧ reportToCustoms = .negated) := by
  cases supervisionPeriod <;> cases restructuringEvent <;> cases reportToCustoms <;> decide

theorem art57_supervision_restructuring_report_gate_undetermined_witness :
    art57SupervisionRestructuringReport.expected .established .undetermined .established = .undetermined ∧
    art57SupervisionRestructuringReport.expected .undetermined .established .established = .undetermined ∧
    art57SupervisionRestructuringReport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art57_supervision_restructuring_report_provision_article : art57SupervisionRestructuringReport.provision.article = .ordinary 57 := by decide

theorem art57_restructuring_payment_duty_states :
    art57RestructuringPaymentDuty.expected .established .established .established .established = .established ∧
    art57RestructuringPaymentDuty.expected .established .negated .negated .negated = .negated ∧
    art57RestructuringPaymentDuty.expected .established .negated .negated .undetermined = .undetermined ∧
    art57RestructuringPaymentDuty.expected .established .established .established .undetermined = .established := by decide

theorem art57_restructuring_payment_duty_established_iff (rulesRequirePayment : FactStatus) (taxPaid : FactStatus) (lateFeePaid : FactStatus) (securityProvided : FactStatus) :
    art57RestructuringPaymentDuty.expected rulesRequirePayment taxPaid lateFeePaid securityProvided = .established ↔ (rulesRequirePayment = .established ∧ ((taxPaid = .established ∨ lateFeePaid = .established) ∨ securityProvided = .established)) := by
  cases rulesRequirePayment <;> cases taxPaid <;> cases lateFeePaid <;> cases securityProvided <;> decide

theorem art57_restructuring_payment_duty_gate_undetermined_witness :
    art57RestructuringPaymentDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art57_restructuring_payment_duty_provision_article : art57RestructuringPaymentDuty.provision.article = .ordinary 57 := by decide

theorem art57_preference_continuation_procedure_states :
    art57PreferenceContinuationProcedure.expected .established .established = .established ∧
    art57PreferenceContinuationProcedure.expected .established .negated = .negated ∧
    art57PreferenceContinuationProcedure.expected .established .undetermined = .undetermined := by decide

theorem art57_preference_continuation_procedure_established_iff (rulesAllowContinuation : FactStatus) (taxpayerChangeProcedure : FactStatus) :
    art57PreferenceContinuationProcedure.expected rulesAllowContinuation taxpayerChangeProcedure = .established ↔ (rulesAllowContinuation = .established ∧ taxpayerChangeProcedure = .established) := by
  cases rulesAllowContinuation <;> cases taxpayerChangeProcedure <;> decide

theorem art57_preference_continuation_procedure_negated_iff (rulesAllowContinuation : FactStatus) (taxpayerChangeProcedure : FactStatus) :
    art57PreferenceContinuationProcedure.expected rulesAllowContinuation taxpayerChangeProcedure = .negated ↔ (rulesAllowContinuation = .established ∧ taxpayerChangeProcedure = .negated) := by
  cases rulesAllowContinuation <;> cases taxpayerChangeProcedure <;> decide

theorem art57_preference_continuation_procedure_gate_undetermined_witness :
    art57PreferenceContinuationProcedure.expected .undetermined .established = .undetermined := by decide

theorem art57_preference_continuation_procedure_provision_article : art57PreferenceContinuationProcedure.provision.article = .ordinary 57 := by decide

theorem art57_pre_liquidation_report_duty_states :
    art57PreLiquidationReportDuty.expected .established .established .established = .established ∧
    art57PreLiquidationReportDuty.expected .established .established .negated = .negated ∧
    art57PreLiquidationReportDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art57_pre_liquidation_report_duty_established_iff (unfulfilledOrSupervision : FactStatus) (terminationEvent : FactStatus) (preLiquidationReport : FactStatus) :
    art57PreLiquidationReportDuty.expected unfulfilledOrSupervision terminationEvent preLiquidationReport = .established ↔ ((unfulfilledOrSupervision = .established ∧ terminationEvent = .established) ∧ preLiquidationReport = .established) := by
  cases unfulfilledOrSupervision <;> cases terminationEvent <;> cases preLiquidationReport <;> decide

theorem art57_pre_liquidation_report_duty_negated_iff (unfulfilledOrSupervision : FactStatus) (terminationEvent : FactStatus) (preLiquidationReport : FactStatus) :
    art57PreLiquidationReportDuty.expected unfulfilledOrSupervision terminationEvent preLiquidationReport = .negated ↔ ((unfulfilledOrSupervision = .established ∧ terminationEvent = .established) ∧ preLiquidationReport = .negated) := by
  cases unfulfilledOrSupervision <;> cases terminationEvent <;> cases preLiquidationReport <;> decide

theorem art57_pre_liquidation_report_duty_gate_undetermined_witness :
    art57PreLiquidationReportDuty.expected .established .undetermined .established = .undetermined ∧
    art57PreLiquidationReportDuty.expected .undetermined .established .established = .undetermined ∧
    art57PreLiquidationReportDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art57_pre_liquidation_report_duty_provision_article : art57PreLiquidationReportDuty.provision.article = .ordinary 57 := by decide

theorem art57_customs_clearance_duty_states :
    art57CustomsClearanceDuty.expected .established .established = .established ∧
    art57CustomsClearanceDuty.expected .established .negated = .negated ∧
    art57CustomsClearanceDuty.expected .established .undetermined = .undetermined := by decide

theorem art57_customs_clearance_duty_established_iff (terminationReported : FactStatus) (taxAndLateFeeCleared : FactStatus) :
    art57CustomsClearanceDuty.expected terminationReported taxAndLateFeeCleared = .established ↔ (terminationReported = .established ∧ taxAndLateFeeCleared = .established) := by
  cases terminationReported <;> cases taxAndLateFeeCleared <;> decide

theorem art57_customs_clearance_duty_negated_iff (terminationReported : FactStatus) (taxAndLateFeeCleared : FactStatus) :
    art57CustomsClearanceDuty.expected terminationReported taxAndLateFeeCleared = .negated ↔ (terminationReported = .established ∧ taxAndLateFeeCleared = .negated) := by
  cases terminationReported <;> cases taxAndLateFeeCleared <;> decide

theorem art57_customs_clearance_duty_gate_undetermined_witness :
    art57CustomsClearanceDuty.expected .undetermined .established = .undetermined := by decide

theorem art57_customs_clearance_duty_provision_article : art57CustomsClearanceDuty.provision.article = .ordinary 57 := by decide

theorem art58_priority_over_unsecured_claims_states :
    art58PriorityOverUnsecuredClaims.expected .negated .established = .established ∧
    art58PriorityOverUnsecuredClaims.expected .negated .negated = .negated ∧
    art58PriorityOverUnsecuredClaims.expected .established .established = .undetermined ∧
    art58PriorityOverUnsecuredClaims.expected .established .undetermined = .undetermined := by decide

theorem art58_priority_over_unsecured_claims_established_iff (lawOtherwiseProvides : FactStatus) (priorityOverUnsecured : FactStatus) :
    art58PriorityOverUnsecuredClaims.expected lawOtherwiseProvides priorityOverUnsecured = .established ↔ (lawOtherwiseProvides = .negated ∧ priorityOverUnsecured = .established) := by
  cases lawOtherwiseProvides <;> cases priorityOverUnsecured <;> decide

theorem art58_priority_over_unsecured_claims_negated_iff (lawOtherwiseProvides : FactStatus) (priorityOverUnsecured : FactStatus) :
    art58PriorityOverUnsecuredClaims.expected lawOtherwiseProvides priorityOverUnsecured = .negated ↔ (lawOtherwiseProvides = .negated ∧ priorityOverUnsecured = .negated) := by
  cases lawOtherwiseProvides <;> cases priorityOverUnsecured <;> decide

theorem art58_priority_over_unsecured_claims_gate_undetermined_witness :
    art58PriorityOverUnsecuredClaims.expected .undetermined .established = .undetermined := by decide

theorem art58_priority_over_unsecured_claims_provision_article : art58PriorityOverUnsecuredClaims.provision.article = .ordinary 58 := by decide

theorem art58_priority_over_mortgage_pledge_states :
    art58PriorityOverMortgagePledge.expected .established .established = .established ∧
    art58PriorityOverMortgagePledge.expected .established .negated = .negated ∧
    art58PriorityOverMortgagePledge.expected .established .undetermined = .undetermined := by decide

theorem art58_priority_over_mortgage_pledge_established_iff (arrearsAroseBeforeSecurity : FactStatus) (taxBeforeSecurityEnforced : FactStatus) :
    art58PriorityOverMortgagePledge.expected arrearsAroseBeforeSecurity taxBeforeSecurityEnforced = .established ↔ (arrearsAroseBeforeSecurity = .established ∧ taxBeforeSecurityEnforced = .established) := by
  cases arrearsAroseBeforeSecurity <;> cases taxBeforeSecurityEnforced <;> decide

theorem art58_priority_over_mortgage_pledge_negated_iff (arrearsAroseBeforeSecurity : FactStatus) (taxBeforeSecurityEnforced : FactStatus) :
    art58PriorityOverMortgagePledge.expected arrearsAroseBeforeSecurity taxBeforeSecurityEnforced = .negated ↔ (arrearsAroseBeforeSecurity = .established ∧ taxBeforeSecurityEnforced = .negated) := by
  cases arrearsAroseBeforeSecurity <;> cases taxBeforeSecurityEnforced <;> decide

theorem art58_priority_over_mortgage_pledge_gate_undetermined_witness :
    art58PriorityOverMortgagePledge.expected .undetermined .established = .undetermined := by decide

theorem art58_priority_over_mortgage_pledge_provision_article : art58PriorityOverMortgagePledge.provision.article = .ordinary 58 := by decide

theorem art58_priority_over_penalties_states :
    art58PriorityOverPenalties.expected .established .established .established .established = .established ∧
    art58PriorityOverPenalties.expected .established .established .established .negated = .negated ∧
    art58PriorityOverPenalties.expected .established .established .established .undetermined = .undetermined := by decide

theorem art58_priority_over_penalties_established_iff (taxArrears : FactStatus) (fineOrConfiscation : FactStatus) (propertyInsufficient : FactStatus) (taxPaidFirst : FactStatus) :
    art58PriorityOverPenalties.expected taxArrears fineOrConfiscation propertyInsufficient taxPaidFirst = .established ↔ (((taxArrears = .established ∧ fineOrConfiscation = .established) ∧ propertyInsufficient = .established) ∧ taxPaidFirst = .established) := by
  cases taxArrears <;> cases fineOrConfiscation <;> cases propertyInsufficient <;> cases taxPaidFirst <;> decide

theorem art58_priority_over_penalties_gate_undetermined_witness :
    art58PriorityOverPenalties.expected .established .undetermined .established .established = .undetermined ∧
    art58PriorityOverPenalties.expected .established .established .undetermined .established = .undetermined ∧
    art58PriorityOverPenalties.expected .undetermined .established .established .established = .undetermined ∧
    art58PriorityOverPenalties.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art58_priority_over_penalties_provision_article : art58PriorityOverPenalties.provision.article = .ordinary 58 := by decide

theorem art59_treasury_remittance_duty_states :
    art59TreasuryRemittanceDuty.expected .established .established .established = .established ∧
    art59TreasuryRemittanceDuty.expected .established .established .negated = .negated ∧
    art59TreasuryRemittanceDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art59_treasury_remittance_duty_established_iff (taxOrLateFee : FactStatus) (stateRules : FactStatus) (timelyRemittance : FactStatus) :
    art59TreasuryRemittanceDuty.expected taxOrLateFee stateRules timelyRemittance = .established ↔ ((taxOrLateFee = .established ∧ stateRules = .established) ∧ timelyRemittance = .established) := by
  cases taxOrLateFee <;> cases stateRules <;> cases timelyRemittance <;> decide

theorem art59_treasury_remittance_duty_negated_iff (taxOrLateFee : FactStatus) (stateRules : FactStatus) (timelyRemittance : FactStatus) :
    art59TreasuryRemittanceDuty.expected taxOrLateFee stateRules timelyRemittance = .negated ↔ ((taxOrLateFee = .established ∧ stateRules = .established) ∧ timelyRemittance = .negated) := by
  cases taxOrLateFee <;> cases stateRules <;> cases timelyRemittance <;> decide

theorem art59_treasury_remittance_duty_gate_undetermined_witness :
    art59TreasuryRemittanceDuty.expected .established .undetermined .established = .undetermined ∧
    art59TreasuryRemittanceDuty.expected .undetermined .established .established = .undetermined ∧
    art59TreasuryRemittanceDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art59_treasury_remittance_duty_provision_article : art59TreasuryRemittanceDuty.provision.article = .ordinary 59 := by decide

theorem art59_treasury_refund_procedure_states :
    art59TreasuryRefundProcedure.expected .established .established = .established ∧
    art59TreasuryRefundProcedure.expected .established .negated = .negated ∧
    art59TreasuryRefundProcedure.expected .established .undetermined = .undetermined := by decide

theorem art59_treasury_refund_procedure_established_iff (refundFromTreasury : FactStatus) (treasuryRulesApply : FactStatus) :
    art59TreasuryRefundProcedure.expected refundFromTreasury treasuryRulesApply = .established ↔ (refundFromTreasury = .established ∧ treasuryRulesApply = .established) := by
  cases refundFromTreasury <;> cases treasuryRulesApply <;> decide

theorem art59_treasury_refund_procedure_negated_iff (refundFromTreasury : FactStatus) (treasuryRulesApply : FactStatus) :
    art59TreasuryRefundProcedure.expected refundFromTreasury treasuryRulesApply = .negated ↔ (refundFromTreasury = .established ∧ treasuryRulesApply = .negated) := by
  cases refundFromTreasury <;> cases treasuryRulesApply <;> decide

theorem art59_treasury_refund_procedure_gate_undetermined_witness :
    art59TreasuryRefundProcedure.expected .undetermined .established = .undetermined := by decide

theorem art59_treasury_refund_procedure_provision_article : art59TreasuryRefundProcedure.provision.article = .ordinary 59 := by decide

theorem art60_rmb_calculation_duty_states :
    art60RmbCalculationDuty.expected .established .established = .established ∧
    art60RmbCalculationDuty.expected .established .negated = .negated ∧
    art60RmbCalculationDuty.expected .established .undetermined = .undetermined := by decide

theorem art60_rmb_calculation_duty_established_iff (taxLateFeeInterestEtc : FactStatus) (rmbCalculation : FactStatus) :
    art60RmbCalculationDuty.expected taxLateFeeInterestEtc rmbCalculation = .established ↔ (taxLateFeeInterestEtc = .established ∧ rmbCalculation = .established) := by
  cases taxLateFeeInterestEtc <;> cases rmbCalculation <;> decide

theorem art60_rmb_calculation_duty_negated_iff (taxLateFeeInterestEtc : FactStatus) (rmbCalculation : FactStatus) :
    art60RmbCalculationDuty.expected taxLateFeeInterestEtc rmbCalculation = .negated ↔ (taxLateFeeInterestEtc = .established ∧ rmbCalculation = .negated) := by
  cases taxLateFeeInterestEtc <;> cases rmbCalculation <;> decide

theorem art60_rmb_calculation_duty_gate_undetermined_witness :
    art60RmbCalculationDuty.expected .undetermined .established = .undetermined := by decide

theorem art60_rmb_calculation_duty_provision_article : art60RmbCalculationDuty.provision.article = .ordinary 60 := by decide

theorem art60_foreign_currency_conversion_states :
    art60ForeignCurrencyConversion.expected .established .established .established = .established ∧
    art60ForeignCurrencyConversion.expected .established .established .negated = .negated ∧
    art60ForeignCurrencyConversion.expected .established .established .undetermined = .undetermined := by decide

theorem art60_foreign_currency_conversion_established_iff (foreignCurrencyPricing : FactStatus) (declarationDateRate : FactStatus) (convertedToRmb : FactStatus) :
    art60ForeignCurrencyConversion.expected foreignCurrencyPricing declarationDateRate convertedToRmb = .established ↔ ((foreignCurrencyPricing = .established ∧ declarationDateRate = .established) ∧ convertedToRmb = .established) := by
  cases foreignCurrencyPricing <;> cases declarationDateRate <;> cases convertedToRmb <;> decide

theorem art60_foreign_currency_conversion_negated_iff (foreignCurrencyPricing : FactStatus) (declarationDateRate : FactStatus) (convertedToRmb : FactStatus) :
    art60ForeignCurrencyConversion.expected foreignCurrencyPricing declarationDateRate convertedToRmb = .negated ↔ ((foreignCurrencyPricing = .established ∧ declarationDateRate = .established) ∧ convertedToRmb = .negated) := by
  cases foreignCurrencyPricing <;> cases declarationDateRate <;> cases convertedToRmb <;> decide

theorem art60_foreign_currency_conversion_gate_undetermined_witness :
    art60ForeignCurrencyConversion.expected .established .undetermined .established = .undetermined ∧
    art60ForeignCurrencyConversion.expected .undetermined .established .established = .undetermined ∧
    art60ForeignCurrencyConversion.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art60_foreign_currency_conversion_provision_article : art60ForeignCurrencyConversion.provision.article = .ordinary 60 := by decide

theorem art60_exchange_rate_definition_states :
    art60ExchangeRateDefinition.expected .established .established = .established ∧
    art60ExchangeRateDefinition.expected .established .negated = .negated ∧
    art60ExchangeRateDefinition.expected .established .undetermined = .undetermined := by decide

theorem art60_exchange_rate_definition_established_iff (definitionScope : FactStatus) (midRateDefinedByGacc : FactStatus) :
    art60ExchangeRateDefinition.expected definitionScope midRateDefinedByGacc = .established ↔ (definitionScope = .established ∧ midRateDefinedByGacc = .established) := by
  cases definitionScope <;> cases midRateDefinedByGacc <;> decide

theorem art60_exchange_rate_definition_negated_iff (definitionScope : FactStatus) (midRateDefinedByGacc : FactStatus) :
    art60ExchangeRateDefinition.expected definitionScope midRateDefinedByGacc = .negated ↔ (definitionScope = .established ∧ midRateDefinedByGacc = .negated) := by
  cases definitionScope <;> cases midRateDefinedByGacc <;> decide

theorem art60_exchange_rate_definition_gate_undetermined_witness :
    art60ExchangeRateDefinition.expected .undetermined .established = .undetermined := by decide

theorem art60_exchange_rate_definition_provision_article : art60ExchangeRateDefinition.provision.article = .ordinary 60 := by decide

theorem art61_information_query_power_states :
    art61InformationQueryPower.expected .established .established .established = .established ∧
    art61InformationQueryPower.expected .established .established .negated = .negated ∧
    art61InformationQueryPower.expected .established .established .undetermined = .undetermined := by decide

theorem art61_information_query_power_established_iff (tariffCollectionNeed : FactStatus) (lawfulQuery : FactStatus) (queryOfTaxpayerInfo : FactStatus) :
    art61InformationQueryPower.expected tariffCollectionNeed lawfulQuery queryOfTaxpayerInfo = .established ↔ ((tariffCollectionNeed = .established ∧ lawfulQuery = .established) ∧ queryOfTaxpayerInfo = .established) := by
  cases tariffCollectionNeed <;> cases lawfulQuery <;> cases queryOfTaxpayerInfo <;> decide

theorem art61_information_query_power_negated_iff (tariffCollectionNeed : FactStatus) (lawfulQuery : FactStatus) (queryOfTaxpayerInfo : FactStatus) :
    art61InformationQueryPower.expected tariffCollectionNeed lawfulQuery queryOfTaxpayerInfo = .negated ↔ ((tariffCollectionNeed = .established ∧ lawfulQuery = .established) ∧ queryOfTaxpayerInfo = .negated) := by
  cases tariffCollectionNeed <;> cases lawfulQuery <;> cases queryOfTaxpayerInfo <;> decide

theorem art61_information_query_power_gate_undetermined_witness :
    art61InformationQueryPower.expected .established .undetermined .established = .undetermined ∧
    art61InformationQueryPower.expected .undetermined .established .established = .undetermined ∧
    art61InformationQueryPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art61_information_query_power_provision_article : art61InformationQueryPower.provision.article = .ordinary 61 := by decide

theorem art61_assistance_duty_states :
    art61AssistanceDuty.expected .established .established = .established ∧
    art61AssistanceDuty.expected .established .negated = .negated ∧
    art61AssistanceDuty.expected .established .undetermined = .undetermined := by decide

theorem art61_assistance_duty_established_iff (withinCompetence : FactStatus) (assistanceAndCooperation : FactStatus) :
    art61AssistanceDuty.expected withinCompetence assistanceAndCooperation = .established ↔ (withinCompetence = .established ∧ assistanceAndCooperation = .established) := by
  cases withinCompetence <;> cases assistanceAndCooperation <;> decide

theorem art61_assistance_duty_negated_iff (withinCompetence : FactStatus) (assistanceAndCooperation : FactStatus) :
    art61AssistanceDuty.expected withinCompetence assistanceAndCooperation = .negated ↔ (withinCompetence = .established ∧ assistanceAndCooperation = .negated) := by
  cases withinCompetence <;> cases assistanceAndCooperation <;> decide

theorem art61_assistance_duty_gate_undetermined_witness :
    art61AssistanceDuty.expected .undetermined .established = .undetermined := by decide

theorem art61_assistance_duty_provision_article : art61AssistanceDuty.provision.article = .ordinary 61 := by decide

theorem art61_purpose_limitation_states :
    art61PurposeLimitation.expected .established .established = .established ∧
    art61PurposeLimitation.expected .established .negated = .negated ∧
    art61PurposeLimitation.expected .established .undetermined = .undetermined := by decide

theorem art61_purpose_limitation_established_iff (customsObtainedInfo : FactStatus) (tariffPurposeOnly : FactStatus) :
    art61PurposeLimitation.expected customsObtainedInfo tariffPurposeOnly = .established ↔ (customsObtainedInfo = .established ∧ tariffPurposeOnly = .established) := by
  cases customsObtainedInfo <;> cases tariffPurposeOnly <;> decide

theorem art61_purpose_limitation_negated_iff (customsObtainedInfo : FactStatus) (tariffPurposeOnly : FactStatus) :
    art61PurposeLimitation.expected customsObtainedInfo tariffPurposeOnly = .negated ↔ (customsObtainedInfo = .established ∧ tariffPurposeOnly = .negated) := by
  cases customsObtainedInfo <;> cases tariffPurposeOnly <;> decide

theorem art61_purpose_limitation_gate_undetermined_witness :
    art61PurposeLimitation.expected .undetermined .established = .undetermined := by decide

theorem art61_purpose_limitation_provision_article : art61PurposeLimitation.provision.article = .ordinary 61 := by decide

theorem art62_warning_and_fine_states :
    (art62WarningAndFine.expected .established .established .established .established).1 = .established ∧ (art62WarningAndFine.expected .established .established .established .established).2 = .established ∧
    (art62WarningAndFine.expected .established .established .negated .established).1 = .negated ∧ (art62WarningAndFine.expected .established .established .negated .established).2 = .established ∧
    (art62WarningAndFine.expected .established .established .undetermined .established).1 = .undetermined ∧ (art62WarningAndFine.expected .established .established .undetermined .established).2 = .established ∧
    (art62WarningAndFine.expected .established .established .established .undetermined).1 = .established ∧ (art62WarningAndFine.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art62_warning_and_fine_components_distinct :
    (art62WarningAndFine.expected .established .established .established .negated).1 = .established ∧ (art62WarningAndFine.expected .established .established .established .negated).2 = .negated := by decide

theorem art62_warning_and_fine_gate_undetermined_witness :
    (art62WarningAndFine.expected .undetermined .established .established .established).1 = .undetermined ∧ (art62WarningAndFine.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art62WarningAndFine.expected .established .undetermined .established .established).1 = .established ∧ (art62WarningAndFine.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art62WarningAndFine.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art62WarningAndFine.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art62_warning_and_fine_provision_article : art62WarningAndFine.provision.article = .ordinary 62 := by decide

theorem art63_evasion_of_recovery_fine_states :
    art63EvasionOfRecoveryFine.expected .established .established .established .established = .established ∧
    art63EvasionOfRecoveryFine.expected .established .established .established .negated = .negated ∧
    art63EvasionOfRecoveryFine.expected .established .established .established .undetermined = .undetermined := by decide

theorem art63_evasion_of_recovery_fine_established_iff (taxArrears : FactStatus) (transferOrConcealment : FactStatus) (obstructedRecovery : FactStatus) (recoveryAndFine : FactStatus) :
    art63EvasionOfRecoveryFine.expected taxArrears transferOrConcealment obstructedRecovery recoveryAndFine = .established ↔ (((taxArrears = .established ∧ transferOrConcealment = .established) ∧ obstructedRecovery = .established) ∧ recoveryAndFine = .established) := by
  cases taxArrears <;> cases transferOrConcealment <;> cases obstructedRecovery <;> cases recoveryAndFine <;> decide

theorem art63_evasion_of_recovery_fine_gate_undetermined_witness :
    art63EvasionOfRecoveryFine.expected .established .established .undetermined .established = .undetermined ∧
    art63EvasionOfRecoveryFine.expected .undetermined .established .established .established = .undetermined ∧
    art63EvasionOfRecoveryFine.expected .established .undetermined .established .established = .undetermined ∧
    art63EvasionOfRecoveryFine.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art63_evasion_of_recovery_fine_provision_article : art63EvasionOfRecoveryFine.provision.article = .ordinary 63 := by decide

theorem art64_withholding_agent_fine_states :
    (art64WithholdingAgentFine.expected .established .established .established).1 = .established ∧ (art64WithholdingAgentFine.expected .established .established .established).2 = .established ∧
    (art64WithholdingAgentFine.expected .established .negated .established).1 = .negated ∧ (art64WithholdingAgentFine.expected .established .negated .established).2 = .established ∧
    (art64WithholdingAgentFine.expected .established .undetermined .established).1 = .undetermined ∧ (art64WithholdingAgentFine.expected .established .undetermined .established).2 = .established ∧
    (art64WithholdingAgentFine.expected .established .established .undetermined).1 = .established ∧ (art64WithholdingAgentFine.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art64_withholding_agent_fine_components_distinct :
    (art64WithholdingAgentFine.expected .established .established .negated).1 = .established ∧ (art64WithholdingAgentFine.expected .established .established .negated).2 = .negated := by decide

theorem art64_withholding_agent_fine_gate_undetermined_witness :
    (art64WithholdingAgentFine.expected .undetermined .established .established).1 = .undetermined ∧ (art64WithholdingAgentFine.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art64_withholding_agent_fine_provision_article : art64WithholdingAgentFine.provision.article = .ordinary 64 := by decide

theorem art65_residual_penalty_referral_states :
    art65ResidualPenaltyReferral.expected .established .established .established = .established ∧
    art65ResidualPenaltyReferral.expected .established .established .negated = .negated ∧
    art65ResidualPenaltyReferral.expected .established .established .undetermined = .undetermined := by decide

theorem art65_residual_penalty_referral_established_iff (outsideArticles62To64 : FactStatus) (otherViolation : FactStatus) (penaltyUnderCustomsLaw : FactStatus) :
    art65ResidualPenaltyReferral.expected outsideArticles62To64 otherViolation penaltyUnderCustomsLaw = .established ↔ ((outsideArticles62To64 = .established ∧ otherViolation = .established) ∧ penaltyUnderCustomsLaw = .established) := by
  cases outsideArticles62To64 <;> cases otherViolation <;> cases penaltyUnderCustomsLaw <;> decide

theorem art65_residual_penalty_referral_negated_iff (outsideArticles62To64 : FactStatus) (otherViolation : FactStatus) (penaltyUnderCustomsLaw : FactStatus) :
    art65ResidualPenaltyReferral.expected outsideArticles62To64 otherViolation penaltyUnderCustomsLaw = .negated ↔ ((outsideArticles62To64 = .established ∧ otherViolation = .established) ∧ penaltyUnderCustomsLaw = .negated) := by
  cases outsideArticles62To64 <;> cases otherViolation <;> cases penaltyUnderCustomsLaw <;> decide

theorem art65_residual_penalty_referral_gate_undetermined_witness :
    art65ResidualPenaltyReferral.expected .established .undetermined .established = .undetermined ∧
    art65ResidualPenaltyReferral.expected .undetermined .established .established = .undetermined ∧
    art65ResidualPenaltyReferral.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art65_residual_penalty_referral_provision_article : art65ResidualPenaltyReferral.provision.article = .ordinary 65 := by decide

end CnLaw.Semantics.Economic.CustomsDuty.RefundPriorityAndLiability
