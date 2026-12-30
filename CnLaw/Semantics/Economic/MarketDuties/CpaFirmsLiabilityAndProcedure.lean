import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国注册会计师法》第25—46条 · 会计师事务所、注册会计师协会、法律责任与附则
1993-10-31 第八届全国人民代表大会常务委员会第四次会议通过，1994-01-01 施行；
2014-08-31 第十二届全国人民代表大会常务委员会第十次会议《关于修改〈中华人民共和国保险法〉等五部法律的决定》
第一次修正（主席令第十四号，自公布之日起施行；本版 edition 与 effective 均为 2014-08-31），共7章46条。
该次修正将第25条第1款改为「设立会计师事务所，由省、自治区、直辖市人民政府财政部门批准」，
并将第44条改为外国人考试注册按互惠原则办理与外国会计师事务所临时业务须经批准两款；
旧版第25条「国务院财政部门或者省、自治区、直辖市人民政府财政部门」的主体表述不混入本模型。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S017（i_36—i_65 对应 s_25—s_46）
及 corpus/national/cn_05_017/articles 逐条双向核对；本次为 2014 年修正后现行文本，
与 2026-06-26 第二次修正、共 60 条且条号体系不同的 2026 年修正版严格分开，无新旧条号位移混淆。

本模块落入既有权威目录 CnLaw/Semantics/Economic/MarketDuties，覆盖第四章会计师事务所第25—32条
（设立审批与报送文件、三十日决定与备案重新审查、分支机构批准、依法纳税与职业风险基金及职业保险、
受理业务不受区域行业限制及但书、禁止干预、第18—21条转致适用、第22条列举行为对事务所的禁止），
第五章注册会计师协会第33—38条（加入协会、两级章程制定与备案、执业准则批准施行、协会三项支持义务、
年度检查、社会团体法人资格），第六章法律责任第39—42条（事务所与注册会计师罚则分列、刑责转致、
未经批准承办业务罚则、复议与起诉分流、复议决定期限、逾期救济与强制执行申请、赔偿责任），
以及第七章附则第43—46条（注册审计师资格认定与国务院另行规定、外国人互惠原则、外国事务所临时业务批准、
实施条例授权、施行与旧条例废止）。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，授权、批准、认定与「除……外」
作必要条失败关闭，开放列举与兜底由外部事实核定，范围外保持未定。
第26条三十日、第39条罚款倍数、第41条十五日与六十日、第37条年度检查周期、第43条资格认定标准、
第46条施行日期均由外部核定，本模块不硬编码天数、金额、比例或技术清单；
第1—24条总则、考试注册、业务范围和规则不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.MarketDuties.CpaFirmsLiabilityAndProcedure
open CnLaw CnLaw.Organization

/-- 设立会计师事务所，由省、自治区、直辖市人民政府财政部门批准。 -/
@[legal_model] def art25EstablishmentApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 25) "1"
       "设立会计师事务所，由省、自治区、直辖市人民政府财政部门批准。"
     methods := [.literal, .systematic]
     conclusion := "设立会计师事务所，由省、自治区、直辖市人民政府财政部门批准。"
     scopeNote := "「由……批准」为行政许可必要条失败关闭：设立事实与省级人民政府财政部门批准两项合取，批准事实未获确证（未定或明确否定）时输出保持未定，不编码为禁止设立、也不越级认定已获批准；2014-08-31 修正将原「国务院财政部门或者省、自治区、直辖市人民政府财政部门」改为仅省级财政部门，本模型按修正后主体建模，旧版主体不混入。"
     externalFacts := ["是否设立会计师事务所", "是否由省、自治区、直辖市人民政府财政部门批准", "设立会计师事务所的批准是否成立"] },
   fun firmEstablishment provincialFinanceApproval establishmentApproved => if (firmEstablishment).and (provincialFinanceApproval) = .established then establishmentApproved else .undetermined⟩

/-- 申请设立会计师事务所，申请者应当向审批机关报送下列文件： -/
@[legal_model] def art25ApplicationDocuments : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 25) "2"
       "申请设立会计师事务所，申请者应当向审批机关报送下列文件："
     methods := [.literal, .systematic]
     conclusion := "申请设立会计师事务所，申请者应当向审批机关报送下列文件："
     scopeNote := "「应当……报送」为羁束义务恒等映射，以申请设立为必要条失败关闭；第（一）至（七）项文件为法定列举，第（七）项「审批机关要求的其他文件」为开放兜底由外部核定，不臆断穷尽；报送文件的具体格式与份数由外部核定。"
     externalFacts := ["是否申请设立会计师事务所", "申请者是否向审批机关报送法定文件"] },
   fun applicationForEstablishment requiredDocumentsSubmitted => if applicationForEstablishment = .established then requiredDocumentsSubmitted else .undetermined⟩

/-- 审批机关应当自收到申请文件之日起三十日内决定批准或者不批准。 -/
@[legal_model] def art26ThirtyDayDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 26) "1"
       "审批机关应当自收到申请文件之日起三十日内决定批准或者不批准。"
     methods := [.literal, .systematic]
     conclusion := "审批机关应当自收到申请文件之日起三十日内决定批准或者不批准。"
     scopeNote := "「应当……决定批准或者不批准」为羁束义务恒等映射，以收到申请文件为必要条失败关闭；三十日期间及其起算锚点（收到申请文件之日）由外部核定，本模块不硬编码天数或换算为近似日数；「批准或者不批准」为两种合法结论择一，由外部核定，不编码为必须批准。"
     externalFacts := ["审批机关是否收到申请文件", "审批机关是否在法定期间内决定批准或者不批准"] },
   fun applicationFilesReceived decisionWithinThirtyDays => if applicationFilesReceived = .established then decisionWithinThirtyDays else .undetermined⟩

/-- 省、自治区、直辖市人民政府财政部门批准的会计师事务所，应当报国务院财政部门备案。 -/
@[legal_model] def art26FilingAndReexamination : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 26) "2"
       "省、自治区、直辖市人民政府财政部门批准的会计师事务所，应当报国务院财政部门备案。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市人民政府财政部门批准的会计师事务所，应当报国务院财政部门备案。"
     scopeNote := "两分量逐分量锁死：第一分量为省级财政部门批准后报国务院财政部门备案的羁束义务，以批准事实为必要条失败关闭；第二分量为国务院财政部门「发现批准不当」后通知原审批机关重新审查的羁束义务，以批准与发现批准不当两项合取为必要条。备案义务与发现批准不当后的通知义务按主体相对性分列不互推；三十日期间与发现批准不当的认定由外部核定，不硬编码天数；同款后句原文已在中英映射与专题正文披露，本记录引文按镜像逐款引证止于前句。"
     externalFacts := ["省、自治区、直辖市人民政府财政部门是否批准会计师事务所", "是否报国务院财政部门备案", "国务院财政部门是否发现批准不当", "是否通知原审批机关重新审查"] },
   fun approvalByProvincialFinance filingWithStateCouncilFinance improperApprovalFound notifyReexamination => (if approvalByProvincialFinance = .established then filingWithStateCouncilFinance else .undetermined, if (approvalByProvincialFinance).and (improperApprovalFound) = .established then notifyReexamination else .undetermined)⟩

/-- 会计师事务所设立分支机构，须经分支机构所在地的省、自治区、直辖市人民政府财政部门批准。 -/
@[legal_model] def art27BranchApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 27) "1"
       "会计师事务所设立分支机构，须经分支机构所在地的省、自治区、直辖市人民政府财政部门批准。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所设立分支机构，须经分支机构所在地的省、自治区、直辖市人民政府财政部门批准。"
     scopeNote := "「须经……批准」为行政许可必要条失败关闭，设立分支机构与所在地省级财政部门批准两项合取，批准事实未获确证时输出保持未定、不编码为禁止设立分支机构；批准主体为「分支机构所在地的」省级人民政府财政部门，与第25条设立本所的批准主体按条款作用域分列，不合并为同一全局谓词。"
     externalFacts := ["会计师事务所是否设立分支机构", "是否经分支机构所在地的省、自治区、直辖市人民政府财政部门批准", "分支机构设立的批准是否成立"] },
   fun branchEstablishment localProvincialApproval branchApproved => if (branchEstablishment).and (localProvincialApproval) = .established then branchApproved else .undetermined⟩

/-- 会计师事务所依法纳税。 -/
@[legal_model] def art28TaxPayment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 28) "1"
       "会计师事务所依法纳税。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所依法纳税。"
     scopeNote := "「依法纳税」为羁束义务恒等映射，以会计师事务所主体为必要条失败关闭；税种、税率、计税依据与申报程序「依法」由外部核定，本模型不臆造具体税种或数额，也不与第28条第2款职业风险基金、职业保险义务互推。"
     externalFacts := ["是否属会计师事务所纳税主体", "会计师事务所是否依法纳税"] },
   fun firmSubject taxPaymentAccordingToLaw => if firmSubject = .established then taxPaymentAccordingToLaw else .undetermined⟩

/-- 会计师事务所按照国务院财政部门的规定建立职业风险基金，办理职业保险。 -/
@[legal_model] def art28RiskFundAndInsurance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 28) "2"
       "会计师事务所按照国务院财政部门的规定建立职业风险基金，办理职业保险。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所按照国务院财政部门的规定建立职业风险基金，办理职业保险。"
     scopeNote := "「按照国务院财政部门的规定」为必要条失败关闭，规定内容由外部核定不臆造；建立职业风险基金与办理职业保险为两项并列羁束义务，以合取表达、negated 主导，二者不互推、不合并为单一义务；基金计提比例与保险险种由外部核定。"
     externalFacts := ["国务院财政部门是否已有相应规定", "会计师事务所是否建立职业风险基金", "会计师事务所是否办理职业保险"] },
   fun financeDeptRules riskFundEstablished professionalInsurancePurchased => if financeDeptRules = .established then (riskFundEstablished).and (professionalInsurancePurchased) else .undetermined⟩

/-- 会计师事务所受理业务，不受行政区域、行业的限制；但是，法律、行政法规另有规定的除外。 -/
@[legal_model] def art29NoRegionalLimit : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 29) "1"
       "会计师事务所受理业务，不受行政区域、行业的限制；但是，法律、行政法规另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所受理业务，不受行政区域、行业的限制；但是，法律、行政法规另有规定的除外。"
     scopeNote := "「但是，法律、行政法规另有规定的除外」但书以该除外事实的否定为必要条：受理业务与不存在另有规定两项合取失败关闭；除外事实未定时整体保持未定，不越级认定不受限制、也不倒推为受限制；不受行政区域与行业限制为权利性恒等映射，不推导为必须跨区域承揽的义务；「法律、行政法规另有规定」的范围由外部核定。"
     externalFacts := ["会计师事务所是否受理业务", "法律、行政法规是否另有规定", "受理业务是否不受行政区域、行业的限制"] },
   fun businessAcceptance otherLawProvidesOtherwise noRegionalOrSectorLimit => if (businessAcceptance).and ((otherLawProvidesOtherwise).not) = .established then noRegionalOrSectorLimit else .undetermined⟩

/-- 委托人委托会计师事务所办理业务，任何单位和个人不得干预。 -/
@[legal_model] def art30NoInterference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 30) "1"
       "委托人委托会计师事务所办理业务，任何单位和个人不得干预。"
     methods := [.literal, .systematic]
     conclusion := "委托人委托会计师事务所办理业务，任何单位和个人不得干预。"
     scopeNote := "「不得干预」为禁止规范恒等映射，以被禁止的干预事实成立为触发取 established，不以 .not 倒置造成「无干预事实反而禁止成立」；「委托人委托会计师事务所办理业务」为必要条失败关闭；「任何单位和个人」的主体范围与干预方式由外部核定，不臆断穷尽。"
     externalFacts := ["委托人是否委托会计师事务所办理业务", "任何单位和个人是否干预", "第30条禁止干预规范是否因干预事实成立而触发"] },
   fun clientEntrustment interferenceByAnyParty prohibitionTriggered => if (clientEntrustment).and (interferenceByAnyParty) = .established then prohibitionTriggered else .undetermined⟩

/-- 本法第十八条至第二十一条的规定，适用于会计师事务所。 -/
@[legal_model] def art31ReferralToFirms : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 31) "1"
       "本法第十八条至第二十一条的规定，适用于会计师事务所。"
     methods := [.literal, .systematic]
     conclusion := "本法第十八条至第二十一条的规定，适用于会计师事务所。"
     scopeNote := "「适用于会计师事务所」为转致链接恒等映射，以第十八条至第二十一条规定的适用范围为必要条失败关闭；本模型只锁定适用范围向会计师事务所的扩张，不重造第十八条至第二十一条的实体义务，也不据转致推断会计师事务所成为注册会计师或产生新的实体责任。"
     externalFacts := ["是否属本法第十八条至第二十一条规定的适用范围", "第十八条至第二十一条的规定是否适用于会计师事务所"] },
   fun referralScope firmApplication => if referralScope = .established then firmApplication else .undetermined⟩

/-- 会计师事务所不得有本法第二十二条第（一）项至第（四）项、第（六）项、第（七）项所列的行为。 -/
@[legal_model] def art32FirmProhibitions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 32) "1"
       "会计师事务所不得有本法第二十二条第（一）项至第（四）项、第（六）项、第（七）项所列的行为。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所不得有本法第二十二条第（一）项至第（四）项、第（六）项、第（七）项所列的行为。"
     scopeNote := "「不得有……所列的行为」为禁止规范恒等映射，以所列行为成立为触发取 established，不以 .not 倒置；事务所主体与第22条第（一）至（四）、（六）、（七）项六类列举行为合取失败关闭，六项由外部核定，第（五）项未在转致列举内不擅自补入；与第22条对注册会计师的禁止规范按主体相对性分列。"
     externalFacts := ["是否属会计师事务所的行为范围", "是否有第22条第（一）至（四）、（六）、（七）项所列行为之一", "第32条禁止规范是否因所列行为成立而触发"] },
   fun firmScope oneOfSixEnumeratedActs prohibitionTriggered => if (firmScope).and (oneOfSixEnumeratedActs) = .established then prohibitionTriggered else .undetermined⟩

/-- 注册会计师应当加入注册会计师协会。 -/
@[legal_model] def art33JoinInstitute : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 33) "1"
       "注册会计师应当加入注册会计师协会。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师应当加入注册会计师协会。"
     scopeNote := "「应当加入」为羁束义务恒等映射，以注册会计师身份为必要条失败关闭；协会层级、入会程序与会员权利义务由外部核定，不与第34条章程制定权或第37条年度检查互推。"
     externalFacts := ["是否属注册会计师", "注册会计师是否加入注册会计师协会"] },
   fun cpaStatus membershipInInstitute => if cpaStatus = .established then membershipInInstitute else .undetermined⟩

/-- 中国注册会计师协会的章程由全国会员代表大会制定，并报国务院财政部门备案； -/
@[legal_model] def art34CharterFormulation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 34) "1"
       "中国注册会计师协会的章程由全国会员代表大会制定，并报国务院财政部门备案；"
     methods := [.literal, .systematic]
     conclusion := "中国注册会计师协会的章程由全国会员代表大会制定，并报国务院财政部门备案；"
     scopeNote := "两分量逐分量锁死、按主体相对性分列：第一分量为中国注册会计师协会章程由全国会员代表大会制定并报国务院财政部门备案，第二分量为省、自治区、直辖市注册会计师协会章程由同级会员代表大会制定并报同级人民政府财政部门备案；各分量内制定与备案为合取、negated 主导，两级协会的制定主体与备案层级不合并为单一全局谓词，也不互推；同款后句原文已在中英映射与专题正文披露。"
     externalFacts := ["中国注册会计师协会章程是否由全国会员代表大会制定", "中国注册会计师协会章程是否报国务院财政部门备案", "省级注册会计师协会章程是否由省级会员代表大会制定", "省级注册会计师协会章程是否报省级人民政府财政部门备案"] },
   fun nationalCongressFormulatesCharter filedWithStateCouncilFinance provincialCongressFormulatesCharter filedWithProvincialFinance => ((nationalCongressFormulatesCharter).and (filedWithStateCouncilFinance), (provincialCongressFormulatesCharter).and (filedWithProvincialFinance))⟩

/-- 中国注册会计师协会依法拟订注册会计师执业准则、规则，报国务院财政部门批准后施行。 -/
@[legal_model] def art35StandardsApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 35) "1"
       "中国注册会计师协会依法拟订注册会计师执业准则、规则，报国务院财政部门批准后施行。"
     methods := [.literal, .systematic]
     conclusion := "中国注册会计师协会依法拟订注册会计师执业准则、规则，报国务院财政部门批准后施行。"
     scopeNote := "「报……批准后施行」为必要条失败关闭：拟订与国务院财政部门批准两项合取，批准事实未获确证时保持未定、不越级认定准则已施行；「依法拟订」为法定职权恒等映射，执业准则、规则的具体内容由外部核定不臆造，不把批准衍化为协会的羁束义务或把拟订衍化为批准。"
     externalFacts := ["中国注册会计师协会是否依法拟订执业准则、规则", "是否报国务院财政部门批准", "执业准则、规则是否施行"] },
   fun draftingByNationalInstitute approvalByStateCouncilFinance standardsTakeEffect => if (draftingByNationalInstitute).and (approvalByStateCouncilFinance) = .established then standardsTakeEffect else .undetermined⟩

/-- 注册会计师协会应当支持注册会计师依法执行业务，维护其合法权益，向有关方面反映其意见和建议。 -/
@[legal_model] def art36InstituteSupportDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 36) "1"
       "注册会计师协会应当支持注册会计师依法执行业务，维护其合法权益，向有关方面反映其意见和建议。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师协会应当支持注册会计师依法执行业务，维护其合法权益，向有关方面反映其意见和建议。"
     scopeNote := "三项「应当」并列羁束义务以两层合取表达、negated 主导（明确否定优先于未定）：无明确否定且至少一项未定时整体为未定，任一项明确否定即主导整体；三项义务不互推、不合并为单一义务；「依法执行业务」「合法权益」「有关方面」的范围由外部核定，协会履行方式不臆造。"
     externalFacts := ["注册会计师协会是否支持注册会计师依法执行业务", "注册会计师协会是否维护注册会计师合法权益", "注册会计师协会是否向有关方面反映其意见和建议"] },
   fun supportLawfulPractice protectLegitimateRights reflectOpinions => ((supportLawfulPractice).and (protectLegitimateRights)).and (reflectOpinions)⟩

/-- 注册会计师协会应当对注册会计师的任职资格和执业情况进行年度检查。 -/
@[legal_model] def art37AnnualInspection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 37) "1"
       "注册会计师协会应当对注册会计师的任职资格和执业情况进行年度检查。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师协会应当对注册会计师的任职资格和执业情况进行年度检查。"
     scopeNote := "「应当……进行年度检查」为羁束义务恒等映射，以注册会计师任职资格和执业情况为必要条失败关闭；「年度」周期、检查项目与结论效力由外部核定，本模型不硬编码天数或换算为近似日数，不与第35条准则批准或第36条支持义务互推。"
     externalFacts := ["是否属注册会计师的任职资格和执业情况", "注册会计师协会是否进行年度检查"] },
   fun cpaQualificationAndPractice annualInspectionConducted => if cpaQualificationAndPractice = .established then annualInspectionConducted else .undetermined⟩

/-- 注册会计师协会依法取得社会团体法人资格。 -/
@[legal_model] def art38LegalPersonStatus : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 38) "1"
       "注册会计师协会依法取得社会团体法人资格。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师协会依法取得社会团体法人资格。"
     scopeNote := "「依法取得社会团体法人资格」为效力性恒等映射，以依法设立为必要条失败关闭；法人资格的登记程序、权利能力与「依法」所援引的规范由外部核定，不推导为协会可免受监督或可从事任意业务。"
     externalFacts := ["注册会计师协会是否依法设立", "注册会计师协会是否取得社会团体法人资格"] },
   fun instituteEstablishedAccordingToLaw socialOrganizationLegalPersonStatus => if instituteEstablishedAccordingToLaw = .established then socialOrganizationLegalPersonStatus else .undetermined⟩

/-- 会计师事务所违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款；情节严重的，并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。 -/
@[legal_model] def art39FirmPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 39) "1"
       "会计师事务所违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款；情节严重的，并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款；情节严重的，并可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销。"
     scopeNote := "两分量逐分量锁死：第一分量为事务所违反第20、21条后由省级以上人民政府财政部门给予警告、没收违法所得的基础处罚，第二分量为「情节严重的，并可以」暂停经营业务或者予以撤销的裁量加重措施，以违反事实与情节严重两项合取为必要条失败关闭；「可以并处违法所得一倍以上五倍以下的罚款」与「可以由……暂停……或者予以撤销」均为裁量授权，不推导为必须并处或必须暂停、撤销；罚款倍数、情节严重认定与暂停或撤销的择一由外部核定，不硬编码金额或比例；处罚主体为省级以上人民政府财政部门，与第39条第2款对注册会计师的处罚按主体相对性分列。"
     externalFacts := ["会计师事务所是否违反第20、21条规定", "是否由省级以上人民政府财政部门给予警告并没收违法所得", "是否情节严重", "是否可以由省级以上人民政府财政部门暂停其经营业务或者予以撤销"] },
   fun firmViolatedArts20Or21 warningAndConfiscation seriousCircumstances suspensionOrRevocation => (if firmViolatedArts20Or21 = .established then warningAndConfiscation else .undetermined, if (firmViolatedArts20Or21).and (seriousCircumstances) = .established then suspensionOrRevocation else .undetermined)⟩

/-- 注册会计师违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告；情节严重的，可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。 -/
@[legal_model] def art39CpaPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 39) "2"
       "注册会计师违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告；情节严重的，可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师违反本法第二十条、第二十一条规定的，由省级以上人民政府财政部门给予警告；情节严重的，可以由省级以上人民政府财政部门暂停其执行业务或者吊销注册会计师证书。"
     scopeNote := "两分量逐分量锁死：第一分量为注册会计师违反第20、21条后给予警告，第二分量为情节严重时可以暂停执行业务或者吊销注册会计师证书的裁量加重措施，以违反事实与情节严重两项合取为必要条失败关闭；「可以」为裁量授权不推导为必须吊销；与第39条第1款对会计师事务所的处罚按主体相对性分列不互推，暂停执行业务与吊销证书的择一由外部核定。"
     externalFacts := ["注册会计师是否违反第20、21条规定", "是否由省级以上人民政府财政部门给予警告", "是否情节严重", "是否可以暂停其执行业务或者吊销注册会计师证书"] },
   fun cpaViolatedArts20Or21 warning seriousCircumstances suspensionOrCertificateRevocation => (if cpaViolatedArts20Or21 = .established then warning else .undetermined, if (cpaViolatedArts20Or21).and (seriousCircumstances) = .established then suspensionOrCertificateRevocation else .undetermined)⟩

/-- 会计师事务所、注册会计师违反本法第二十条、第二十一条的规定，故意出具虚假的审计报告、验资报告，构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art39CriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 39) "3"
       "会计师事务所、注册会计师违反本法第二十条、第二十一条的规定，故意出具虚假的审计报告、验资报告，构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所、注册会计师违反本法第二十条、第二十一条的规定，故意出具虚假的审计报告、验资报告，构成犯罪的，依法追究刑事责任。"
     scopeNote := "违反第20、21条规定、故意出具虚假审计报告或验资报告、构成犯罪三项合取失败关闭，任一必要条未获确证时输出保持未定、不越级认定刑事追责；「依法追究刑事责任」为转致链接恒等映射，罪名、构成要件与刑罚由刑法外部核定，本模型不臆造实体刑事责任、不据转致推断立法瑕疵。"
     externalFacts := ["会计师事务所、注册会计师是否违反第20、21条的规定", "是否故意出具虚假的审计报告、验资报告", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun violatedArts20Or21 intentionallyIssuedFalseReport constitutesCrime criminalLiabilityPursued => if ((violatedArts20Or21).and (intentionallyIssuedFalseReport)).and (constitutesCrime) = .established then criminalLiabilityPursued else .undetermined⟩

/-- 对未经批准承办本法第十四条规定的注册会计师业务的单位，由省级以上人民政府财政部门责令其停止违法活动，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款。 -/
@[legal_model] def art40UnapprovedPracticePenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 40) "1"
       "对未经批准承办本法第十四条规定的注册会计师业务的单位，由省级以上人民政府财政部门责令其停止违法活动，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "对未经批准承办本法第十四条规定的注册会计师业务的单位，由省级以上人民政府财政部门责令其停止违法活动，没收违法所得，可以并处违法所得一倍以上五倍以下的罚款。"
     scopeNote := "「未经批准」与「承办第14条规定的注册会计师业务」两项合取失败关闭，任一必要条未定不越级认定处罚；「可以并处违法所得一倍以上五倍以下的罚款」为裁量授权不推导为必须并罚；责令停止违法活动与没收违法所得为羁束性措施，罚款倍数与违法所得数额由外部核定，不硬编码金额或比例；处罚主体为省级以上人民政府财政部门。"
     externalFacts := ["是否属未经批准的单位", "是否承办本法第14条规定的注册会计师业务", "是否由省级以上人民政府财政部门责令停止违法活动、没收违法所得"] },
   fun unitWithoutApproval undertookArt14Business orderToStopAndConfiscation => if (unitWithoutApproval).and (undertookArt14Business) = .established then orderToStopAndConfiscation else .undetermined⟩

/-- 当事人对行政处罚决定不服的，可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚决定通知之日起十五日内直接向人民法院起诉。 -/
@[legal_model] def art41ReconsiderationOrLitigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 41) "1"
       "当事人对行政处罚决定不服的，可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚决定通知之日起十五日内直接向人民法院起诉。"
     methods := [.literal, .systematic]
     conclusion := "当事人对行政处罚决定不服的，可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚决定通知之日起十五日内直接向人民法院起诉。"
     scopeNote := "「也可以……也可以……」为两条救济途径择一析取、established 主导，均为权利性裁量授权，不编码为必须先行复议或必须起诉；「对行政处罚决定不服」为必要条失败关闭；十五日期间与「接到处罚通知之日」「接到处罚决定通知之日」两个起算锚点由外部核定，本模型不硬编码天数，与第41条第2款复议决定后的起诉权分列。"
     externalFacts := ["当事人是否对行政处罚决定不服", "是否向作出处罚决定的机关的上一级机关申请复议", "是否直接向人民法院起诉"] },
   fun dissatisfiedWithPenalty applyReconsideration fileLawsuitDirectly => if dissatisfiedWithPenalty = .established then (applyReconsideration).or (fileLawsuitDirectly) else .undetermined⟩

/-- 复议机关应当在接到复议申请之日起六十日内作出复议决定。 -/
@[legal_model] def art41ReconsiderationDecision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 41) "2"
       "复议机关应当在接到复议申请之日起六十日内作出复议决定。"
     methods := [.literal, .systematic]
     conclusion := "复议机关应当在接到复议申请之日起六十日内作出复议决定。"
     scopeNote := "「应当……作出复议决定」为羁束义务恒等映射，以接到复议申请为必要条失败关闭；六十日期间及其起算锚点（接到复议申请之日）由外部核定，本模型不硬编码天数或近似换算，与第41条第2款后段「复议机关逾期不作出复议决定」的救济分流分列。"
     externalFacts := ["复议机关是否接到复议申请", "复议机关是否在法定期间内作出复议决定"] },
   fun reconsiderationApplicationReceived decisionWithinSixtyDays => if reconsiderationApplicationReceived = .established then decisionWithinSixtyDays else .undetermined⟩

/-- 当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉。复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。 -/
@[legal_model] def art41PostDecisionLitigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 41) "2"
       "当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉。复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。"
     methods := [.literal, .systematic]
     conclusion := "当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉。复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。"
     scopeNote := "两分量逐分量锁死、按触发条件相对性分列：第一分量为「对复议决定不服」时十五日内向人民法院起诉，第二分量为「复议机关逾期不作出复议决定」时复议期满之日起十五日内向人民法院起诉；两条触发各自失败关闭、不互推、不合并为同一条件；十五日期间与两个起算锚点（接到复议决定之日／复议期满之日）由外部核定，不硬编码天数。"
     externalFacts := ["当事人是否对复议决定不服", "复议机关是否逾期不作出复议决定", "是否在接到复议决定之日起十五日内向人民法院起诉", "是否在复议期满之日起十五日内向人民法院起诉"] },
   fun dissatisfiedWithReconsiderationDecision reviewAuthorityOverdue fileLawsuitAfterDecision fileLawsuitAfterExpiry => (if dissatisfiedWithReconsiderationDecision = .established then fileLawsuitAfterDecision else .undetermined, if reviewAuthorityOverdue = .established then fileLawsuitAfterExpiry else .undetermined)⟩

/-- 当事人逾期不申请复议，也不向人民法院起诉，又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。 -/
@[legal_model] def art41CompulsoryEnforcement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 41) "3"
       "当事人逾期不申请复议，也不向人民法院起诉，又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。"
     methods := [.literal, .systematic]
     conclusion := "当事人逾期不申请复议，也不向人民法院起诉，又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。"
     scopeNote := "「逾期不申请复议」「也不向人民法院起诉」「又不履行处罚决定」三项事实以合取为必要条失败关闭，任一事实未定不越级认定可申请强制执行；「可以申请人民法院强制执行」为裁量授权恒等映射，不推导为必须申请，也不推导为法院必然准予执行；「逾期」的期间与起算由外部核定，不硬编码天数。"
     externalFacts := ["当事人是否逾期不申请复议", "当事人是否也不向人民法院起诉", "当事人是否又不履行处罚决定", "作出处罚决定的机关是否申请人民法院强制执行"] },
   fun noReconsiderationApplied noLawsuitFiled penaltyNotPerformed applyForCourtEnforcement => if ((noReconsiderationApplied).and (noLawsuitFiled)).and (penaltyNotPerformed) = .established then applyForCourtEnforcement else .undetermined⟩

/-- 会计师事务所违反本法规定，给委托人、其他利害关系人造成损失的，应当依法承担赔偿责任。 -/
@[legal_model] def art42CompensationLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 42) "1"
       "会计师事务所违反本法规定，给委托人、其他利害关系人造成损失的，应当依法承担赔偿责任。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所违反本法规定，给委托人、其他利害关系人造成损失的，应当依法承担赔偿责任。"
     scopeNote := "「违反本法规定」与「给委托人、其他利害关系人造成损失」两项合取失败关闭；「应当依法承担赔偿责任」为羁束义务恒等映射，不推导为自动确定的赔偿数额；赔偿责任范围、归责原则、因果关系与数额「依法」由外部核定，委托人与其他利害关系人的范围由外部核定，不臆断穷尽。"
     externalFacts := ["会计师事务所是否违反本法规定", "是否给委托人、其他利害关系人造成损失", "会计师事务所是否依法承担赔偿责任"] },
   fun firmViolatedLaw causedLossToClientOrInterestedParty shallBearCompensation => if (firmViolatedLaw).and (causedLossToClientOrInterestedParty) = .established then shallBearCompensation else .undetermined⟩

/-- 在审计事务所工作的注册审计师，经认定为具有注册会计师资格的，可以执行本法规定的业务，其资格认定和对其监督、指导、管理的办法由国务院另行规定。 -/
@[legal_model] def art43RegisteredAuditorPractice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 43) "1"
       "在审计事务所工作的注册审计师，经认定为具有注册会计师资格的，可以执行本法规定的业务，其资格认定和对其监督、指导、管理的办法由国务院另行规定。"
     methods := [.literal, .systematic]
     conclusion := "在审计事务所工作的注册审计师，经认定为具有注册会计师资格的，可以执行本法规定的业务，其资格认定和对其监督、指导、管理的办法由国务院另行规定。"
     scopeNote := "两分量逐分量锁死：第一分量为「在审计事务所工作」与「经认定为具有注册会计师资格」两项合取失败关闭后的「可以执行本法规定的业务」裁量授权恒等映射，不推导为必须执行业务的义务；第二分量为资格认定及监督、指导、管理办法由国务院另行规定的授权转致，办法内容恒由外部核定、不臆造；资格认定的具体标准与业务范围由外部核定。"
     externalFacts := ["是否属在审计事务所工作的注册审计师", "是否经认定为具有注册会计师资格", "是否可以执行本法规定的业务", "资格认定和监督、指导、管理办法是否由国务院另行规定"] },
   fun registeredAuditorInAuditFirm recognizedAsCpaQualified mayPerformLawBusiness stateCouncilSeparateRules => (if (registeredAuditorInAuditFirm).and (recognizedAsCpaQualified) = .established then mayPerformLawBusiness else .undetermined, if registeredAuditorInAuditFirm = .established then stateCouncilSeparateRules else .undetermined)⟩

/-- 外国人申请参加中国注册会计师全国统一考试和注册，按照互惠原则办理。 -/
@[legal_model] def art44ForeignersReciprocity : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 44) "1"
       "外国人申请参加中国注册会计师全国统一考试和注册，按照互惠原则办理。"
     methods := [.literal, .systematic]
     conclusion := "外国人申请参加中国注册会计师全国统一考试和注册，按照互惠原则办理。"
     scopeNote := "「按照互惠原则办理」为程序性恒等映射，以外国人申请参加全国统一考试和注册为必要条失败关闭；互惠原则的认定主体、对等标准与办理程序由外部核定，不臆断互惠关系存在与否，也不推导为准予考试或准予注册的实体结论；2014-08-31 修正后的本款与第44条第2款外国会计师事务所临时业务批准分列。"
     externalFacts := ["外国人是否申请参加中国注册会计师全国统一考试和注册", "是否按照互惠原则办理"] },
   fun foreignerAppliesForExamAndRegistration handledOnReciprocalBasis => if foreignerAppliesForExamAndRegistration = .established then handledOnReciprocalBasis else .undetermined⟩

/-- 外国会计师事务所需要在中国境内临时办理有关业务的，须经有关的省、自治区、直辖市人民政府财政部门批准。 -/
@[legal_model] def art44ForeignFirmTemporaryBusiness : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 44) "2"
       "外国会计师事务所需要在中国境内临时办理有关业务的，须经有关的省、自治区、直辖市人民政府财政部门批准。"
     methods := [.literal, .systematic]
     conclusion := "外国会计师事务所需要在中国境内临时办理有关业务的，须经有关的省、自治区、直辖市人民政府财政部门批准。"
     scopeNote := "「须经……批准」为行政许可必要条失败关闭，需要在中国境内临时办理有关业务与有关省级人民政府财政部门批准两项合取，批准事实未获确证时保持未定、不编码为禁止临时执业；「需要……临时办理有关业务」的范围与批准层级由外部核定，与第44条第1款外国人考试注册的互惠原则按条款作用域分列。"
     externalFacts := ["外国会计师事务所是否需要在中国境内临时办理有关业务", "是否经有关的省、自治区、直辖市人民政府财政部门批准", "临时办理有关业务的批准是否成立"] },
   fun foreignFirmNeedsTemporaryBusinessInChina provincialFinanceApproval temporaryBusinessApproved => if (foreignFirmNeedsTemporaryBusinessInChina).and (provincialFinanceApproval) = .established then temporaryBusinessApproved else .undetermined⟩

/-- 国务院可以根据本法制定实施条例。 -/
@[legal_model] def art45ImplementationRegulations : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 45) "1"
       "国务院可以根据本法制定实施条例。"
     methods := [.literal, .systematic]
     conclusion := "国务院可以根据本法制定实施条例。"
     scopeNote := "「可以根据本法制定实施条例」为裁量授权恒等映射，以国务院法定权限为必要条失败关闭，不推导为必须制定实施条例的义务；实施条例的内容、制定时点与效力层级恒由外部核定不臆造，本模型不据授权转致推断规范空白或立法瑕疵。"
     externalFacts := ["是否属国务院制定实施条例的法定权限", "国务院是否可以根据本法制定实施条例"] },
   fun stateCouncilAuthority mayFormulateImplementationRegulations => if stateCouncilAuthority = .established then mayFormulateImplementationRegulations else .undetermined⟩

/-- 本法自1994年1月1日起施行。 -/
@[legal_model] def art46EffectAndRepeal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 46) "1"
       "本法自1994年1月1日起施行。"
     methods := [.literal, .systematic]
     conclusion := "本法自1994年1月1日起施行。"
     scopeNote := "两分量逐分量锁死：第一分量为本法自法定施行日起生效，第二分量为1986年7月3日国务院发布的《中华人民共和国注册会计师条例》同时废止，二者以同一施行日锚定为共同必要条失败关闭；具体日期由外部核定、不硬编码为数值参数，也不推导溯及力或新旧法衔接的实体结论；同款后句废止原文已在中英映射与专题正文披露。"
     externalFacts := ["本法施行日是否经核定", "本法是否自该日起施行", "旧《中华人民共和国注册会计师条例》是否同时废止"] },
   fun lawEffectDateDetermined lawInForce priorRegulationsRepealed => (if lawEffectDateDetermined = .established then lawInForce else .undetermined, if lawEffectDateDetermined = .established then priorRegulationsRepealed else .undetermined)⟩

theorem art25_establishment_approval_states :
    art25EstablishmentApproval.expected .established .established .established = .established ∧
    art25EstablishmentApproval.expected .established .established .negated = .negated ∧
    art25EstablishmentApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art25_establishment_approval_established_iff (firmEstablishment : FactStatus) (provincialFinanceApproval : FactStatus) (establishmentApproved : FactStatus) :
    art25EstablishmentApproval.expected firmEstablishment provincialFinanceApproval establishmentApproved = .established ↔ ((firmEstablishment = .established ∧ provincialFinanceApproval = .established) ∧ establishmentApproved = .established) := by
  cases firmEstablishment <;> cases provincialFinanceApproval <;> cases establishmentApproved <;> decide

theorem art25_establishment_approval_negated_iff (firmEstablishment : FactStatus) (provincialFinanceApproval : FactStatus) (establishmentApproved : FactStatus) :
    art25EstablishmentApproval.expected firmEstablishment provincialFinanceApproval establishmentApproved = .negated ↔ ((firmEstablishment = .established ∧ provincialFinanceApproval = .established) ∧ establishmentApproved = .negated) := by
  cases firmEstablishment <;> cases provincialFinanceApproval <;> cases establishmentApproved <;> decide

theorem art25_establishment_approval_gate_undetermined_witness :
    art25EstablishmentApproval.expected .undetermined .established .established = .undetermined ∧
    art25EstablishmentApproval.expected .established .undetermined .established = .undetermined ∧
    art25EstablishmentApproval.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art25_establishment_approval_provision_article : art25EstablishmentApproval.provision.article = .ordinary 25 := by decide

theorem art25_application_documents_states :
    art25ApplicationDocuments.expected .established .established = .established ∧
    art25ApplicationDocuments.expected .established .negated = .negated ∧
    art25ApplicationDocuments.expected .established .undetermined = .undetermined := by decide

theorem art25_application_documents_established_iff (applicationForEstablishment : FactStatus) (requiredDocumentsSubmitted : FactStatus) :
    art25ApplicationDocuments.expected applicationForEstablishment requiredDocumentsSubmitted = .established ↔ (applicationForEstablishment = .established ∧ requiredDocumentsSubmitted = .established) := by
  cases applicationForEstablishment <;> cases requiredDocumentsSubmitted <;> decide

theorem art25_application_documents_negated_iff (applicationForEstablishment : FactStatus) (requiredDocumentsSubmitted : FactStatus) :
    art25ApplicationDocuments.expected applicationForEstablishment requiredDocumentsSubmitted = .negated ↔ (applicationForEstablishment = .established ∧ requiredDocumentsSubmitted = .negated) := by
  cases applicationForEstablishment <;> cases requiredDocumentsSubmitted <;> decide

theorem art25_application_documents_gate_undetermined_witness :
    art25ApplicationDocuments.expected .undetermined .established = .undetermined := by decide

theorem art25_application_documents_provision_article : art25ApplicationDocuments.provision.article = .ordinary 25 := by decide

theorem art26_thirty_day_decision_states :
    art26ThirtyDayDecision.expected .established .established = .established ∧
    art26ThirtyDayDecision.expected .established .negated = .negated ∧
    art26ThirtyDayDecision.expected .established .undetermined = .undetermined := by decide

theorem art26_thirty_day_decision_established_iff (applicationFilesReceived : FactStatus) (decisionWithinThirtyDays : FactStatus) :
    art26ThirtyDayDecision.expected applicationFilesReceived decisionWithinThirtyDays = .established ↔ (applicationFilesReceived = .established ∧ decisionWithinThirtyDays = .established) := by
  cases applicationFilesReceived <;> cases decisionWithinThirtyDays <;> decide

theorem art26_thirty_day_decision_negated_iff (applicationFilesReceived : FactStatus) (decisionWithinThirtyDays : FactStatus) :
    art26ThirtyDayDecision.expected applicationFilesReceived decisionWithinThirtyDays = .negated ↔ (applicationFilesReceived = .established ∧ decisionWithinThirtyDays = .negated) := by
  cases applicationFilesReceived <;> cases decisionWithinThirtyDays <;> decide

theorem art26_thirty_day_decision_gate_undetermined_witness :
    art26ThirtyDayDecision.expected .undetermined .established = .undetermined := by decide

theorem art26_thirty_day_decision_provision_article : art26ThirtyDayDecision.provision.article = .ordinary 26 := by decide

theorem art26_filing_and_reexamination_states :
    (art26FilingAndReexamination.expected .established .established .established .established).1 = .established ∧ (art26FilingAndReexamination.expected .established .established .established .established).2 = .established ∧
    (art26FilingAndReexamination.expected .established .negated .established .established).1 = .negated ∧ (art26FilingAndReexamination.expected .established .negated .established .established).2 = .established ∧
    (art26FilingAndReexamination.expected .established .undetermined .established .established).1 = .undetermined ∧ (art26FilingAndReexamination.expected .established .undetermined .established .established).2 = .established ∧
    (art26FilingAndReexamination.expected .established .established .established .undetermined).1 = .established ∧ (art26FilingAndReexamination.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art26_filing_and_reexamination_components_distinct :
    (art26FilingAndReexamination.expected .established .established .established .negated).1 = .established ∧ (art26FilingAndReexamination.expected .established .established .established .negated).2 = .negated := by decide

theorem art26_filing_and_reexamination_gate_undetermined_witness :
    (art26FilingAndReexamination.expected .undetermined .established .established .established).1 = .undetermined ∧ (art26FilingAndReexamination.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art26FilingAndReexamination.expected .established .established .undetermined .established).1 = .established ∧ (art26FilingAndReexamination.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art26FilingAndReexamination.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art26FilingAndReexamination.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art26_filing_and_reexamination_provision_article : art26FilingAndReexamination.provision.article = .ordinary 26 := by decide

theorem art27_branch_approval_states :
    art27BranchApproval.expected .established .established .established = .established ∧
    art27BranchApproval.expected .established .established .negated = .negated ∧
    art27BranchApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art27_branch_approval_established_iff (branchEstablishment : FactStatus) (localProvincialApproval : FactStatus) (branchApproved : FactStatus) :
    art27BranchApproval.expected branchEstablishment localProvincialApproval branchApproved = .established ↔ ((branchEstablishment = .established ∧ localProvincialApproval = .established) ∧ branchApproved = .established) := by
  cases branchEstablishment <;> cases localProvincialApproval <;> cases branchApproved <;> decide

theorem art27_branch_approval_negated_iff (branchEstablishment : FactStatus) (localProvincialApproval : FactStatus) (branchApproved : FactStatus) :
    art27BranchApproval.expected branchEstablishment localProvincialApproval branchApproved = .negated ↔ ((branchEstablishment = .established ∧ localProvincialApproval = .established) ∧ branchApproved = .negated) := by
  cases branchEstablishment <;> cases localProvincialApproval <;> cases branchApproved <;> decide

theorem art27_branch_approval_gate_undetermined_witness :
    art27BranchApproval.expected .undetermined .established .established = .undetermined ∧
    art27BranchApproval.expected .established .undetermined .established = .undetermined ∧
    art27BranchApproval.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art27_branch_approval_provision_article : art27BranchApproval.provision.article = .ordinary 27 := by decide

theorem art28_tax_payment_states :
    art28TaxPayment.expected .established .established = .established ∧
    art28TaxPayment.expected .established .negated = .negated ∧
    art28TaxPayment.expected .established .undetermined = .undetermined := by decide

theorem art28_tax_payment_established_iff (firmSubject : FactStatus) (taxPaymentAccordingToLaw : FactStatus) :
    art28TaxPayment.expected firmSubject taxPaymentAccordingToLaw = .established ↔ (firmSubject = .established ∧ taxPaymentAccordingToLaw = .established) := by
  cases firmSubject <;> cases taxPaymentAccordingToLaw <;> decide

theorem art28_tax_payment_negated_iff (firmSubject : FactStatus) (taxPaymentAccordingToLaw : FactStatus) :
    art28TaxPayment.expected firmSubject taxPaymentAccordingToLaw = .negated ↔ (firmSubject = .established ∧ taxPaymentAccordingToLaw = .negated) := by
  cases firmSubject <;> cases taxPaymentAccordingToLaw <;> decide

theorem art28_tax_payment_gate_undetermined_witness :
    art28TaxPayment.expected .undetermined .established = .undetermined := by decide

theorem art28_tax_payment_provision_article : art28TaxPayment.provision.article = .ordinary 28 := by decide

theorem art28_risk_fund_and_insurance_states :
    art28RiskFundAndInsurance.expected .established .established .established = .established ∧
    art28RiskFundAndInsurance.expected .established .established .negated = .negated ∧
    art28RiskFundAndInsurance.expected .established .established .undetermined = .undetermined := by decide

theorem art28_risk_fund_and_insurance_established_iff (financeDeptRules : FactStatus) (riskFundEstablished : FactStatus) (professionalInsurancePurchased : FactStatus) :
    art28RiskFundAndInsurance.expected financeDeptRules riskFundEstablished professionalInsurancePurchased = .established ↔ (financeDeptRules = .established ∧ (riskFundEstablished = .established ∧ professionalInsurancePurchased = .established)) := by
  cases financeDeptRules <;> cases riskFundEstablished <;> cases professionalInsurancePurchased <;> decide

theorem art28_risk_fund_and_insurance_negated_iff (financeDeptRules : FactStatus) (riskFundEstablished : FactStatus) (professionalInsurancePurchased : FactStatus) :
    art28RiskFundAndInsurance.expected financeDeptRules riskFundEstablished professionalInsurancePurchased = .negated ↔ (financeDeptRules = .established ∧ (riskFundEstablished = .negated ∨ professionalInsurancePurchased = .negated)) := by
  cases financeDeptRules <;> cases riskFundEstablished <;> cases professionalInsurancePurchased <;> decide

theorem art28_risk_fund_and_insurance_gate_undetermined_witness :
    art28RiskFundAndInsurance.expected .undetermined .established .established = .undetermined := by decide

theorem art28_risk_fund_and_insurance_provision_article : art28RiskFundAndInsurance.provision.article = .ordinary 28 := by decide

theorem art29_no_regional_limit_states :
    art29NoRegionalLimit.expected .established .negated .established = .established ∧
    art29NoRegionalLimit.expected .established .negated .negated = .negated ∧
    art29NoRegionalLimit.expected .established .established .established = .undetermined ∧
    art29NoRegionalLimit.expected .established .established .undetermined = .undetermined := by decide

theorem art29_no_regional_limit_established_iff (businessAcceptance : FactStatus) (otherLawProvidesOtherwise : FactStatus) (noRegionalOrSectorLimit : FactStatus) :
    art29NoRegionalLimit.expected businessAcceptance otherLawProvidesOtherwise noRegionalOrSectorLimit = .established ↔ ((businessAcceptance = .established ∧ otherLawProvidesOtherwise = .negated) ∧ noRegionalOrSectorLimit = .established) := by
  cases businessAcceptance <;> cases otherLawProvidesOtherwise <;> cases noRegionalOrSectorLimit <;> decide

theorem art29_no_regional_limit_negated_iff (businessAcceptance : FactStatus) (otherLawProvidesOtherwise : FactStatus) (noRegionalOrSectorLimit : FactStatus) :
    art29NoRegionalLimit.expected businessAcceptance otherLawProvidesOtherwise noRegionalOrSectorLimit = .negated ↔ ((businessAcceptance = .established ∧ otherLawProvidesOtherwise = .negated) ∧ noRegionalOrSectorLimit = .negated) := by
  cases businessAcceptance <;> cases otherLawProvidesOtherwise <;> cases noRegionalOrSectorLimit <;> decide

theorem art29_no_regional_limit_gate_undetermined_witness :
    art29NoRegionalLimit.expected .undetermined .established .established = .undetermined ∧
    art29NoRegionalLimit.expected .established .undetermined .established = .undetermined ∧
    art29NoRegionalLimit.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_no_regional_limit_provision_article : art29NoRegionalLimit.provision.article = .ordinary 29 := by decide

theorem art30_no_interference_states :
    art30NoInterference.expected .established .established .established = .established ∧
    art30NoInterference.expected .established .established .negated = .negated ∧
    art30NoInterference.expected .established .established .undetermined = .undetermined := by decide

theorem art30_no_interference_established_iff (clientEntrustment : FactStatus) (interferenceByAnyParty : FactStatus) (prohibitionTriggered : FactStatus) :
    art30NoInterference.expected clientEntrustment interferenceByAnyParty prohibitionTriggered = .established ↔ ((clientEntrustment = .established ∧ interferenceByAnyParty = .established) ∧ prohibitionTriggered = .established) := by
  cases clientEntrustment <;> cases interferenceByAnyParty <;> cases prohibitionTriggered <;> decide

theorem art30_no_interference_negated_iff (clientEntrustment : FactStatus) (interferenceByAnyParty : FactStatus) (prohibitionTriggered : FactStatus) :
    art30NoInterference.expected clientEntrustment interferenceByAnyParty prohibitionTriggered = .negated ↔ ((clientEntrustment = .established ∧ interferenceByAnyParty = .established) ∧ prohibitionTriggered = .negated) := by
  cases clientEntrustment <;> cases interferenceByAnyParty <;> cases prohibitionTriggered <;> decide

theorem art30_no_interference_gate_undetermined_witness :
    art30NoInterference.expected .undetermined .established .established = .undetermined ∧
    art30NoInterference.expected .established .undetermined .established = .undetermined ∧
    art30NoInterference.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_no_interference_provision_article : art30NoInterference.provision.article = .ordinary 30 := by decide

theorem art31_referral_to_firms_states :
    art31ReferralToFirms.expected .established .established = .established ∧
    art31ReferralToFirms.expected .established .negated = .negated ∧
    art31ReferralToFirms.expected .established .undetermined = .undetermined := by decide

theorem art31_referral_to_firms_established_iff (referralScope : FactStatus) (firmApplication : FactStatus) :
    art31ReferralToFirms.expected referralScope firmApplication = .established ↔ (referralScope = .established ∧ firmApplication = .established) := by
  cases referralScope <;> cases firmApplication <;> decide

theorem art31_referral_to_firms_negated_iff (referralScope : FactStatus) (firmApplication : FactStatus) :
    art31ReferralToFirms.expected referralScope firmApplication = .negated ↔ (referralScope = .established ∧ firmApplication = .negated) := by
  cases referralScope <;> cases firmApplication <;> decide

theorem art31_referral_to_firms_gate_undetermined_witness :
    art31ReferralToFirms.expected .undetermined .established = .undetermined := by decide

theorem art31_referral_to_firms_provision_article : art31ReferralToFirms.provision.article = .ordinary 31 := by decide

theorem art32_firm_prohibitions_states :
    art32FirmProhibitions.expected .established .established .established = .established ∧
    art32FirmProhibitions.expected .established .established .negated = .negated ∧
    art32FirmProhibitions.expected .established .established .undetermined = .undetermined := by decide

theorem art32_firm_prohibitions_established_iff (firmScope : FactStatus) (oneOfSixEnumeratedActs : FactStatus) (prohibitionTriggered : FactStatus) :
    art32FirmProhibitions.expected firmScope oneOfSixEnumeratedActs prohibitionTriggered = .established ↔ ((firmScope = .established ∧ oneOfSixEnumeratedActs = .established) ∧ prohibitionTriggered = .established) := by
  cases firmScope <;> cases oneOfSixEnumeratedActs <;> cases prohibitionTriggered <;> decide

theorem art32_firm_prohibitions_negated_iff (firmScope : FactStatus) (oneOfSixEnumeratedActs : FactStatus) (prohibitionTriggered : FactStatus) :
    art32FirmProhibitions.expected firmScope oneOfSixEnumeratedActs prohibitionTriggered = .negated ↔ ((firmScope = .established ∧ oneOfSixEnumeratedActs = .established) ∧ prohibitionTriggered = .negated) := by
  cases firmScope <;> cases oneOfSixEnumeratedActs <;> cases prohibitionTriggered <;> decide

theorem art32_firm_prohibitions_gate_undetermined_witness :
    art32FirmProhibitions.expected .undetermined .established .established = .undetermined ∧
    art32FirmProhibitions.expected .established .undetermined .established = .undetermined ∧
    art32FirmProhibitions.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art32_firm_prohibitions_provision_article : art32FirmProhibitions.provision.article = .ordinary 32 := by decide

theorem art33_join_institute_states :
    art33JoinInstitute.expected .established .established = .established ∧
    art33JoinInstitute.expected .established .negated = .negated ∧
    art33JoinInstitute.expected .established .undetermined = .undetermined := by decide

theorem art33_join_institute_established_iff (cpaStatus : FactStatus) (membershipInInstitute : FactStatus) :
    art33JoinInstitute.expected cpaStatus membershipInInstitute = .established ↔ (cpaStatus = .established ∧ membershipInInstitute = .established) := by
  cases cpaStatus <;> cases membershipInInstitute <;> decide

theorem art33_join_institute_negated_iff (cpaStatus : FactStatus) (membershipInInstitute : FactStatus) :
    art33JoinInstitute.expected cpaStatus membershipInInstitute = .negated ↔ (cpaStatus = .established ∧ membershipInInstitute = .negated) := by
  cases cpaStatus <;> cases membershipInInstitute <;> decide

theorem art33_join_institute_gate_undetermined_witness :
    art33JoinInstitute.expected .undetermined .established = .undetermined := by decide

theorem art33_join_institute_provision_article : art33JoinInstitute.provision.article = .ordinary 33 := by decide

theorem art34_charter_formulation_states :
    (art34CharterFormulation.expected .established .established .established .established).1 = .established ∧ (art34CharterFormulation.expected .established .established .established .established).2 = .established ∧
    (art34CharterFormulation.expected .established .negated .established .established).1 = .negated ∧ (art34CharterFormulation.expected .established .negated .established .established).2 = .established ∧
    (art34CharterFormulation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art34CharterFormulation.expected .established .undetermined .established .established).2 = .established ∧
    (art34CharterFormulation.expected .established .established .established .undetermined).1 = .established ∧ (art34CharterFormulation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art34_charter_formulation_components_distinct :
    (art34CharterFormulation.expected .established .established .established .negated).1 = .established ∧ (art34CharterFormulation.expected .established .established .established .negated).2 = .negated := by decide

theorem art34_charter_formulation_provision_article : art34CharterFormulation.provision.article = .ordinary 34 := by decide

theorem art35_standards_approval_states :
    art35StandardsApproval.expected .established .established .established = .established ∧
    art35StandardsApproval.expected .established .established .negated = .negated ∧
    art35StandardsApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art35_standards_approval_established_iff (draftingByNationalInstitute : FactStatus) (approvalByStateCouncilFinance : FactStatus) (standardsTakeEffect : FactStatus) :
    art35StandardsApproval.expected draftingByNationalInstitute approvalByStateCouncilFinance standardsTakeEffect = .established ↔ ((draftingByNationalInstitute = .established ∧ approvalByStateCouncilFinance = .established) ∧ standardsTakeEffect = .established) := by
  cases draftingByNationalInstitute <;> cases approvalByStateCouncilFinance <;> cases standardsTakeEffect <;> decide

theorem art35_standards_approval_negated_iff (draftingByNationalInstitute : FactStatus) (approvalByStateCouncilFinance : FactStatus) (standardsTakeEffect : FactStatus) :
    art35StandardsApproval.expected draftingByNationalInstitute approvalByStateCouncilFinance standardsTakeEffect = .negated ↔ ((draftingByNationalInstitute = .established ∧ approvalByStateCouncilFinance = .established) ∧ standardsTakeEffect = .negated) := by
  cases draftingByNationalInstitute <;> cases approvalByStateCouncilFinance <;> cases standardsTakeEffect <;> decide

theorem art35_standards_approval_gate_undetermined_witness :
    art35StandardsApproval.expected .established .undetermined .established = .undetermined ∧
    art35StandardsApproval.expected .undetermined .established .established = .undetermined ∧
    art35StandardsApproval.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art35_standards_approval_provision_article : art35StandardsApproval.provision.article = .ordinary 35 := by decide

theorem art36_institute_support_duties_states :
    art36InstituteSupportDuties.expected .established .established .established = .established ∧
    art36InstituteSupportDuties.expected .established .established .negated = .negated ∧
    art36InstituteSupportDuties.expected .established .established .undetermined = .undetermined := by decide

theorem art36_institute_support_duties_established_iff (supportLawfulPractice : FactStatus) (protectLegitimateRights : FactStatus) (reflectOpinions : FactStatus) :
    art36InstituteSupportDuties.expected supportLawfulPractice protectLegitimateRights reflectOpinions = .established ↔ ((supportLawfulPractice = .established ∧ protectLegitimateRights = .established) ∧ reflectOpinions = .established) := by
  cases supportLawfulPractice <;> cases protectLegitimateRights <;> cases reflectOpinions <;> decide

theorem art36_institute_support_duties_negated_iff (supportLawfulPractice : FactStatus) (protectLegitimateRights : FactStatus) (reflectOpinions : FactStatus) :
    art36InstituteSupportDuties.expected supportLawfulPractice protectLegitimateRights reflectOpinions = .negated ↔ ((supportLawfulPractice = .negated ∨ protectLegitimateRights = .negated) ∨ reflectOpinions = .negated) := by
  cases supportLawfulPractice <;> cases protectLegitimateRights <;> cases reflectOpinions <;> decide

theorem art36_institute_support_duties_provision_article : art36InstituteSupportDuties.provision.article = .ordinary 36 := by decide

theorem art37_annual_inspection_states :
    art37AnnualInspection.expected .established .established = .established ∧
    art37AnnualInspection.expected .established .negated = .negated ∧
    art37AnnualInspection.expected .established .undetermined = .undetermined := by decide

theorem art37_annual_inspection_established_iff (cpaQualificationAndPractice : FactStatus) (annualInspectionConducted : FactStatus) :
    art37AnnualInspection.expected cpaQualificationAndPractice annualInspectionConducted = .established ↔ (cpaQualificationAndPractice = .established ∧ annualInspectionConducted = .established) := by
  cases cpaQualificationAndPractice <;> cases annualInspectionConducted <;> decide

theorem art37_annual_inspection_negated_iff (cpaQualificationAndPractice : FactStatus) (annualInspectionConducted : FactStatus) :
    art37AnnualInspection.expected cpaQualificationAndPractice annualInspectionConducted = .negated ↔ (cpaQualificationAndPractice = .established ∧ annualInspectionConducted = .negated) := by
  cases cpaQualificationAndPractice <;> cases annualInspectionConducted <;> decide

theorem art37_annual_inspection_gate_undetermined_witness :
    art37AnnualInspection.expected .undetermined .established = .undetermined := by decide

theorem art37_annual_inspection_provision_article : art37AnnualInspection.provision.article = .ordinary 37 := by decide

theorem art38_legal_person_status_states :
    art38LegalPersonStatus.expected .established .established = .established ∧
    art38LegalPersonStatus.expected .established .negated = .negated ∧
    art38LegalPersonStatus.expected .established .undetermined = .undetermined := by decide

theorem art38_legal_person_status_established_iff (instituteEstablishedAccordingToLaw : FactStatus) (socialOrganizationLegalPersonStatus : FactStatus) :
    art38LegalPersonStatus.expected instituteEstablishedAccordingToLaw socialOrganizationLegalPersonStatus = .established ↔ (instituteEstablishedAccordingToLaw = .established ∧ socialOrganizationLegalPersonStatus = .established) := by
  cases instituteEstablishedAccordingToLaw <;> cases socialOrganizationLegalPersonStatus <;> decide

theorem art38_legal_person_status_negated_iff (instituteEstablishedAccordingToLaw : FactStatus) (socialOrganizationLegalPersonStatus : FactStatus) :
    art38LegalPersonStatus.expected instituteEstablishedAccordingToLaw socialOrganizationLegalPersonStatus = .negated ↔ (instituteEstablishedAccordingToLaw = .established ∧ socialOrganizationLegalPersonStatus = .negated) := by
  cases instituteEstablishedAccordingToLaw <;> cases socialOrganizationLegalPersonStatus <;> decide

theorem art38_legal_person_status_gate_undetermined_witness :
    art38LegalPersonStatus.expected .undetermined .established = .undetermined := by decide

theorem art38_legal_person_status_provision_article : art38LegalPersonStatus.provision.article = .ordinary 38 := by decide

theorem art39_firm_penalty_states :
    (art39FirmPenalty.expected .established .established .established .established).1 = .established ∧ (art39FirmPenalty.expected .established .established .established .established).2 = .established ∧
    (art39FirmPenalty.expected .established .negated .established .established).1 = .negated ∧ (art39FirmPenalty.expected .established .negated .established .established).2 = .established ∧
    (art39FirmPenalty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art39FirmPenalty.expected .established .undetermined .established .established).2 = .established ∧
    (art39FirmPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art39FirmPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art39_firm_penalty_components_distinct :
    (art39FirmPenalty.expected .established .established .established .negated).1 = .established ∧ (art39FirmPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art39_firm_penalty_gate_undetermined_witness :
    (art39FirmPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art39FirmPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art39FirmPenalty.expected .established .established .undetermined .established).1 = .established ∧ (art39FirmPenalty.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art39FirmPenalty.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art39FirmPenalty.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art39_firm_penalty_provision_article : art39FirmPenalty.provision.article = .ordinary 39 := by decide

theorem art39_cpa_penalty_states :
    (art39CpaPenalty.expected .established .established .established .established).1 = .established ∧ (art39CpaPenalty.expected .established .established .established .established).2 = .established ∧
    (art39CpaPenalty.expected .established .negated .established .established).1 = .negated ∧ (art39CpaPenalty.expected .established .negated .established .established).2 = .established ∧
    (art39CpaPenalty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art39CpaPenalty.expected .established .undetermined .established .established).2 = .established ∧
    (art39CpaPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art39CpaPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art39_cpa_penalty_components_distinct :
    (art39CpaPenalty.expected .established .established .established .negated).1 = .established ∧ (art39CpaPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art39_cpa_penalty_gate_undetermined_witness :
    (art39CpaPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art39CpaPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art39CpaPenalty.expected .established .established .undetermined .established).1 = .established ∧ (art39CpaPenalty.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art39CpaPenalty.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art39CpaPenalty.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art39_cpa_penalty_provision_article : art39CpaPenalty.provision.article = .ordinary 39 := by decide

theorem art39_criminal_liability_states :
    art39CriminalLiability.expected .established .established .established .established = .established ∧
    art39CriminalLiability.expected .established .established .established .negated = .negated ∧
    art39CriminalLiability.expected .established .established .established .undetermined = .undetermined := by decide

theorem art39_criminal_liability_established_iff (violatedArts20Or21 : FactStatus) (intentionallyIssuedFalseReport : FactStatus) (constitutesCrime : FactStatus) (criminalLiabilityPursued : FactStatus) :
    art39CriminalLiability.expected violatedArts20Or21 intentionallyIssuedFalseReport constitutesCrime criminalLiabilityPursued = .established ↔ (((violatedArts20Or21 = .established ∧ intentionallyIssuedFalseReport = .established) ∧ constitutesCrime = .established) ∧ criminalLiabilityPursued = .established) := by
  cases violatedArts20Or21 <;> cases intentionallyIssuedFalseReport <;> cases constitutesCrime <;> cases criminalLiabilityPursued <;> decide

theorem art39_criminal_liability_gate_undetermined_witness :
    art39CriminalLiability.expected .established .established .undetermined .established = .undetermined ∧
    art39CriminalLiability.expected .established .undetermined .established .established = .undetermined ∧
    art39CriminalLiability.expected .undetermined .established .established .established = .undetermined ∧
    art39CriminalLiability.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art39_criminal_liability_provision_article : art39CriminalLiability.provision.article = .ordinary 39 := by decide

theorem art40_unapproved_practice_penalty_states :
    art40UnapprovedPracticePenalty.expected .established .established .established = .established ∧
    art40UnapprovedPracticePenalty.expected .established .established .negated = .negated ∧
    art40UnapprovedPracticePenalty.expected .established .established .undetermined = .undetermined := by decide

theorem art40_unapproved_practice_penalty_established_iff (unitWithoutApproval : FactStatus) (undertookArt14Business : FactStatus) (orderToStopAndConfiscation : FactStatus) :
    art40UnapprovedPracticePenalty.expected unitWithoutApproval undertookArt14Business orderToStopAndConfiscation = .established ↔ ((unitWithoutApproval = .established ∧ undertookArt14Business = .established) ∧ orderToStopAndConfiscation = .established) := by
  cases unitWithoutApproval <;> cases undertookArt14Business <;> cases orderToStopAndConfiscation <;> decide

theorem art40_unapproved_practice_penalty_negated_iff (unitWithoutApproval : FactStatus) (undertookArt14Business : FactStatus) (orderToStopAndConfiscation : FactStatus) :
    art40UnapprovedPracticePenalty.expected unitWithoutApproval undertookArt14Business orderToStopAndConfiscation = .negated ↔ ((unitWithoutApproval = .established ∧ undertookArt14Business = .established) ∧ orderToStopAndConfiscation = .negated) := by
  cases unitWithoutApproval <;> cases undertookArt14Business <;> cases orderToStopAndConfiscation <;> decide

theorem art40_unapproved_practice_penalty_gate_undetermined_witness :
    art40UnapprovedPracticePenalty.expected .established .undetermined .established = .undetermined ∧
    art40UnapprovedPracticePenalty.expected .undetermined .established .established = .undetermined ∧
    art40UnapprovedPracticePenalty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art40_unapproved_practice_penalty_provision_article : art40UnapprovedPracticePenalty.provision.article = .ordinary 40 := by decide

theorem art41_reconsideration_or_litigation_states :
    art41ReconsiderationOrLitigation.expected .established .established .established = .established ∧
    art41ReconsiderationOrLitigation.expected .established .negated .negated = .negated ∧
    art41ReconsiderationOrLitigation.expected .established .negated .undetermined = .undetermined ∧
    art41ReconsiderationOrLitigation.expected .established .established .undetermined = .established := by decide

theorem art41_reconsideration_or_litigation_established_iff (dissatisfiedWithPenalty : FactStatus) (applyReconsideration : FactStatus) (fileLawsuitDirectly : FactStatus) :
    art41ReconsiderationOrLitigation.expected dissatisfiedWithPenalty applyReconsideration fileLawsuitDirectly = .established ↔ (dissatisfiedWithPenalty = .established ∧ (applyReconsideration = .established ∨ fileLawsuitDirectly = .established)) := by
  cases dissatisfiedWithPenalty <;> cases applyReconsideration <;> cases fileLawsuitDirectly <;> decide

theorem art41_reconsideration_or_litigation_negated_iff (dissatisfiedWithPenalty : FactStatus) (applyReconsideration : FactStatus) (fileLawsuitDirectly : FactStatus) :
    art41ReconsiderationOrLitigation.expected dissatisfiedWithPenalty applyReconsideration fileLawsuitDirectly = .negated ↔ (dissatisfiedWithPenalty = .established ∧ (applyReconsideration = .negated ∧ fileLawsuitDirectly = .negated)) := by
  cases dissatisfiedWithPenalty <;> cases applyReconsideration <;> cases fileLawsuitDirectly <;> decide

theorem art41_reconsideration_or_litigation_gate_undetermined_witness :
    art41ReconsiderationOrLitigation.expected .undetermined .established .established = .undetermined := by decide

theorem art41_reconsideration_or_litigation_provision_article : art41ReconsiderationOrLitigation.provision.article = .ordinary 41 := by decide

theorem art41_reconsideration_decision_states :
    art41ReconsiderationDecision.expected .established .established = .established ∧
    art41ReconsiderationDecision.expected .established .negated = .negated ∧
    art41ReconsiderationDecision.expected .established .undetermined = .undetermined := by decide

theorem art41_reconsideration_decision_established_iff (reconsiderationApplicationReceived : FactStatus) (decisionWithinSixtyDays : FactStatus) :
    art41ReconsiderationDecision.expected reconsiderationApplicationReceived decisionWithinSixtyDays = .established ↔ (reconsiderationApplicationReceived = .established ∧ decisionWithinSixtyDays = .established) := by
  cases reconsiderationApplicationReceived <;> cases decisionWithinSixtyDays <;> decide

theorem art41_reconsideration_decision_negated_iff (reconsiderationApplicationReceived : FactStatus) (decisionWithinSixtyDays : FactStatus) :
    art41ReconsiderationDecision.expected reconsiderationApplicationReceived decisionWithinSixtyDays = .negated ↔ (reconsiderationApplicationReceived = .established ∧ decisionWithinSixtyDays = .negated) := by
  cases reconsiderationApplicationReceived <;> cases decisionWithinSixtyDays <;> decide

theorem art41_reconsideration_decision_gate_undetermined_witness :
    art41ReconsiderationDecision.expected .undetermined .established = .undetermined := by decide

theorem art41_reconsideration_decision_provision_article : art41ReconsiderationDecision.provision.article = .ordinary 41 := by decide

theorem art41_post_decision_litigation_states :
    (art41PostDecisionLitigation.expected .established .established .established .established).1 = .established ∧ (art41PostDecisionLitigation.expected .established .established .established .established).2 = .established ∧
    (art41PostDecisionLitigation.expected .established .established .negated .established).1 = .negated ∧ (art41PostDecisionLitigation.expected .established .established .negated .established).2 = .established ∧
    (art41PostDecisionLitigation.expected .established .established .undetermined .established).1 = .undetermined ∧ (art41PostDecisionLitigation.expected .established .established .undetermined .established).2 = .established ∧
    (art41PostDecisionLitigation.expected .established .established .established .undetermined).1 = .established ∧ (art41PostDecisionLitigation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art41_post_decision_litigation_components_distinct :
    (art41PostDecisionLitigation.expected .established .established .established .negated).1 = .established ∧ (art41PostDecisionLitigation.expected .established .established .established .negated).2 = .negated := by decide

theorem art41_post_decision_litigation_gate_undetermined_witness :
    (art41PostDecisionLitigation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art41PostDecisionLitigation.expected .undetermined .established .established .established).2 = .established ∧
    (art41PostDecisionLitigation.expected .established .undetermined .established .established).1 = .established ∧ (art41PostDecisionLitigation.expected .established .undetermined .established .established).2 = .undetermined := by decide

theorem art41_post_decision_litigation_provision_article : art41PostDecisionLitigation.provision.article = .ordinary 41 := by decide

theorem art41_compulsory_enforcement_states :
    art41CompulsoryEnforcement.expected .established .established .established .established = .established ∧
    art41CompulsoryEnforcement.expected .established .established .established .negated = .negated ∧
    art41CompulsoryEnforcement.expected .established .established .established .undetermined = .undetermined := by decide

theorem art41_compulsory_enforcement_established_iff (noReconsiderationApplied : FactStatus) (noLawsuitFiled : FactStatus) (penaltyNotPerformed : FactStatus) (applyForCourtEnforcement : FactStatus) :
    art41CompulsoryEnforcement.expected noReconsiderationApplied noLawsuitFiled penaltyNotPerformed applyForCourtEnforcement = .established ↔ (((noReconsiderationApplied = .established ∧ noLawsuitFiled = .established) ∧ penaltyNotPerformed = .established) ∧ applyForCourtEnforcement = .established) := by
  cases noReconsiderationApplied <;> cases noLawsuitFiled <;> cases penaltyNotPerformed <;> cases applyForCourtEnforcement <;> decide

theorem art41_compulsory_enforcement_gate_undetermined_witness :
    art41CompulsoryEnforcement.expected .established .undetermined .established .established = .undetermined ∧
    art41CompulsoryEnforcement.expected .undetermined .established .established .established = .undetermined ∧
    art41CompulsoryEnforcement.expected .established .established .undetermined .established = .undetermined ∧
    art41CompulsoryEnforcement.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art41_compulsory_enforcement_provision_article : art41CompulsoryEnforcement.provision.article = .ordinary 41 := by decide

theorem art42_compensation_liability_states :
    art42CompensationLiability.expected .established .established .established = .established ∧
    art42CompensationLiability.expected .established .established .negated = .negated ∧
    art42CompensationLiability.expected .established .established .undetermined = .undetermined := by decide

theorem art42_compensation_liability_established_iff (firmViolatedLaw : FactStatus) (causedLossToClientOrInterestedParty : FactStatus) (shallBearCompensation : FactStatus) :
    art42CompensationLiability.expected firmViolatedLaw causedLossToClientOrInterestedParty shallBearCompensation = .established ↔ ((firmViolatedLaw = .established ∧ causedLossToClientOrInterestedParty = .established) ∧ shallBearCompensation = .established) := by
  cases firmViolatedLaw <;> cases causedLossToClientOrInterestedParty <;> cases shallBearCompensation <;> decide

theorem art42_compensation_liability_negated_iff (firmViolatedLaw : FactStatus) (causedLossToClientOrInterestedParty : FactStatus) (shallBearCompensation : FactStatus) :
    art42CompensationLiability.expected firmViolatedLaw causedLossToClientOrInterestedParty shallBearCompensation = .negated ↔ ((firmViolatedLaw = .established ∧ causedLossToClientOrInterestedParty = .established) ∧ shallBearCompensation = .negated) := by
  cases firmViolatedLaw <;> cases causedLossToClientOrInterestedParty <;> cases shallBearCompensation <;> decide

theorem art42_compensation_liability_gate_undetermined_witness :
    art42CompensationLiability.expected .established .undetermined .established = .undetermined ∧
    art42CompensationLiability.expected .undetermined .established .established = .undetermined ∧
    art42CompensationLiability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art42_compensation_liability_provision_article : art42CompensationLiability.provision.article = .ordinary 42 := by decide

theorem art43_registered_auditor_practice_states :
    (art43RegisteredAuditorPractice.expected .established .established .established .established).1 = .established ∧ (art43RegisteredAuditorPractice.expected .established .established .established .established).2 = .established ∧
    (art43RegisteredAuditorPractice.expected .established .established .negated .established).1 = .negated ∧ (art43RegisteredAuditorPractice.expected .established .established .negated .established).2 = .established ∧
    (art43RegisteredAuditorPractice.expected .established .established .undetermined .established).1 = .undetermined ∧ (art43RegisteredAuditorPractice.expected .established .established .undetermined .established).2 = .established ∧
    (art43RegisteredAuditorPractice.expected .established .established .established .undetermined).1 = .established ∧ (art43RegisteredAuditorPractice.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art43_registered_auditor_practice_components_distinct :
    (art43RegisteredAuditorPractice.expected .established .established .established .negated).1 = .established ∧ (art43RegisteredAuditorPractice.expected .established .established .established .negated).2 = .negated := by decide

theorem art43_registered_auditor_practice_gate_undetermined_witness :
    (art43RegisteredAuditorPractice.expected .established .undetermined .established .established).1 = .undetermined ∧ (art43RegisteredAuditorPractice.expected .established .undetermined .established .established).2 = .established ∧
    (art43RegisteredAuditorPractice.expected .undetermined .established .established .established).1 = .undetermined ∧ (art43RegisteredAuditorPractice.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art43RegisteredAuditorPractice.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art43RegisteredAuditorPractice.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art43_registered_auditor_practice_provision_article : art43RegisteredAuditorPractice.provision.article = .ordinary 43 := by decide

theorem art44_foreigners_reciprocity_states :
    art44ForeignersReciprocity.expected .established .established = .established ∧
    art44ForeignersReciprocity.expected .established .negated = .negated ∧
    art44ForeignersReciprocity.expected .established .undetermined = .undetermined := by decide

theorem art44_foreigners_reciprocity_established_iff (foreignerAppliesForExamAndRegistration : FactStatus) (handledOnReciprocalBasis : FactStatus) :
    art44ForeignersReciprocity.expected foreignerAppliesForExamAndRegistration handledOnReciprocalBasis = .established ↔ (foreignerAppliesForExamAndRegistration = .established ∧ handledOnReciprocalBasis = .established) := by
  cases foreignerAppliesForExamAndRegistration <;> cases handledOnReciprocalBasis <;> decide

theorem art44_foreigners_reciprocity_negated_iff (foreignerAppliesForExamAndRegistration : FactStatus) (handledOnReciprocalBasis : FactStatus) :
    art44ForeignersReciprocity.expected foreignerAppliesForExamAndRegistration handledOnReciprocalBasis = .negated ↔ (foreignerAppliesForExamAndRegistration = .established ∧ handledOnReciprocalBasis = .negated) := by
  cases foreignerAppliesForExamAndRegistration <;> cases handledOnReciprocalBasis <;> decide

theorem art44_foreigners_reciprocity_gate_undetermined_witness :
    art44ForeignersReciprocity.expected .undetermined .established = .undetermined := by decide

theorem art44_foreigners_reciprocity_provision_article : art44ForeignersReciprocity.provision.article = .ordinary 44 := by decide

theorem art44_foreign_firm_temporary_business_states :
    art44ForeignFirmTemporaryBusiness.expected .established .established .established = .established ∧
    art44ForeignFirmTemporaryBusiness.expected .established .established .negated = .negated ∧
    art44ForeignFirmTemporaryBusiness.expected .established .established .undetermined = .undetermined := by decide

theorem art44_foreign_firm_temporary_business_established_iff (foreignFirmNeedsTemporaryBusinessInChina : FactStatus) (provincialFinanceApproval : FactStatus) (temporaryBusinessApproved : FactStatus) :
    art44ForeignFirmTemporaryBusiness.expected foreignFirmNeedsTemporaryBusinessInChina provincialFinanceApproval temporaryBusinessApproved = .established ↔ ((foreignFirmNeedsTemporaryBusinessInChina = .established ∧ provincialFinanceApproval = .established) ∧ temporaryBusinessApproved = .established) := by
  cases foreignFirmNeedsTemporaryBusinessInChina <;> cases provincialFinanceApproval <;> cases temporaryBusinessApproved <;> decide

theorem art44_foreign_firm_temporary_business_negated_iff (foreignFirmNeedsTemporaryBusinessInChina : FactStatus) (provincialFinanceApproval : FactStatus) (temporaryBusinessApproved : FactStatus) :
    art44ForeignFirmTemporaryBusiness.expected foreignFirmNeedsTemporaryBusinessInChina provincialFinanceApproval temporaryBusinessApproved = .negated ↔ ((foreignFirmNeedsTemporaryBusinessInChina = .established ∧ provincialFinanceApproval = .established) ∧ temporaryBusinessApproved = .negated) := by
  cases foreignFirmNeedsTemporaryBusinessInChina <;> cases provincialFinanceApproval <;> cases temporaryBusinessApproved <;> decide

theorem art44_foreign_firm_temporary_business_gate_undetermined_witness :
    art44ForeignFirmTemporaryBusiness.expected .undetermined .established .established = .undetermined ∧
    art44ForeignFirmTemporaryBusiness.expected .established .undetermined .established = .undetermined ∧
    art44ForeignFirmTemporaryBusiness.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art44_foreign_firm_temporary_business_provision_article : art44ForeignFirmTemporaryBusiness.provision.article = .ordinary 44 := by decide

theorem art45_implementation_regulations_states :
    art45ImplementationRegulations.expected .established .established = .established ∧
    art45ImplementationRegulations.expected .established .negated = .negated ∧
    art45ImplementationRegulations.expected .established .undetermined = .undetermined := by decide

theorem art45_implementation_regulations_established_iff (stateCouncilAuthority : FactStatus) (mayFormulateImplementationRegulations : FactStatus) :
    art45ImplementationRegulations.expected stateCouncilAuthority mayFormulateImplementationRegulations = .established ↔ (stateCouncilAuthority = .established ∧ mayFormulateImplementationRegulations = .established) := by
  cases stateCouncilAuthority <;> cases mayFormulateImplementationRegulations <;> decide

theorem art45_implementation_regulations_negated_iff (stateCouncilAuthority : FactStatus) (mayFormulateImplementationRegulations : FactStatus) :
    art45ImplementationRegulations.expected stateCouncilAuthority mayFormulateImplementationRegulations = .negated ↔ (stateCouncilAuthority = .established ∧ mayFormulateImplementationRegulations = .negated) := by
  cases stateCouncilAuthority <;> cases mayFormulateImplementationRegulations <;> decide

theorem art45_implementation_regulations_gate_undetermined_witness :
    art45ImplementationRegulations.expected .undetermined .established = .undetermined := by decide

theorem art45_implementation_regulations_provision_article : art45ImplementationRegulations.provision.article = .ordinary 45 := by decide

theorem art46_effect_and_repeal_states :
    (art46EffectAndRepeal.expected .established .established .established).1 = .established ∧ (art46EffectAndRepeal.expected .established .established .established).2 = .established ∧
    (art46EffectAndRepeal.expected .established .negated .established).1 = .negated ∧ (art46EffectAndRepeal.expected .established .negated .established).2 = .established ∧
    (art46EffectAndRepeal.expected .established .undetermined .established).1 = .undetermined ∧ (art46EffectAndRepeal.expected .established .undetermined .established).2 = .established ∧
    (art46EffectAndRepeal.expected .established .established .undetermined).1 = .established ∧ (art46EffectAndRepeal.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art46_effect_and_repeal_components_distinct :
    (art46EffectAndRepeal.expected .established .established .negated).1 = .established ∧ (art46EffectAndRepeal.expected .established .established .negated).2 = .negated := by decide

theorem art46_effect_and_repeal_gate_undetermined_witness :
    (art46EffectAndRepeal.expected .undetermined .established .established).1 = .undetermined ∧ (art46EffectAndRepeal.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art46_effect_and_repeal_provision_article : art46EffectAndRepeal.provision.article = .ordinary 46 := by decide

end CnLaw.Semantics.Economic.MarketDuties.CpaFirmsLiabilityAndProcedure
