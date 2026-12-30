import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》危害计算机信息系统安全犯罪与信息网络犯罪（第285、286、286之一、287、287之一、287之二条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，2026-12-17 核对现行有效公布文本）。

配套司法解释与规范性文件（2026-12-17 核对官方公布文本；仓外镜像登记见 `results/judicial_links/sources.jsonl`，代码内暂以待登记标识标注）：
1. 《最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释》
   （`法释〔2019〕15号`，2019-11-01 施行，待登记标识 `fashi_2019_15`）第1至18条；
2. 《最高人民法院、最高人民检察院、公安部关于办理帮助信息网络犯罪活动等刑事案件有关问题的意见》
   （`法发〔2025〕12号`，2025-07-22 印发、2025-07-28 公布施行，待登记标识 `fafa_2025_12`）第5点。

阅读与核验导航：
1. **第285条、第286条与第287条计算机系统侵入、控制、破坏及工具型犯罪转致**：
   完整覆盖第285条第1款国家事务、国防建设、尖端科学技术三类关键领域侵入（无“情节严重”附加门槛，处36个月以下有期徒刑或拘役，自然人无法定罚金）、第285条第2至3款非法获取数据、非法控制计算机信息系统及提供专门或明知侵入控制程序工具（“情节严重”36个月以下或拘役并处或单处罚金，“情节特别严重”36至84个月并处罚金）、第286条第1至3款删除修改增加干扰系统功能、操作数据应用程序及制作传播计算机病毒等破坏性程序（以**60个月即5年**为法定刑分界且自然人两档均无法定罚金，与第285条第2至3款36/84个月附加罚金阶梯形成精确结构对照）、两罪第4款单位双罚制，以及第287条利用计算机实施金融诈骗、盗窃、贪污、挪用公款、窃取国家秘密等具体犯罪向各本条的规范转致；
2. **第286条之一（`ArticleId.inserted 286 1`）拒不履行信息网络安全管理义务罪与《法释〔2019〕15号》第1至6条**：
   核验网络接入计算存储传输、网络应用服务、网络公共服务三类网络服务提供者主体（第1条），严格证成**“经监管部门责令采取改正措施而拒不改正”**行政前置阻断铁律（无监管部门责令整改文书或欠缺法定依据、明确合理要求及整改能力时，即便四项危害结果全部发生亦严格否定刑事责任），并逐项量化第3至6条四类入罪结果（违法视频200个／其他违法信息2000个及10:1整数比例折算、账号2000个、群成员3000或关注30000、点击50000；用户信息泄露500／5000／50000条及100:10:1三档整数比例折算；可能判处60个月以上有期徒刑或四类重罪等影响定罪量刑证据灭失；日志留存与实名认证缺失等七类其他严重情节）及第3款择一重罪竞合；
3. **第287条之一（`ArticleId.inserted 287 1`）非法利用信息网络罪与《法释〔2019〕15号》第7至10条**：
   界定第7条“违法犯罪”包含犯罪行为与属刑法分则行为类型但尚未构成犯罪的违法行为（排除非分则行为类型的一般违规），覆盖设立违法犯罪网站群组（第8条含设立目的与设立后主要用途）、发布违禁管制物品信息与为实施诈骗等发布信息（第9条含链接、截屏、二维码、账号密码等指引访问服务），并核验第10条网站3个／注册账号2000、群组5个／群成员1000、网站发帖100／发送账号2000／群成员3000／社交关注30000、违法所得1万元（`1_000_000`分）及二年内因三类网络违法受过行政处罚再犯的入罪门槛与择一重罪处断；
4. **第287条之二（`ArticleId.inserted 287 2`）帮助信息网络犯罪活动罪（“帮信罪”）与《法释〔2019〕15号》第11至18条、《法发〔2025〕12号》第5点**：
   严格区分第11条七类“明知”推认依据是否可用（`presumptionBasisAvailable`）、“但是有相反证据的除外”对第11条推认通道的阻断作用（`rebuttalEffect`，阻断推定本身不当然证明行为人主观不知）与依《法发〔2025〕12号》第5点结合认知能力、职业身份、既往经历及供述辩解等作出的最终三值“明知”综合认定（`finalKnowingFinding`，独立进入第287条之二定罪门槛），避免由单一交易异常信号与反证标否直接跳入定罪；建模第13条上游犯罪行为确认与被帮助人未到案、未裁判或未达刑事责任年龄相独立的认定规则，核验第16条未经处理或应追诉数额累计规则、第12条**三制式入罪体系**（上游犯罪查证属实时的`1×`标准门槛：3个对象／支付结算20万元=`20_000_000`分／广告推广提供资金5万元=`5_000_000`分／违法所得1万元=`1_000_000`分；上游查证属实且二年内受过网络行政处罚再犯的无金额门槛通道；以及第12条第2款“确因客观条件限制无法查证被帮助对象是否达到犯罪的程度”时的**`5×`高门槛例外**：支付结算100万元=`100_000_000`分／广告资金25万元=`25_000_000`分／违法所得5万元=`5_000_000`分或造成特别严重后果），并衔接第17条36至60个月职业禁止（刑法第37条之一）与管制缓刑禁止令（第72条第2款）及第287条之二第3款择一重罪竞合。

模型边界：金额统一以整数“分”（`Nat`，`1 元 = 100 分`）精确运算，比例折算统一采用无截断整数线性组合，自由刑与职业禁止期限按整月核计（`1 年 = 12 个月`）。未查明事实在强克林三值逻辑下保持 `.undetermined`。《法释〔2011〕19号》关于第285、286条具体台数与违法所得的细分证据采信、第15条“犯罪情节轻微”不起诉或免予刑事处罚的裁量权衡，以及第18条罚金具体数额的量刑综合裁量由外部证据与总则规范另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.CybercrimeAndNetworkAid

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证充要引理，供复合法定要件证明化简"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取否定充要引理，供全项否定排除证明化简"]
private theorem or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取确证充要引理，供复合门槛证明化简"]
private theorem and_eq_established_iff (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 公历整月数落入给定上下限闭区间（依《刑法》第99条“以上、以下、以内，包括本数”）的通用核对模型。 -/
@[legal_model] def withinMonthBounds : LegalModel ((Nat × Nat) → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
        "本法所称以上、以下、以内，包括本数。"
     methods := [.literal]
     conclusion := "法定自由刑与职业禁止整月数幅度按第99条包含上下限本数。"
     scopeNote := "供第285条、第286条及第37条之一整月数区间边界统一核对。"
     assumptions := ["刑期与职业禁止期限按公历整月比较上下限，1年=12个月。"] },
   fun bounds months => decide (bounds.1 ≤ months ∧ months ≤ bounds.2)⟩

/-! ## 一、第285条、第286条与第287条：计算机信息系统侵入控制、系统破坏（60个月无罚金分界）与工具型犯罪转致 -/

/-- 《刑法》第285条第1款明列的三类受特殊保护关键计算机信息系统领域。 -/
@[legal_model, legal_non_action] inductive Art285CriticalDomain where
  | stateAffairs
  | nationalDefense
  | cuttingEdgeSciTech
  deriving DecidableEq, Repr

@[legal_model] def art285CriticalDomains : LegalModel (List Art285CriticalDomain) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "1"
        "违反国家规定，侵入国家事务、国防建设、尖端科学技术领域的计算机信息系统的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "第285条第1款非法侵入计算机信息系统罪的客体严格限定于国家事务、国防建设、尖端科学技术三类领域系统。"
     scopeNote := "侵入上述三类领域以外的普通计算机信息系统不单独构成第1款犯罪，须具备第2款获取数据或非法控制且达情节严重方入罪。" },
   [.stateAffairs, .nationalDefense, .cuttingEdgeSciTech]⟩

@[legal_model] def art285CriticalDomainTerms :
    LegalModel.EnumerationMapping art285CriticalDomains :=
  { entries := [
      ("国家事务", [.stateAffairs]),
      ("国防建设", [.nationalDefense]),
      ("尖端科学技术", [.cuttingEdgeSciTech])] }

/-- 《刑法》第285条第1至3款规定的三类危害计算机信息系统行为通道。 -/
@[legal_model, legal_non_action] inductive Art285OffenceRoute where
  | para1CriticalSystemIntrusion
  | para2DataAcquisitionOrIllegalControl
  | para3SpecializedOrKnowingToolProvision
  deriving DecidableEq, Repr

@[legal_model] def art285OffenceRoutes : LegalModel (List Art285OffenceRoute) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "2"
        "违反国家规定，侵入前款规定以外的计算机信息系统或者采用其他技术手段，获取该计算机信息系统中存储、处理或者传输的数据，或者对该计算机信息系统实施非法控制，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨art285CriticalDomains.reading.source, .relatedProvision,
        "第285条第1款侵入国家事务、国防建设、尖端科学技术领域计算机信息系统。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "3"
        "提供专门用于侵入、非法控制计算机信息系统的程序、工具，或者明知他人实施侵入、非法控制计算机信息系统的违法犯罪行为而为其提供程序、工具，情节严重的，依照前款的规定处罚。",
        .relatedProvision, "第285条第3款提供侵入、非法控制计算机信息系统程序、工具罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第285条分设第1款侵入三大特定领域系统、第2款非法获取计算机信息系统数据或非法控制计算机信息系统、第3款提供侵入或非法控制程序工具三类行为通道。"
     scopeNote := "第1款为行为犯（不以‘情节严重’为构成要件），第2款与第3款均以‘情节严重’为法定入罪门槛。" },
   [.para1CriticalSystemIntrusion,
    .para2DataAcquisitionOrIllegalControl,
    .para3SpecializedOrKnowingToolProvision]⟩

@[legal_model] def art285OffenceRouteTerms :
    LegalModel.EnumerationMapping art285OffenceRoutes :=
  { entries := [
      ("侵入国家事务", [.para1CriticalSystemIntrusion]),
      ("对该计算机信息系统实施非法控制", [.para2DataAcquisitionOrIllegalControl]),
      ("提供专门用于侵入", [.para3SpecializedOrKnowingToolProvision])] }

/-- 《刑法》第285条第1至3款对应的三类自然人法定刑档位。 -/
@[legal_model, legal_non_action] inductive Art285SentencingBand where
  | criticalIntrusionUpTo36mNoFine
  | seriousUpTo36mConcurrentOrStandaloneFine
  | especiallySerious36To84mConcurrentFine
  deriving DecidableEq, Repr

@[legal_model] def art285SentencingBands : LegalModel (List Art285SentencingBand) :=
  ⟨{ source := art285OffenceRoutes.reading.source
     supporting := [
       ⟨art285CriticalDomains.reading.source, .relatedProvision,
        "第285条第1款处三年以下有期徒刑或者拘役（无法定罚金）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "3"
        "提供专门用于侵入、非法控制计算机信息系统的程序、工具，或者明知他人实施侵入、非法控制计算机信息系统的违法犯罪行为而为其提供程序、工具，情节严重的，依照前款的规定处罚。",
        .relatedProvision, "第285条第3款依照第2款两档刑罚处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第285条形成第1款36个月以下无罚金档、第2至3款情节严重36个月以下并处或单处罚金档、第2至3款情节特别严重36至84个月并处罚金档三类法定刑配置。"
     scopeNote := "单位犯前三款罪依第4款对单位判处罚金，直接责任人员依各该款对应档位处罚。" },
   [.criticalIntrusionUpTo36mNoFine,
    .seriousUpTo36mConcurrentOrStandaloneFine,
    .especiallySerious36To84mConcurrentFine]⟩

@[legal_model] def art285SentencingBandTerms :
    LegalModel.EnumerationMapping art285SentencingBands :=
  { entries := [
      ("处三年以下有期徒刑或者拘役。", [.criticalIntrusionUpTo36mNoFine]),
      ("并处或者单处罚金", [.seriousUpTo36mConcurrentOrStandaloneFine]),
      ("处三年以上七年以下有期徒刑", [.especiallySerious36To84mConcurrentFine])] }

/-- 第285条各法定刑档位的羁押刑整月数闭区间（含拘役1个月起点至有期徒刑上限）、是否配置法定罚金及是否允许单处罚金。 -/
@[legal_model] def art285BandSpec :
    LegalModel (Art285SentencingBand → (Nat × Nat) × Bool × Bool) :=
  ⟨{ source := art285OffenceRoutes.reading.source
     supporting := [
       ⟨art285CriticalDomains.reading.source, .relatedProvision,
        "第285条第1款三年（36个月）以下有期徒刑或者拘役，未设罚金刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 42 "1"
        "拘役的期限，为一个月以上六个月以下。",
        .relatedProvision, "拘役最低期限为1个月。"⟩,
       ⟨withinMonthBounds.reading.source, .relatedProvision, "以上、以下包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款羁押区间为[1, 36]个月且无法定罚金；第2、3款基本档羁押区间为[1, 36]个月（允许单处罚金免除羁押）；加重档有期徒刑区间为[36, 84]个月且必须并处罚金。"
     scopeNote := "第二个布尔值表示自然人是否配置法定罚金，第三个布尔值表示是否可单处罚金。" },
   fun band =>
     match band with
     | .criticalIntrusionUpTo36mNoFine => ((1, 36), false, false)
     | .seriousUpTo36mConcurrentOrStandaloneFine => ((1, 36), true, true)
     | .especiallySerious36To84mConcurrentFine => ((36, 84), true, false)⟩

/-- 第285条第1至4款案件核验事实。 -/
@[legal_model] structure Art285Facts where
  violatedStateRegulations : FactStatus
  criticalDomainStatus : Art285CriticalDomain → FactStatus
  nonCriticalDataAcquisitionOrControl : FactStatus
  providedSpecializedIntrusionControlTool : FactStatus
  knowinglyProvidedToolForIntrusionControl : FactStatus
  seriousCircumstances : FactStatus
  especiallySeriousCircumstances : FactStatus
  isUnitOffence : Bool

/-- 汇总第285条第1款三类关键领域系统侵入状态。 -/
@[legal_model] def art285AnyCriticalDomain (f : Art285Facts) : FactStatus :=
  (f.criticalDomainStatus .stateAffairs).or
    ((f.criticalDomainStatus .nationalDefense).or
      (f.criticalDomainStatus .cuttingEdgeSciTech))

/-- 第285条第1至4款定罪、最高法定刑档位遴选与单位双罚制判定模型：
1. 第2款（违反国家规定获取非关键系统数据或实施非法控制）与第3款（提供专门程序工具或明知违法犯罪而提供程序工具）达“情节特别严重”时适用36至84个月并处罚金档，达“情节严重”且排除特别严重时适用36个月以下并处或单处罚金档；
2. 第1款（违反国家规定侵入三类关键领域系统）无需“情节严重”即成立犯罪，在无更高或带罚金档位竞合未决时适用36个月以下无罚金档；
3. 第4款单位犯前三款罪时，`unitFineImposed` 为 `true`（对单位判处罚金，并对直接责任人员依各该款处罚）。 -/
@[legal_model] def art285Evaluation :
    LegalModel (Art285Facts → FactStatus × Option Art285SentencingBand × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "3"
        "提供专门用于侵入、非法控制计算机信息系统的程序、工具，或者明知他人实施侵入、非法控制计算机信息系统的违法犯罪行为而为其提供程序、工具，情节严重的，依照前款的规定处罚。"
     supporting := [
       ⟨art285CriticalDomains.reading.source, .relatedProvision,
        "第285条第1款侵入国家事务、国防建设、尖端科学技术领域系统。"⟩,
       ⟨art285OffenceRoutes.reading.source, .relatedProvision,
        "第285条第2款非法获取数据、非法控制计算机信息系统两档法定刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 285 "4"
        "单位犯前三款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该款的规定处罚。",
        .relatedProvision, "第285条第4款单位犯罪双罚制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第285条第1款不要求‘情节严重’即可入罪但无法定罚金；第2款与第3款必须具备‘情节严重’（或‘情节特别严重’）方构成犯罪，存在未决更高刑档或带罚金档位时刑档输出保持 none。"
     scopeNote := "同时触犯多款且存在更高法定刑时按重档锁定上限；数罪并罚具体合并规则另依总则第69条。"
     externalFacts := ["是否违反国家规定、目标系统领域属性、数据获取或非法控制事实、程序工具专门性或明知状态、情节严重程度及单位犯罪属性。"] },
   fun f =>
     let p1 := f.violatedStateRegulations.and (art285AnyCriticalDomain f)
     let p2 := f.violatedStateRegulations.and f.nonCriticalDataAcquisitionOrControl
     let p3 := f.providedSpecializedIntrusionControlTool.or
       f.knowinglyProvidedToolForIntrusionControl
     let p23 := p2.or p3
     let p23Esp := p23.and f.especiallySeriousCircumstances
     let p23Ser := p23.and (f.seriousCircumstances.or f.especiallySeriousCircumstances)
     let overall := p1.or p23Ser
     if p23Esp = .established then
       (.established, some .especiallySerious36To84mConcurrentFine, f.isUnitOffence)
     else if p23Ser = .established then
       if p23Esp = .undetermined then (.established, none, f.isUnitOffence)
       else (.established, some .seriousUpTo36mConcurrentOrStandaloneFine, f.isUnitOffence)
     else if p1 = .established then
       if p23Ser = .undetermined then (.established, none, f.isUnitOffence)
       else (.established, some .criticalIntrusionUpTo36mNoFine, f.isUnitOffence)
     else
       (overall, none, false)⟩

/-- 《刑法》第286条第1至3款规定的三类破坏计算机信息系统行为方式。 -/
@[legal_model, legal_non_action] inductive Art286SabotageModality where
  | para1SystemFunctionInterference
  | para2DataOrApplicationManipulation
  | para3MakeOrSpreadDestructiveProgram
  deriving DecidableEq, Repr

@[legal_model] def art286SabotageModalities : LegalModel (List Art286SabotageModality) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "1"
        "违反国家规定，对计算机信息系统功能进行删除、修改、增加、干扰，造成计算机信息系统不能正常运行，后果严重的，处五年以下有期徒刑或者拘役；后果特别严重的，处五年以上有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "2"
        "违反国家规定，对计算机信息系统中存储、处理或者传输的数据和应用程序进行删除、修改、增加的操作，后果严重的，依照前款的规定处罚。",
        .relatedProvision, "第286条第2款删除、修改、增加系统中数据和应用程序。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "3"
        "故意制作、传播计算机病毒等破坏性程序，影响计算机系统正常运行，后果严重的，依照第一款的规定处罚。",
        .relatedProvision, "第286条第3款故意制作、传播计算机病毒等破坏性程序。"⟩]
     methods := [.literal, .systematic]
     conclusion := "破坏计算机信息系统罪涵盖第1款功能删除修改增加干扰致不能正常运行、第2款数据与应用程序删除修改增加、第3款故意制作传播病毒等破坏性程序影响正常运行三类行为。"
     scopeNote := "三类行为方式均以‘后果严重’（或‘后果特别严重’）为构成犯罪要件，且统一依照第1款法定刑处罚。" },
   [.para1SystemFunctionInterference,
    .para2DataOrApplicationManipulation,
    .para3MakeOrSpreadDestructiveProgram]⟩

@[legal_model] def art286SabotageModalityTerms :
    LegalModel.EnumerationMapping art286SabotageModalities :=
  { entries := [
      ("计算机信息系统功能", [.para1SystemFunctionInterference]),
      ("数据和应用程序", [.para2DataOrApplicationManipulation]),
      ("破坏性程序", [.para3MakeOrSpreadDestructiveProgram])] }

/-- 《刑法》第286条第1款以5年（60个月）为分界的两档无罚金自由刑阶梯。 -/
@[legal_model, legal_non_action] inductive Art286SentencingBand where
  | seriousConsequenceUpTo60mNoFine
  | especiallySeriousConsequence60To180mNoFine
  deriving DecidableEq, Repr

@[legal_model] def art286SentencingBands : LegalModel (List Art286SentencingBand) :=
  ⟨{ source := art286SabotageModalities.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
        "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
        .relatedProvision, "单罪有期徒刑法定上限为15年（180个月）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第286条以60个月（五年）有期徒刑为法定分界：‘后果严重’处60个月以下有期徒刑或者拘役，‘后果特别严重’处60个月以上180个月以下有期徒刑，两档对自然人均未设法定罚金刑。"
     scopeNote := "与第285条第2至3款（36个月／84个月分界且并处或单处罚金）形成立法结构差异；仅第286条第4款单位犯罪对单位判处罚金。" },
   [.seriousConsequenceUpTo60mNoFine,
    .especiallySeriousConsequence60To180mNoFine]⟩

@[legal_model] def art286SentencingBandTerms :
    LegalModel.EnumerationMapping art286SentencingBands :=
  { entries := [
      ("五年以下有期徒刑或者拘役", [.seriousConsequenceUpTo60mNoFine]),
      ("五年以上有期徒刑", [.especiallySeriousConsequence60To180mNoFine])] }

/-- 第286条两档法定刑的羁押整月数闭区间及自然人法定罚金配置标记（恒为 `false`）。 -/
@[legal_model] def art286BandSpec :
    LegalModel (Art286SentencingBand → (Nat × Nat) × Bool) :=
  ⟨{ source := art286SabotageModalities.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 42 "1"
        "拘役的期限，为一个月以上六个月以下。",
        .relatedProvision, "基本档选处拘役时最低1个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
        "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
        .relatedProvision, "加重档‘五年以上有期徒刑’上限依第45条为15年（180个月）。"⟩,
       ⟨withinMonthBounds.reading.source, .relatedProvision, "五年以下、五年以上均含60个月本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "基本档羁押幅度为[1, 60]个月，加重档有期徒刑幅度为[60, 180]个月，自然人法定罚金标记均为 false。"
     scopeNote := "60个月整为两档衔接点，具体适用按犯罪后果属‘严重’抑或‘特别严重’严格择定。" },
   fun band =>
     match band with
     | .seriousConsequenceUpTo60mNoFine => ((1, 60), false)
     | .especiallySeriousConsequence60To180mNoFine => ((60, 180), false)⟩

/-- 第286条第1至4款破坏计算机信息系统罪核验事实。 -/
@[legal_model] structure Art286Facts where
  violatedStateRegulations : FactStatus
  functionInterferenceUnableToRun : FactStatus
  dataOrAppDeleteModifyAdd : FactStatus
  intentionallyMadeOrSpreadDestructiveProgram : FactStatus
  seriousConsequence : FactStatus
  especiallySeriousConsequence : FactStatus
  isUnitOffence : Bool

/-- 第286条第1至4款定罪、60个月分界刑档遴选与单位双罚制判定模型。 -/
@[legal_model] def art286Evaluation :
    LegalModel (Art286Facts → FactStatus × Option Art286SentencingBand × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "4"
        "单位犯前三款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     supporting := [
       ⟨art286SabotageModalities.reading.source, .relatedProvision,
        "第286条第1款破坏系统功能致不能正常运行及五年分界两档法定刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "2"
        "违反国家规定，对计算机信息系统中存储、处理或者传输的数据和应用程序进行删除、修改、增加的操作，后果严重的，依照前款的规定处罚。",
        .relatedProvision, "第286条第2款删除修改增加数据或应用程序。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 286 "3"
        "故意制作、传播计算机病毒等破坏性程序，影响计算机系统正常运行，后果严重的，依照第一款的规定处罚。",
        .relatedProvision, "第286条第3款故意制作传播破坏性程序。"⟩]
     methods := [.literal, .systematic]
     conclusion := "三款破坏行为之一确证且达‘后果特别严重’的处[60, 180]个月有期徒刑，达‘后果严重’且排除‘后果特别严重’的处[1, 60]个月有期徒刑或拘役；单位犯罪对单位判处罚金并对直接责任人员依第1款处罚。"
     scopeNote := "同时构成其他更重犯罪（如破坏公用电信设施罪）的想象竞合依刑法处断原则另核。"
     externalFacts := ["是否违反国家规定、功能或数据破坏事实、病毒制作传播事实、后果严重程度及单位犯罪属性。"] },
   fun f =>
     let m12 := f.violatedStateRegulations.and
       (f.functionInterferenceUnableToRun.or f.dataOrAppDeleteModifyAdd)
     let conduct := m12.or f.intentionallyMadeOrSpreadDestructiveProgram
     let esp := conduct.and f.especiallySeriousConsequence
     let ser := conduct.and (f.seriousConsequence.or f.especiallySeriousConsequence)
     if esp = .established then
       (.established, some .especiallySeriousConsequence60To180mNoFine, f.isUnitOffence)
     else if ser = .established then
       if esp = .undetermined then (.established, none, f.isUnitOffence)
       else (.established, some .seriousConsequenceUpTo60mNoFine, f.isUnitOffence)
     else
       (ser, none, false)⟩

/-- 《刑法》第287条明列的六类利用计算机作为工具实施的目标犯罪类型。 -/
@[legal_model, legal_non_action] inductive Art287TargetCrime where
  | financialFraud
  | theft
  | graft
  | misappropriationOfPublicFunds
  | stealingStateSecrets
  | otherSpecificCrime
  deriving DecidableEq, Repr

@[legal_model] def art287TargetCrimes : LegalModel (List Art287TargetCrime) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 287 "1"
        "利用计算机实施金融诈骗、盗窃、贪污、挪用公款、窃取国家秘密或者其他犯罪的，依照本法有关规定定罪处罚。"
     methods := [.literal]
     conclusion := "第287条为注意规定与罪名转致条款，列明利用计算机实施金融诈骗、盗窃、贪污、挪用公款、窃取国家秘密或者其他犯罪共六类转致方向。"
     scopeNote := "第287条本身不设独立法定刑，定罪与量刑完全转致刑法分则各对应本罪条文。" },
   [.financialFraud,
    .theft,
    .graft,
    .misappropriationOfPublicFunds,
    .stealingStateSecrets,
    .otherSpecificCrime]⟩

@[legal_model] def art287TargetCrimeTerms :
    LegalModel.EnumerationMapping art287TargetCrimes :=
  { entries := [
      ("金融诈骗", [.financialFraud]),
      ("盗窃", [.theft]),
      ("贪污", [.graft]),
      ("挪用公款", [.misappropriationOfPublicFunds]),
      ("窃取国家秘密", [.stealingStateSecrets]),
      ("其他犯罪", [.otherSpecificCrime])] }

/-- 第287条工具型计算机犯罪转致核验事实。 -/
@[legal_model] structure Art287RoutingFacts where
  usedComputerAsInstrument : FactStatus
  targetCrimeStatus : Art287TargetCrime → FactStatus

/-- 按第287条文义顺序检索首个已确证的目标本罪；供转致路由输出。 -/
@[legal_model] def art287SelectTargetCrime (f : Art287RoutingFacts) :
    Option Art287TargetCrime :=
  if f.targetCrimeStatus .financialFraud = .established then some .financialFraud
  else if f.targetCrimeStatus .theft = .established then some .theft
  else if f.targetCrimeStatus .graft = .established then some .graft
  else if f.targetCrimeStatus .misappropriationOfPublicFunds = .established then
    some .misappropriationOfPublicFunds
  else if f.targetCrimeStatus .stealingStateSecrets = .established then
    some .stealingStateSecrets
  else if f.targetCrimeStatus .otherSpecificCrime = .established then
    some .otherSpecificCrime
  else none

/-- 汇总第287条六类目标犯罪析取状态。 -/
@[legal_model] def art287AnyTargetCrime (f : Art287RoutingFacts) : FactStatus :=
  (f.targetCrimeStatus .financialFraud).or
    ((f.targetCrimeStatus .theft).or
      ((f.targetCrimeStatus .graft).or
        ((f.targetCrimeStatus .misappropriationOfPublicFunds).or
          ((f.targetCrimeStatus .stealingStateSecrets).or
            (f.targetCrimeStatus .otherSpecificCrime)))))

/-- 第287条计算机工具型犯罪向刑法分则本罪转致判定模型。 -/
@[legal_model] def art287RouteToSpecificOffence :
    LegalModel (Art287RoutingFacts → FactStatus × Option Art287TargetCrime) :=
  ⟨{ source := art287TargetCrimes.reading.source
     methods := [.literal, .systematic]
     conclusion := "利用计算机作为工具实施金融诈骗、盗窃、贪污、挪用公款、窃取国家秘密或其他犯罪的，一律转致刑法有关本条定罪处罚；若同时触犯第285、286条技术侵入破坏行为则按竞合规则处断。"
     scopeNote := "仅在利用计算机手段与目标犯罪构成均确证时输出转致目标罪类。"
     externalFacts := ["行为人是否利用计算机实施犯罪及所涉具体财产、职务或国家秘密犯罪构成事实。"] },
   fun f =>
     let routed := f.usedComputerAsInstrument.and (art287AnyTargetCrime f)
     if routed = .established then (.established, art287SelectTargetCrime f)
     else (routed, none)⟩

/-! ### 第一节定理群（第285、286、287条） -/

/-- 第285条与第286条自由刑整月数闭区间边界及第285条对第286条“五年（60个月）无罚金分界 vs 三年／七年（36／84个月）附加罚金阶梯”精确结构分歧定理。 -/
theorem art285_vs_art286_custodial_pivot_and_fine_divergence :
    -- 1. 第285条三类档位幅度与罚金属性
    art285BandSpec.expected .criticalIntrusionUpTo36mNoFine = ((1, 36), false, false) ∧
    art285BandSpec.expected .seriousUpTo36mConcurrentOrStandaloneFine = ((1, 36), true, true) ∧
    art285BandSpec.expected .especiallySerious36To84mConcurrentFine = ((36, 84), true, false) ∧
    -- 2. 第286条两档以60个月为分界且自然人两档法定罚金恒为 false
    art286BandSpec.expected .seriousConsequenceUpTo60mNoFine = ((1, 60), false) ∧
    art286BandSpec.expected .especiallySeriousConsequence60To180mNoFine = ((60, 180), false) ∧
    -- 3. withinMonthBounds 在 0/1、36/37、60/61、84/85、180/181 各端点的精确闭区间核对
    withinMonthBounds.expected (1, 36) 0 = false ∧
    withinMonthBounds.expected (1, 36) 1 = true ∧
    withinMonthBounds.expected (1, 36) 36 = true ∧
    withinMonthBounds.expected (1, 36) 37 = false ∧
    withinMonthBounds.expected (36, 84) 35 = false ∧
    withinMonthBounds.expected (36, 84) 36 = true ∧
    withinMonthBounds.expected (36, 84) 84 = true ∧
    withinMonthBounds.expected (36, 84) 85 = false ∧
    withinMonthBounds.expected (1, 60) 60 = true ∧
    withinMonthBounds.expected (1, 60) 61 = false ∧
    withinMonthBounds.expected (60, 180) 59 = false ∧
    withinMonthBounds.expected (60, 180) 60 = true ∧
    withinMonthBounds.expected (60, 180) 180 = true ∧
    withinMonthBounds.expected (60, 180) 181 = false := by
  decide

/-- 第285条第1至4款三通道归责与量刑档位完整充要刻画定理。 -/
theorem art285Evaluation_three_routes_and_critical_zero_plot_iff (f : Art285Facts) :
    let p1 := f.violatedStateRegulations.and (art285AnyCriticalDomain f)
    let p23 := (f.violatedStateRegulations.and f.nonCriticalDataAcquisitionOrControl).or
      (f.providedSpecializedIntrusionControlTool.or f.knowinglyProvidedToolForIntrusionControl)
    (art285Evaluation.expected f =
        (.established, some .especiallySerious36To84mConcurrentFine, f.isUnitOffence) ↔
      p23 = .established ∧ f.especiallySeriousCircumstances = .established) ∧
    (art285Evaluation.expected f =
        (.established, some .seriousUpTo36mConcurrentOrStandaloneFine, f.isUnitOffence) ↔
      p23 = .established ∧
      f.seriousCircumstances = .established ∧
      f.especiallySeriousCircumstances = .negated) ∧
    (art285Evaluation.expected f =
        (.established, some .criticalIntrusionUpTo36mNoFine, f.isUnitOffence) ↔
      p1 = .established ∧
      (p23 = .negated ∨
       (f.seriousCircumstances = .negated ∧ f.especiallySeriousCircumstances = .negated))) := by
  unfold art285Evaluation
  dsimp only
  generalize f.violatedStateRegulations.and (art285AnyCriticalDomain f) = p1
  generalize
    ((f.violatedStateRegulations.and f.nonCriticalDataAcquisitionOrControl).or
      (f.providedSpecializedIntrusionControlTool.or
        f.knowinglyProvidedToolForIntrusionControl)) = p23
  cases p1 <;>
    cases p23 <;>
    cases f.seriousCircumstances <;>
    cases f.especiallySeriousCircumstances <;>
    cases f.isUnitOffence <;>
    simp [FactStatus.and, FactStatus.or]

/-- 第285条第1款关键领域“零情节入罪”对第2至3款普通系统／工具“无严重情节出罪”及第4款单位双罚不对称定理。 -/
theorem art285_critical_vs_noncritical_plot_and_unit_asymmetry :
    let noCrit : Art285CriticalDomain → FactStatus := fun _ => .negated
    -- 1. 侵入国防建设等三类关键领域之一：即使“情节严重/特别严重”均否定，仍成立第1款犯罪
    (∀ d : Art285CriticalDomain,
      art285Evaluation.expected
        ⟨.established, fun x => if x = d then .established else .negated,
         .negated, .negated, .negated, .negated, .negated, false⟩ =
        (.established, some .criticalIntrusionUpTo36mNoFine, false)) ∧
    -- 2. 非关键系统获取数据／控制或提供专门程序工具：若“情节严重/特别严重”均否定，严格出罪（.negated）
    art285Evaluation.expected
      ⟨.established, noCrit, .established, .established, .established, .negated, .negated, true⟩ =
      (.negated, none, false) ∧
    -- 3. 单位提供侵入控制专门工具达情节特别严重：触发单位罚金标记 true 且直接责任人员入 [36, 84] 个月档
    art285Evaluation.expected
      ⟨.negated, noCrit, .negated, .established, .negated, .established, .established, true⟩ =
      (.established, some .especiallySerious36To84mConcurrentFine, true) ∧
    -- 4. 第2款已达情节严重，但情节特别严重尚待查明（.undetermined）→ 定罪确证但刑档失败关闭（none）
    art285Evaluation.expected
      ⟨.established, noCrit, .established, .negated, .negated, .established, .undetermined, false⟩ =
      (.established, none, false) ∧
    -- 5. 第1款关键领域侵入已确证，同时涉嫌第2款但情节严重与否未决 → 定罪确证但刑档保持 none
    art285Evaluation.expected
      ⟨.established, fun x => if x = .nationalDefense then .established else .negated,
       .established, .negated, .negated, .undetermined, .negated, false⟩ =
      (.established, none, false) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro d; cases d <;> decide

/-- 第286条第1至4款三类系统破坏行为与60个月（五年）分界刑档完整充要刻画定理。 -/
theorem art286Evaluation_three_modalities_and_60m_pivot_iff (f : Art286Facts) :
    let conduct :=
      (f.violatedStateRegulations.and
        (f.functionInterferenceUnableToRun.or f.dataOrAppDeleteModifyAdd)).or
        f.intentionallyMadeOrSpreadDestructiveProgram
    (art286Evaluation.expected f =
        (.established, some .especiallySeriousConsequence60To180mNoFine, f.isUnitOffence) ↔
      conduct = .established ∧ f.especiallySeriousConsequence = .established) ∧
    (art286Evaluation.expected f =
        (.established, some .seriousConsequenceUpTo60mNoFine, f.isUnitOffence) ↔
      conduct = .established ∧
      f.seriousConsequence = .established ∧
      f.especiallySeriousConsequence = .negated) ∧
    (art286Evaluation.expected f = (.negated, none, false) ↔
      conduct = .negated ∨
      (f.seriousConsequence = .negated ∧ f.especiallySeriousConsequence = .negated)) := by
  unfold art286Evaluation
  dsimp only
  generalize
    ((f.violatedStateRegulations.and
        (f.functionInterferenceUnableToRun.or f.dataOrAppDeleteModifyAdd)).or
      f.intentionallyMadeOrSpreadDestructiveProgram) = conduct
  cases conduct <;>
    cases f.seriousConsequence <;>
    cases f.especiallySeriousConsequence <;>
    cases f.isUnitOffence <;>
    simp [FactStatus.and, FactStatus.or]

/-- 第287条利用计算机实施金融诈骗、盗窃、贪污、挪用公款、窃取国家秘密或其他犯罪的完整转致充要与全枚举定理。 -/
theorem art287RouteToSpecificOffence_iff_and_completeness :
    (∀ f : Art287RoutingFacts,
      (art287RouteToSpecificOffence.expected f).1 = .established ↔
        f.usedComputerAsInstrument = .established ∧
        art287AnyTargetCrime f = .established) ∧
    (∀ t : Art287TargetCrime,
      art287RouteToSpecificOffence.expected
        ⟨.established, fun x => if x = t then .established else .negated⟩ =
        (.established, some t)) ∧
    (∀ t : Art287TargetCrime,
      art287RouteToSpecificOffence.expected
        ⟨.established, fun x => if x = t then .undetermined else .negated⟩ =
        (.undetermined, none)) ∧
    art287RouteToSpecificOffence.expected
      ⟨.negated, fun _ => .established⟩ = (.negated, none) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro f
    unfold art287RouteToSpecificOffence
    dsimp only
    cases hInst : f.usedComputerAsInstrument <;>
      cases hAny : art287AnyTargetCrime f <;>
      simp [FactStatus.and]
  · intro t; cases t <;> decide
  · intro t; cases t <;> decide

/-! ## 二、第286条之一（`ArticleId.inserted 286 1`）拒不履行信息网络安全管理义务罪 ×《法释〔2019〕15号》第1至6条 -/

/-- 《法释〔2019〕15号》第1条界定的三类“网络服务提供者”法定服务范畴。 -/
@[legal_model, legal_non_action] inductive Art1ProviderKind where
  | accessComputeStorageTransmission
  | networkApplicationService
  | networkPublicService
  deriving DecidableEq, Repr

@[legal_model] def art1ProviderKinds : LegalModel (List Art1ProviderKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 1, "1"⟩,
        "提供下列服务的单位和个人，应当认定为刑法第二百八十六条之一第一款规定的“网络服务提供者”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 1, "1.1"⟩,
         "（一）网络接入、域名注册解析等信息网络接入、计算、存储、传输服务；"⟩,
        .relatedProvision, "第1条第1项底层接入、计算、存储、传输服务。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 1, "1.2"⟩,
         "（二）信息发布、搜索引擎、即时通讯、网络支付、网络预约、网络购物、网络游戏、网络直播、网站建设、安全防护、广告推广、应用商店等信息网络应用服务；"⟩,
        .relatedProvision, "第1条第2项信息网络应用服务。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 1, "1.3"⟩,
         "（三）利用信息网络提供的电子政务、通信、能源、交通、水利、金融、教育、医疗等公共服务。"⟩,
        .relatedProvision, "第1条第3项利用信息网络提供的公共服务。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1"
        "网络服务提供者不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，有下列情形之一的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：",
        .relatedProvision, "刑法第286条之一第1款特殊主体‘网络服务提供者’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第286条之一的‘网络服务提供者’包括提供网络接入计算存储传输服务、信息网络应用服务及网络公共服务的单位和个人三类。"
     scopeNote := "既涵盖单位亦涵盖自然人经营者；单纯终端普通用户不属本罪特殊主体。" },
   [.accessComputeStorageTransmission,
    .networkApplicationService,
    .networkPublicService]⟩

@[legal_model] def art1ProviderKindTerms :
    LegalModel.EnumerationMapping art1ProviderKinds :=
  { entries := [
      ("网络接入", [.accessComputeStorageTransmission]),
      ("信息网络应用服务", [.networkApplicationService]),
      ("公共服务", [.networkPublicService])] }

/-- 《法释〔2019〕15号》第1条网络服务提供者主体适格性核验事实。 -/
@[legal_model] structure Art1ProviderFacts where
  serviceStatus : Art1ProviderKind → FactStatus

/-- 《法释〔2019〕15号》第1条网络服务提供者主体适格性三值判定模型。 -/
@[legal_model] def art1ProviderQualifies : LegalModel (Art1ProviderFacts → FactStatus) :=
  ⟨{ source := art1ProviderKinds.reading.source
     supporting := art1ProviderKinds.reading.supporting
     methods := [.literal]
     conclusion := "提供第1条第1至3项任一类信息网络服务的单位或个人即具备第286条之一的网络服务提供者主体资格。"
     scopeNote := "三类服务均否定者不构成本罪主体。"
     externalFacts := ["行为人或涉案单位实际提供的信息网络技术、应用或公共服务类型。"] },
   fun f =>
     (f.serviceStatus .accessComputeStorageTransmission).or
       ((f.serviceStatus .networkApplicationService).or
         (f.serviceStatus .networkPublicService))⟩

/-- 《法释〔2019〕15号》第2条第1、2款“经监管部门责令采取改正措施而拒不改正”行政前置要素事实。 -/
@[legal_model] structure Art2OrderRefusalFacts where
  issuedWrittenOrderByCompetentRegulator : FactStatus
  orderHasLawOrAdminRegBasis : FactStatus
  measuresAndDeadlineClearAndReasonable : FactStatus
  providerCapableOfCompliance : FactStatus
  refusedToCorrect : FactStatus

/-- 《刑法》第286条之一第1款联读《法释〔2019〕15号》第2条“经监管部门责令采取改正措施而拒不改正”严格前置门禁模型：
必须由网信、电信、公安等法定监管部门以责令整改通知书或其他文书形式下达责令改正指令，
且具备法律或行政法规依据、改正措施及期限明确合理、提供者具备按要求改正的能力而拒不改正；
缺失监管部门责令改正程序或任一实质前提时，前置门禁严格为 `.negated`。 -/
@[legal_model] def art2RegulatorOrderRefusalGate :
    LegalModel (Art2OrderRefusalFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 2, "1"⟩,
        "刑法第二百八十六条之一第一款规定的“监管部门责令采取改正措施”，是指网信、电信、公安等依照法律、行政法规的规定承担信息网络安全监管职责的部门,以责令整改通知书或者其他文书形式,责令网络服务提供者采取改正措施。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 2, "2"⟩,
         "认定“经监管部门责令采取改正措施而拒不改正”，应当综合考虑监管部门责令改正是否具有法律、行政法规依据，改正措施及期限要求是否明确、合理，网络服务提供者是否具有按照要求采取改正措施的能力等因素进行判断。"⟩,
        .relatedProvision, "第2条第2款拒不改正的合法性、合理性与履行能力实质审查要件。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1"
        "网络服务提供者不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，有下列情形之一的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：",
        .relatedProvision, "刑法第286条之一第1款‘经监管部门责令采取改正措施而拒不改正’法定构成要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "‘经监管部门责令采取改正措施而拒不改正’是第286条之一的刚性行政前置要件；未经法定监管部门文书责令改正、缺乏法律行政法规依据或提供者客观上不具备改正能力时，本罪严格不成立。"
     scopeNote := "仅依据部门规章以下文件且无法律、行政法规依据，或口头提示未下文书的，不满足第2条前置要件。"
     externalFacts := ["监管部门职责权限与书面整改通知书、法律行政法规依据、整改期限合理性、技术履行能力及逾期拒不整改事实。"] },
   fun f =>
     FactStatus.all [
       f.issuedWrittenOrderByCompetentRegulator,
       f.orderHasLawOrAdminRegBasis,
       f.measuresAndDeadlineClearAndReasonable,
       f.providerCapableOfCompliance,
       f.refusedToCorrect]⟩

/-- 《刑法》第286条之一第1款第（一）至（四）项明列的四类危害结果／严重情节通道。 -/
@[legal_model, legal_non_action] inductive Art286_1ConsequenceProng where
  | massiveIllegalInfoSpread
  | userInfoLeakSeriousConsequence
  | criminalEvidenceLossSerious
  | otherSeriousCircumstances
  deriving DecidableEq, Repr

@[legal_model] def art286_1ConsequenceProngs :
    LegalModel (List Art286_1ConsequenceProng) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1"
        "网络服务提供者不履行法律、行政法规规定的信息网络安全管理义务，经监管部门责令采取改正措施而拒不改正，有下列情形之一的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.1"
        "（一）致使违法信息大量传播的；",
        .relatedProvision, "第1款第1项致使违法信息大量传播。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.2"
        "（二）致使用户信息泄露，造成严重后果的；",
        .relatedProvision, "第1款第2项致使用户信息泄露造成严重后果。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.3"
        "（三）致使刑事案件证据灭失，情节严重的；",
        .relatedProvision, "第1款第3项致使刑事案件证据灭失情节严重。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.4"
        "（四）有其他严重情节的。",
        .relatedProvision, "第1款第4项其他严重情节。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第286条之一第1款在监管责令拒不改正前提下，并列规定违法信息大量传播、用户信息泄露致严重后果、刑事案件证据灭失情节严重、其他严重情节四类结果要件。"
     scopeNote := "四项要件分由《法释〔2019〕15号》第3条至第6条逐一定量与定性细化。" },
   [.massiveIllegalInfoSpread,
    .userInfoLeakSeriousConsequence,
    .criminalEvidenceLossSerious,
    .otherSeriousCircumstances]⟩

@[legal_model] def art286_1ConsequenceProngTerms :
    LegalModel.EnumerationMapping art286_1ConsequenceProngs :=
  { entries := [
      ("违法信息大量传播", [.massiveIllegalInfoSpread]),
      ("用户信息泄露", [.userInfoLeakSeriousConsequence]),
      ("刑事案件证据灭失", [.criminalEvidenceLossSerious]),
      ("其他严重情节", [.otherSeriousCircumstances])] }

/-- 《法释〔2019〕15号》第3条第（一）至（七）项“致使违法信息大量传播”核验事实。
注：第（一）项违法视频 200 个、第（二）项其他违法信息 2000 个与第（三）项按相应比例折算合计达标，
在非负整数域上等价于无截断线性不等式 `2000 ≤ 10 * illegalVideoCount + otherIllegalInfoCount`。 -/
@[legal_model] structure Art3IllegalInfoFacts where
  illegalVideoCount : Nat
  otherIllegalInfoCount : Nat
  recipientUserAccountCount : Nat
  commGroupMemberAccountCount : Nat
  socialNetworkFollowerAccountCount : Nat
  actualClickCount : Nat
  otherMassiveSpread : FactStatus

/-- 《法释〔2019〕15号》第3条“致使违法信息大量传播”判定模型。 -/
@[legal_model] def art3MassiveIllegalInfoSpread :
    LegalModel (Art3IllegalInfoFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 3, "1"⟩,
        "拒不履行信息网络安全管理义务，具有下列情形之一的，应当认定为刑法第二百八十六条之一第一款第一项规定的“致使违法信息大量传播”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.1"⟩,
         "（一）致使传播违法视频文件二百个以上的；"⟩,
        .relatedProvision, "第3条第1项违法视频文件200个以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.2"⟩,
         "（二）致使传播违法视频文件以外的其他违法信息二千个以上的；"⟩,
        .relatedProvision, "第3条第2项其他违法信息2000个以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.3"⟩,
         "（三）致使传播违法信息，数量虽未达到第一项、第二项规定标准，但是按相应比例折算合计达到有关数量标准的；"⟩,
        .relatedProvision, "第3条第3项1:10比例折算合计达标（10*视频数+其他信息数≥2000）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.4"⟩,
         "（四）致使向二千个以上用户账号传播违法信息的；"⟩,
        .relatedProvision, "第3条第4项向2000个以上用户账号传播。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.5"⟩,
         "（五）致使利用群组成员账号数累计三千以上的通讯群组或者关注人员账号数累计三万以上的社交网络传播违法信息的；"⟩,
        .relatedProvision, "第3条第5项通讯群组成员累计3000以上或社交网络关注账号累计30000以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.6"⟩,
         "（六）致使违法信息实际被点击数达到五万以上的；"⟩,
        .relatedProvision, "第3条第6项实际被点击数50000以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 3, "1.7"⟩,
         "（七）其他致使违法信息大量传播的情形。"⟩,
        .relatedProvision, "第3条第7项兜底情形。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.1"
        "（一）致使违法信息大量传播的；",
        .relatedProvision, "对应刑法第286条之一第1款第1项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "满足 `10 * 视频数 + 其他违法信息数 ≥ 2000`、接收用户账号≥2000、群成员账号累计≥3000、社交网络关注账号累计≥30000、实际点击数≥50000或第7项兜底情形之一的，即成立‘致使违法信息大量传播’。"
     scopeNote := "整数线性组合 `2000 ≤ 10 * v + o` 无损等价覆盖第1项（v≥200）、第2项（o≥2000）及第3项比例折算，消除浮点截断误差。"
     externalFacts := ["违法视频与其他违法信息条数、传播覆盖账号数、群成员数、关注账号数及实际点击数。"] },
   fun f =>
     if 2000 ≤ 10 * f.illegalVideoCount + f.otherIllegalInfoCount ||
        2000 ≤ f.recipientUserAccountCount ||
        3000 ≤ f.commGroupMemberAccountCount ||
        30000 ≤ f.socialNetworkFollowerAccountCount ||
        50000 ≤ f.actualClickCount then
       .established
     else
       f.otherMassiveSpread⟩

/-- 《法释〔2019〕15号》第4条第（一）至（八）项“致使用户信息泄露，造成严重后果”核验事实。
注：第（一）项核心敏感信息500条、第（二）项人身财产安全相关信息5000条、第（三）项其他用户信息50000条
及第（四）项按相应比例折算合计达标，等价于整数线性条件 `50000 ≤ 100 * t1 + 10 * t2 + t3`。 -/
@[legal_model] structure Art4UserInfoLeakFacts where
  userInfoLeaked : FactStatus
  tier1TrackCommCreditAssetCount : Nat
  tier2LodgingRecordHealthTxCount : Nat
  tier3OtherUserInfoCount : Nat
  causedDeathSeriousInjuryMentalOrKidnap : FactStatus
  causedMajorEconomicLoss : FactStatus
  seriouslyDisruptedSocialOrder : FactStatus
  otherSeriousLeakConsequence : FactStatus

/-- 《法释〔2019〕15号》第4条“致使用户信息泄露，造成严重后果”判定模型。 -/
@[legal_model] def art4UserInfoLeakSerious :
    LegalModel (Art4UserInfoLeakFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 4, "1"⟩,
        "拒不履行信息网络安全管理义务，致使用户信息泄露，具有下列情形之一的，应当认定为刑法第二百八十六条之一第一款第二项规定的“造成严重后果”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.1"⟩,
         "（一）致使泄露行踪轨迹信息、通信内容、征信信息、财产信息五百条以上的；"⟩,
        .relatedProvision, "第4条第1项四类高度敏感用户信息500条以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.2"⟩,
         "（二）致使泄露住宿信息、通信记录、健康生理信息、交易信息等其他可能影响人身、财产安全的用户信息五千条以上的；"⟩,
        .relatedProvision, "第4条第2项可能影响人身财产安全用户信息5000条以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.3"⟩,
         "（三）致使泄露第一项、第二项规定以外的用户信息五万条以上的；"⟩,
        .relatedProvision, "第4条第3项普通用户信息50000条以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.4"⟩,
         "（四）数量虽未达到第一项至第三项规定标准，但是按相应比例折算合计达到有关数量标准的；"⟩,
        .relatedProvision, "第4条第4项100:10:1三档整数比例折算合计达50000单位。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.5"⟩,
         "（五）造成他人死亡、重伤、精神失常或者被绑架等严重后果的；"⟩,
        .relatedProvision, "第4条第5项造成严重人身后果。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.6"⟩,
         "（六）造成重大经济损失的；"⟩,
        .relatedProvision, "第4条第6项造成重大经济损失。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.7"⟩,
         "（七）严重扰乱社会秩序的；"⟩,
        .relatedProvision, "第4条第7项严重扰乱社会秩序。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 4, "1.8"⟩,
         "（八）造成其他严重后果的。"⟩,
        .relatedProvision, "第4条第8项兜底严重后果。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.2"
        "（二）致使用户信息泄露，造成严重后果的；",
        .relatedProvision, "对应刑法第286条之一第1款第2项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "以‘致使用户信息泄露’为前提，当三档条数按 `100 * t1 + 10 * t2 + t3 ≥ 50000` 达标（比照侵犯公民个人信息罪50/500/5000条标准的整十倍），或造成死亡重伤精神失常被绑架、重大经济损失、严重扰乱社会秩序等后果之一时成立。"
     scopeNote := "第286条之一用户信息泄露三档条数门槛（500/5000/50000条）恰为《法释〔2017〕10号》第253条之一非法提供获取公民个人信息入罪标准的10倍。"
     externalFacts := ["用户信息泄露因果关系、分档泄露条数及下游人身、经济、社会秩序损害结果。"] },
   fun f =>
     let qtyHit : FactStatus :=
       if 50000 ≤ 100 * f.tier1TrackCommCreditAssetCount +
                  10 * f.tier2LodgingRecordHealthTxCount +
                  f.tier3OtherUserInfoCount then
         .established
       else
         .negated
     let harmHit :=
       qtyHit.or
         (f.causedDeathSeriousInjuryMentalOrKidnap.or
           (f.causedMajorEconomicLoss.or
             (f.seriouslyDisruptedSocialOrder.or f.otherSeriousLeakConsequence)))
     f.userInfoLeaked.and harmHit⟩

/-- 《法释〔2019〕15号》第5条第（一）至（五）项“致使刑事案件证据灭失，情节严重”核验事实。 -/
@[legal_model] structure Art5EvidenceLossFacts where
  lostConvictionOrSentencingEvidence : FactStatus
  majorFourCategoryCrimeCase : FactStatus
  potentialSentenceMonths : Nat
  multipleCriminalEvidenceLosses : FactStatus
  seriouslyAffectedCriminalProcedure : FactStatus
  otherSeriousEvidenceLoss : FactStatus

/-- 《法释〔2019〕15号》第5条“致使刑事案件证据灭失，情节严重”判定模型。 -/
@[legal_model] def art5CriminalEvidenceLossSerious :
    LegalModel (Art5EvidenceLossFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 5, "1"⟩,
        "拒不履行信息网络安全管理义务，致使影响定罪量刑的刑事案件证据灭失，具有下列情形之一的，应当认定为刑法第二百八十六条之一第一款第三项规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 5, "1.1"⟩,
         "（一）造成危害国家安全犯罪、恐怖活动犯罪、黑社会性质组织犯罪、贪污贿赂犯罪案件的证据灭失的；"⟩,
        .relatedProvision, "第5条第1项四类特定重大犯罪案件证据灭失。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 5, "1.2"⟩,
         "（二）造成可能判处五年有期徒刑以上刑罚犯罪案件的证据灭失的；"⟩,
        .relatedProvision, "第5条第2项可能判处五年（60个月）有期徒刑以上刑罚犯罪案件证据灭失。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 5, "1.3"⟩,
         "（三）多次造成刑事案件证据灭失的；"⟩,
        .relatedProvision, "第5条第3项多次造成刑事案件证据灭失。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 5, "1.4"⟩,
         "（四）致使刑事诉讼程序受到严重影响的；"⟩,
        .relatedProvision, "第5条第4项致使刑事诉讼程序受到严重影响。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 5, "1.5"⟩,
         "（五）其他情节严重的情形。"⟩,
        .relatedProvision, "第5条第5项其他情节严重情形。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.3"
        "（三）致使刑事案件证据灭失，情节严重的；",
        .relatedProvision, "对应刑法第286条之一第1款第3项。"⟩]
     methods := [.literal, .systematic]
     conclusion := "须首先满足‘致使影响定罪量刑的刑事案件证据灭失’，并具备四类重大犯罪案件、可能判处60个月以上有期徒刑犯罪案件、多次灭失、严重影响刑诉程序或其他严重情形之一。"
     scopeNote := "灭失的若系不影响定罪量刑的枝节数据，则 `lostConvictionOrSentencingEvidence = .negated`，不成立本项结果。"
     externalFacts := ["灭失电子数据对刑事案件定罪量刑的影响、所涉案件罪名类别或可能判处刑期（整月）、灭失次数及对诉讼程序的影响。"] },
   fun f =>
     let fiveYearHit : FactStatus :=
       if 60 ≤ f.potentialSentenceMonths then .established else .negated
     let prongHit :=
       f.majorFourCategoryCrimeCase.or
         (fiveYearHit.or
           (f.multipleCriminalEvidenceLosses.or
             (f.seriouslyAffectedCriminalProcedure.or f.otherSeriousEvidenceLoss)))
     f.lostConvictionOrSentencingEvidence.and prongHit⟩

/-- 《法释〔2019〕15号》第6条第（一）至（七）项明列的七类“有其他严重情节”。 -/
@[legal_model, legal_non_action] inductive Art6OtherSeriousProng where
  | vastMajorityLogsOrRealNameUnimplemented
  | multipleOrdersRefusedWithinTwoYears
  | servicePrimarilyUsedForIllegalCrime
  | usedForCyberAttackSeriouslyAffectingWorkLife
  | usedForMajorFourOrOtherMajorCrimes
  | publicServiceNetworkDamagedSeriouslyAffectingWorkLife
  | otherSeriousSecurityDutyViolation
  deriving DecidableEq, Repr

@[legal_model] def art6OtherSeriousProngs : LegalModel (List Art6OtherSeriousProng) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 6, "1"⟩,
        "拒不履行信息网络安全管理义务，具有下列情形之一的，应当认定为刑法第二百八十六条之一第一款第四项规定的“有其他严重情节”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.1"⟩,
         "（一）对绝大多数用户日志未留存或者未落实真实身份信息认证义务的；"⟩,
        .relatedProvision, "第6条第1项绝大多数用户日志未留存或未落实实名认证。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.2"⟩,
         "（二）二年内经多次责令改正拒不改正的；"⟩,
        .relatedProvision, "第6条第2项二年内经多次责令改正拒不改正。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.3"⟩,
         "（三）致使信息网络服务被主要用于违法犯罪的；"⟩,
        .relatedProvision, "第6条第3项致使信息网络服务被主要用于违法犯罪。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.4"⟩,
         "（四）致使信息网络服务、网络设施被用于实施网络攻击，严重影响生产、生活的；"⟩,
        .relatedProvision, "第6条第4项致使服务或设施被用于网络攻击严重影响生产生活。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.5"⟩,
         "（五）致使信息网络服务被用于实施危害国家安全犯罪、恐怖活动犯罪、黑社会性质组织犯罪、贪污贿赂犯罪或者其他重大犯罪的；"⟩,
        .relatedProvision, "第6条第5项致使服务被用于实施四类特定犯罪或其他重大犯罪。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.6"⟩,
         "（六）致使国家机关或者通信、能源、交通、水利、金融、教育、医疗等领域提供公共服务的信息网络受到破坏，严重影响生产、生活的；"⟩,
        .relatedProvision, "第6条第6项致使国家机关或八类公共服务信息网络受破坏严重影响生产生活。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 6, "1.7"⟩,
         "（七）其他严重违反信息网络安全管理义务的情形。"⟩,
        .relatedProvision, "第6条第7项兜底严重违反义务情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第6条将未留存绝大多数日志或实名认证、二年内多次责令拒不改正、服务被主要用于违法犯罪、被用于网络攻击或重大犯罪、致公共服务网络受破坏等七类情形列为第286条之一第1款第4项‘其他严重情节’。"
     scopeNote := "上述七项仍须在‘经监管部门责令采取改正措施而拒不改正’总前提下适用。" },
   [.vastMajorityLogsOrRealNameUnimplemented,
    .multipleOrdersRefusedWithinTwoYears,
    .servicePrimarilyUsedForIllegalCrime,
    .usedForCyberAttackSeriouslyAffectingWorkLife,
    .usedForMajorFourOrOtherMajorCrimes,
    .publicServiceNetworkDamagedSeriouslyAffectingWorkLife,
    .otherSeriousSecurityDutyViolation]⟩

@[legal_model] def art6OtherSeriousProngTerms :
    LegalModel.EnumerationMapping art6OtherSeriousProngs :=
  { entries := [
      ("用户日志未留存", [.vastMajorityLogsOrRealNameUnimplemented]),
      ("多次责令改正", [.multipleOrdersRefusedWithinTwoYears]),
      ("主要用于违法犯罪", [.servicePrimarilyUsedForIllegalCrime]),
      ("实施网络攻击", [.usedForCyberAttackSeriouslyAffectingWorkLife]),
      ("危害国家安全犯罪", [.usedForMajorFourOrOtherMajorCrimes]),
      ("提供公共服务", [.publicServiceNetworkDamagedSeriouslyAffectingWorkLife]),
      ("其他严重违反", [.otherSeriousSecurityDutyViolation])] }

/-- 《法释〔2019〕15号》第6条核验事实。 -/
@[legal_model] structure Art6OtherSeriousFacts where
  prongStatus : Art6OtherSeriousProng → FactStatus

/-- 《法释〔2019〕15号》第6条“有其他严重情节”判定模型。 -/
@[legal_model] def art6OtherSeriousDutyBreach :
    LegalModel (Art6OtherSeriousFacts → FactStatus) :=
  ⟨{ source := art6OtherSeriousProngs.reading.source
     supporting := art6OtherSeriousProngs.reading.supporting ++ [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "1.4"
        "（四）有其他严重情节的。",
        .relatedProvision, "对应刑法第286条之一第1款第4项。"⟩]
     methods := [.literal]
     conclusion := "第6条七类严重违反信息网络安全管理义务情形任一成立即满足第286条之一第1款第4项。"
     scopeNote := "全部七项均否定者本通道为 `.negated`。"
     externalFacts := ["用户日志留存与实名制执行率、二年内责令整改次数、平台主要用途及引发网络攻击或重罪情况。"] },
   fun f =>
     (f.prongStatus .vastMajorityLogsOrRealNameUnimplemented).or
       ((f.prongStatus .multipleOrdersRefusedWithinTwoYears).or
         ((f.prongStatus .servicePrimarilyUsedForIllegalCrime).or
           ((f.prongStatus .usedForCyberAttackSeriouslyAffectingWorkLife).or
             ((f.prongStatus .usedForMajorFourOrOtherMajorCrimes).or
               ((f.prongStatus .publicServiceNetworkDamagedSeriouslyAffectingWorkLife).or
                 (f.prongStatus .otherSeriousSecurityDutyViolation))))))⟩

/-- 第286条之一第1至3款拒不履行信息网络安全管理义务罪全要素核验事实。
`concurrentOtherCrimeMaxMonths` 表示同时构成的其他犯罪法定最高有期徒刑整月数（`0` 表示不同时构成其他犯罪）。 -/
@[legal_model] structure Art286_1Facts where
  provider : Art1ProviderFacts
  breachedLawOrAdminRegSecurityDuty : FactStatus
  orderRefusal : Art2OrderRefusalFacts
  prong1IllegalInfo : Art3IllegalInfoFacts
  prong2UserInfoLeak : Art4UserInfoLeakFacts
  prong3EvidenceLoss : Art5EvidenceLossFacts
  prong4OtherSerious : Art6OtherSeriousFacts
  manifestlyMinorNoGreatHarm : FactStatus
  isUnitOffence : Bool
  concurrentOtherCrimeMaxMonths : Nat

/-- 第286条之一第1至3款联读《法释〔2019〕15号》第1至6条、第14至15条综合定罪、单位双罚与择一重罪最高刑期（整月）模型：
- 本罪单独成立时法定最高有期徒刑为 `36` 个月（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）；
- 同时构成其他更重犯罪（`36 < concurrentOtherCrimeMaxMonths`）时依第3款择一重罪处断，输出较重罪最高刑期 `max 36 concurrentOtherCrimeMaxMonths`；
- 依第15条“情节显著轻微危害不大的，不以犯罪论处”，`manifestlyMinorNoGreatHarm = .established` 时严格出罪（`.negated`）。 -/
@[legal_model] def art286_1Evaluation :
    LegalModel (Art286_1Facts → FactStatus × Option Nat × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "3"
        "有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     supporting := [
       ⟨art286_1ConsequenceProngs.reading.source, .relatedProvision,
        "第286条之一第1款主体、法律行政法规义务、责令拒不改正与36个月上限。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 286 1) "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。",
        .relatedProvision, "第286条之一第2款单位双罚制。"⟩,
       ⟨art1ProviderKinds.reading.source, .authoritativeInterpretation, "第1条网络服务提供者范围。"⟩,
       ⟨art2RegulatorOrderRefusalGate.reading.source, .authoritativeInterpretation,
        "第2条经监管部门责令采取改正措施而拒不改正前置条件。"⟩,
       ⟨art3MassiveIllegalInfoSpread.reading.source, .authoritativeInterpretation,
        "第3条致使违法信息大量传播标准。"⟩,
       ⟨art4UserInfoLeakSerious.reading.source, .authoritativeInterpretation,
        "第4条致使用户信息泄露造成严重后果标准。"⟩,
       ⟨art5CriminalEvidenceLossSerious.reading.source, .authoritativeInterpretation,
        "第5条致使刑事案件证据灭失情节严重标准。"⟩,
       ⟨art6OtherSeriousProngs.reading.source, .authoritativeInterpretation,
        "第6条其他严重情节标准。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 14, "1"⟩,
         "单位实施本解释规定的犯罪的，依照本解释规定的相应自然人犯罪的定罪量刑标准，对直接负责的主管人员和其他直接责任人员定罪处罚，并对单位判处罚金。"⟩,
        .authoritativeInterpretation, "第14条单位犯罪适用相应自然人定罪量刑标准。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 15, "1"⟩,
         "综合考虑社会危害程度、认罪悔罪态度等情节，认为犯罪情节轻微的，可以不起诉或者免予刑事处罚；情节显著轻微危害不大的，不以犯罪论处。"⟩,
        .authoritativeInterpretation, "第15条情节显著轻微危害不大不以犯罪论处。"⟩]
     methods := [.literal, .systematic]
     conclusion := "网络服务提供者违反法律或行政法规安全管理义务、经监管部门责令改正而拒不改正、触发四项危害结果之一且非情节显著轻微危害不大的，成立犯罪；同时构成更重犯罪的依较重规定处断。"
     scopeNote := "依第14条单位与自然人统一适用第3至6条量化标准。"
     externalFacts := ["网络服务提供者主体资格、违反法律行政法规事实、监管责令拒不改正事实、四类危害后果量化指标、显著轻微出罪情节及竞合他罪最高刑期。"] },
   fun f =>
     let harms :=
       (art3MassiveIllegalInfoSpread.expected f.prong1IllegalInfo).or
         ((art4UserInfoLeakSerious.expected f.prong2UserInfoLeak).or
           ((art5CriminalEvidenceLossSerious.expected f.prong3EvidenceLoss).or
             (art6OtherSeriousDutyBreach.expected f.prong4OtherSerious)))
     let status := FactStatus.all [
       art1ProviderQualifies.expected f.provider,
       f.breachedLawOrAdminRegSecurityDuty,
       art2RegulatorOrderRefusalGate.expected f.orderRefusal,
       harms,
       f.manifestlyMinorNoGreatHarm.not]
     if status = .established then
       (.established, some (max 36 f.concurrentOtherCrimeMaxMonths), f.isUnitOffence)
     else
       (status, none, false)⟩

/-! ### 第二节定理群（第286条之一 ×《法释〔2019〕15号》第1至6条） -/

/-- 《法释〔2019〕15号》第1条三类网络服务提供者主体适格充要与独立充分性定理。 -/
theorem art1ProviderQualifies_three_categories_iff :
    (∀ f : Art1ProviderFacts,
      art1ProviderQualifies.expected f = .established ↔
        f.serviceStatus .accessComputeStorageTransmission = .established ∨
        f.serviceStatus .networkApplicationService = .established ∨
        f.serviceStatus .networkPublicService = .established) ∧
    (∀ k : Art1ProviderKind,
      art1ProviderQualifies.expected
        ⟨fun x => if x = k then .established else .negated⟩ = .established) ∧
    (∀ k : Art1ProviderKind,
      art1ProviderQualifies.expected
        ⟨fun x => if x = k then .undetermined else .negated⟩ = .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    simp [art1ProviderQualifies, or_eq_established_iff]
  · intro k; cases k <;> decide
  · intro k; cases k <;> decide

/-- 《刑法》第286条之一联读《法释〔2019〕15号》第2条“经监管部门责令采取改正措施而拒不改正”五要件合取充要刻画定理。 -/
theorem art2RegulatorOrderRefusalGate_iff (f : Art2OrderRefusalFacts) :
    art2RegulatorOrderRefusalGate.expected f = .established ↔
      f.issuedWrittenOrderByCompetentRegulator = .established ∧
      f.orderHasLawOrAdminRegBasis = .established ∧
      f.measuresAndDeadlineClearAndReasonable = .established ∧
      f.providerCapableOfCompliance = .established ∧
      f.refusedToCorrect = .established := by
  unfold art2RegulatorOrderRefusalGate
  dsimp only
  cases f.issuedWrittenOrderByCompetentRegulator <;>
    cases f.orderHasLawOrAdminRegBasis <;>
    cases f.measuresAndDeadlineClearAndReasonable <;>
    cases f.providerCapableOfCompliance <;>
    cases f.refusedToCorrect <;>
    simp [FactStatus.all, FactStatus.and]

/-- 《法释〔2019〕15号》第3条“致使违法信息大量传播”充要刻画及全部数量与10:1比例折算 ±1 边界定理。 -/
theorem art3MassiveIllegalInfoSpread_iff_and_boundaries :
    (∀ f : Art3IllegalInfoFacts,
      art3MassiveIllegalInfoSpread.expected f = .established ↔
        2000 ≤ 10 * f.illegalVideoCount + f.otherIllegalInfoCount ∨
        2000 ≤ f.recipientUserAccountCount ∨
        3000 ≤ f.commGroupMemberAccountCount ∨
        30000 ≤ f.socialNetworkFollowerAccountCount ∨
        50000 ≤ f.actualClickCount ∨
        f.otherMassiveSpread = .established) ∧
    let z : Art3IllegalInfoFacts := ⟨0, 0, 0, 0, 0, 0, .negated⟩
    -- 1. 违法视频 199 vs 200 及比例权重锁定 (182*10=1820<2000)
    art3MassiveIllegalInfoSpread.expected { z with illegalVideoCount := 199 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with illegalVideoCount := 200 } = .established ∧
    art3MassiveIllegalInfoSpread.expected { z with illegalVideoCount := 182 } = .negated ∧
    -- 2. 其他违法信息 1999 vs 2000
    art3MassiveIllegalInfoSpread.expected { z with otherIllegalInfoCount := 1999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with otherIllegalInfoCount := 2000 } = .established ∧
    -- 3. 第3项比例折算：100个视频(50%) + 999条其他信息(49.95%) = 1999 < 2000 vs 100个视频 + 1000条 = 2000
    art3MassiveIllegalInfoSpread.expected
      { z with illegalVideoCount := 100, otherIllegalInfoCount := 999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected
      { z with illegalVideoCount := 100, otherIllegalInfoCount := 1000 } = .established ∧
    -- 4. 用户账号 1999 vs 2000、群成员 2999 vs 3000、关注账号 29999 vs 30000、实际点击 49999 vs 50000
    art3MassiveIllegalInfoSpread.expected { z with recipientUserAccountCount := 1999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with recipientUserAccountCount := 2000 } = .established ∧
    art3MassiveIllegalInfoSpread.expected { z with commGroupMemberAccountCount := 2999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with commGroupMemberAccountCount := 3000 } = .established ∧
    art3MassiveIllegalInfoSpread.expected { z with socialNetworkFollowerAccountCount := 29999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with socialNetworkFollowerAccountCount := 30000 } = .established ∧
    art3MassiveIllegalInfoSpread.expected { z with actualClickCount := 49999 } = .negated ∧
    art3MassiveIllegalInfoSpread.expected { z with actualClickCount := 50000 } = .established := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro f
  unfold art3MassiveIllegalInfoSpread
  dsimp only
  by_cases h1 : 2000 ≤ 10 * f.illegalVideoCount + f.otherIllegalInfoCount
  · simp [h1]
  · by_cases h2 : 2000 ≤ f.recipientUserAccountCount
    · simp [h1, h2]
    · by_cases h3 : 3000 ≤ f.commGroupMemberAccountCount
      · simp [h1, h2, h3]
      · by_cases h4 : 30000 ≤ f.socialNetworkFollowerAccountCount
        · simp [h1, h2, h3, h4]
        · by_cases h5 : 50000 ≤ f.actualClickCount
          · simp [h1, h2, h3, h4, h5]
          · cases f.otherMassiveSpread <;> simp [h1, h2, h3, h4, h5]

/-- 《法释〔2019〕15号》第4条“致使用户信息泄露，造成严重后果”充要刻画及500／5000／50000条与100:10:1比例折算 ±1 边界定理。 -/
theorem art4UserInfoLeakSerious_iff_and_boundaries :
    (∀ f : Art4UserInfoLeakFacts,
      art4UserInfoLeakSerious.expected f = .established ↔
        f.userInfoLeaked = .established ∧
        (50000 ≤ 100 * f.tier1TrackCommCreditAssetCount +
                 10 * f.tier2LodgingRecordHealthTxCount +
                 f.tier3OtherUserInfoCount ∨
         f.causedDeathSeriousInjuryMentalOrKidnap = .established ∨
         f.causedMajorEconomicLoss = .established ∨
         f.seriouslyDisruptedSocialOrder = .established ∨
         f.otherSeriousLeakConsequence = .established)) ∧
    let base : Art4UserInfoLeakFacts :=
      ⟨.established, 0, 0, 0, .negated, .negated, .negated, .negated⟩
    -- 1. 第一档敏感信息 499 vs 500 及权重100锁定 (496*100=49600<50000)
    art4UserInfoLeakSerious.expected { base with tier1TrackCommCreditAssetCount := 499 } = .negated ∧
    art4UserInfoLeakSerious.expected { base with tier1TrackCommCreditAssetCount := 500 } = .established ∧
    art4UserInfoLeakSerious.expected { base with tier1TrackCommCreditAssetCount := 496 } = .negated ∧
    -- 2. 第二档人身财产信息 4999 vs 5000 及权重10锁定 (4546*10=45460<50000)
    art4UserInfoLeakSerious.expected { base with tier2LodgingRecordHealthTxCount := 4999 } = .negated ∧
    art4UserInfoLeakSerious.expected { base with tier2LodgingRecordHealthTxCount := 5000 } = .established ∧
    art4UserInfoLeakSerious.expected { base with tier2LodgingRecordHealthTxCount := 4546 } = .negated ∧
    -- 3. 第三档普通用户信息 49999 vs 50000
    art4UserInfoLeakSerious.expected { base with tier3OtherUserInfoCount := 49999 } = .negated ∧
    art4UserInfoLeakSerious.expected { base with tier3OtherUserInfoCount := 50000 } = .established ∧
    -- 4. 第4项三档比例折算：200(40%) + 2000(40%) + 9999(19.998%) = 49999 vs + 10000(20%) = 50000
    art4UserInfoLeakSerious.expected
      { base with
        tier1TrackCommCreditAssetCount := 200
        tier2LodgingRecordHealthTxCount := 2000
        tier3OtherUserInfoCount := 9999 } = .negated ∧
    art4UserInfoLeakSerious.expected
      { base with
        tier1TrackCommCreditAssetCount := 200
        tier2LodgingRecordHealthTxCount := 2000
        tier3OtherUserInfoCount := 10000 } = .established ∧
    -- 5. 无用户信息泄露事实（userInfoLeaked = .negated）时即便条数或损失指标存在亦严格否定
    art4UserInfoLeakSerious.expected
      { base with userInfoLeaked := .negated, tier1TrackCommCreditAssetCount := 1000 } = .negated := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  intro f
  unfold art4UserInfoLeakSerious
  dsimp only
  by_cases hq :
      50000 ≤ 100 * f.tier1TrackCommCreditAssetCount +
              10 * f.tier2LodgingRecordHealthTxCount +
              f.tier3OtherUserInfoCount
  · cases f.userInfoLeaked <;> simp [hq, FactStatus.and, FactStatus.or]
  · cases f.userInfoLeaked <;>
      cases f.causedDeathSeriousInjuryMentalOrKidnap <;>
      cases f.causedMajorEconomicLoss <;>
      cases f.seriouslyDisruptedSocialOrder <;>
      cases f.otherSeriousLeakConsequence <;>
      simp [hq, FactStatus.and, FactStatus.or]

/-- 《法释〔2019〕15号》第5条刑事证据灭失（含可能判处五年即60个月有期徒刑 ±1 月分界）与第6条七类其他严重情节完备性定理。 -/
theorem art5AndArt6EvidenceLossAndOtherSerious_iff_and_60m_cliff :
    (∀ f : Art5EvidenceLossFacts,
      art5CriminalEvidenceLossSerious.expected f = .established ↔
        f.lostConvictionOrSentencingEvidence = .established ∧
        (f.majorFourCategoryCrimeCase = .established ∨
         60 ≤ f.potentialSentenceMonths ∨
         f.multipleCriminalEvidenceLosses = .established ∨
         f.seriouslyAffectedCriminalProcedure = .established ∨
         f.otherSeriousEvidenceLoss = .established)) ∧
    art5CriminalEvidenceLossSerious.expected
      ⟨.established, .negated, 59, .negated, .negated, .negated⟩ = .negated ∧
    art5CriminalEvidenceLossSerious.expected
      ⟨.established, .negated, 60, .negated, .negated, .negated⟩ = .established ∧
    art5CriminalEvidenceLossSerious.expected
      ⟨.negated, .established, 120, .established, .established, .established⟩ = .negated ∧
    (∀ p : Art6OtherSeriousProng,
      art6OtherSeriousDutyBreach.expected
        ⟨fun x => if x = p then .established else .negated⟩ = .established) ∧
    art6OtherSeriousDutyBreach.expected ⟨fun _ => .negated⟩ = .negated := by
  refine ⟨?_, by decide, by decide, by decide, ?_, by decide⟩
  · intro f
    unfold art5CriminalEvidenceLossSerious
    dsimp only
    by_cases hm : 60 ≤ f.potentialSentenceMonths
    · cases f.lostConvictionOrSentencingEvidence <;>
        cases f.majorFourCategoryCrimeCase <;>
        simp [hm, FactStatus.and, FactStatus.or]
    · cases f.lostConvictionOrSentencingEvidence <;>
        cases f.majorFourCategoryCrimeCase <;>
        cases f.multipleCriminalEvidenceLosses <;>
        cases f.seriouslyAffectedCriminalProcedure <;>
        cases f.otherSeriousEvidenceLoss <;>
        simp [hm, FactStatus.and, FactStatus.or]
  · intro p; cases p <;> decide

/-- **第286条之一行政前置刚性阻断核心定理**：
即便网络服务提供者违反法律行政法规安全管理义务，且四类严重后果（海量违法视频传播、核心敏感用户信息大规模泄露、重大刑案定罪量刑证据灭失、七项其他严重情节）**全部同时发生**，只要未经监管部门依法下达责令改正措施（`issuedWrittenOrderByCompetentRegulator = .negated`）或欠缺第2条任一实质改正前提，第286条之一刑事责任一律严格为 `.negated`！ -/
theorem art286_1_no_regulator_order_strictly_negates_despite_all_harms :
    let allProviders : Art1ProviderFacts := ⟨fun _ => .established⟩
    let extremeProng1 : Art3IllegalInfoFacts :=
      ⟨10_000, 100_000, 100_000, 100_000, 1_000_000, 1_000_000, .established⟩
    let extremeProng2 : Art4UserInfoLeakFacts :=
      ⟨.established, 100_000, 100_000, 1_000_000,
       .established, .established, .established, .established⟩
    let extremeProng3 : Art5EvidenceLossFacts :=
      ⟨.established, .established, 180, .established, .established, .established⟩
    let extremeProng4 : Art6OtherSeriousFacts := ⟨fun _ => .established⟩
    let fullOrder : Art2OrderRefusalFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    -- 1. 未经监管部门书面责令采取改正措施 → 即使四类后果全部达极端水平，仍严格 .negated
    art286_1Evaluation.expected
      ⟨allProviders, .established,
       { fullOrder with issuedWrittenOrderByCompetentRegulator := .negated },
       extremeProng1, extremeProng2, extremeProng3, extremeProng4,
       .negated, true, 0⟩ = (.negated, none, false) ∧
    -- 2. 责令改正缺乏法律或行政法规依据 → 严格 .negated
    art286_1Evaluation.expected
      ⟨allProviders, .established,
       { fullOrder with orderHasLawOrAdminRegBasis := .negated },
       extremeProng1, extremeProng2, extremeProng3, extremeProng4,
       .negated, false, 0⟩ = (.negated, none, false) ∧
    -- 3. 提供者客观上不具备按要求采取改正措施的能力 → 严格 .negated
    art286_1Evaluation.expected
      ⟨allProviders, .established,
       { fullOrder with providerCapableOfCompliance := .negated },
       extremeProng1, extremeProng2, extremeProng3, extremeProng4,
       .negated, false, 0⟩ = (.negated, none, false) ∧
    -- 4. 补齐监管责令且拒不改正 → 成立第286条之一（36个月上限，单位双罚）
    art286_1Evaluation.expected
      ⟨allProviders, .established, fullOrder,
       extremeProng1, extremeProng2, extremeProng3, extremeProng4,
       .negated, true, 0⟩ = (.established, some 36, true) := by
  decide

/-- 第286条之一第1至3款综合归责、第15条显著轻微出罪及第3款择一重罪最高刑期竞合充要定理。 -/
theorem art286_1Evaluation_iff_and_heavier_competition (f : Art286_1Facts) :
    (art286_1Evaluation.expected f =
        (.established, some (max 36 f.concurrentOtherCrimeMaxMonths), f.isUnitOffence) ↔
      art1ProviderQualifies.expected f.provider = .established ∧
      f.breachedLawOrAdminRegSecurityDuty = .established ∧
      art2RegulatorOrderRefusalGate.expected f.orderRefusal = .established ∧
      (art3MassiveIllegalInfoSpread.expected f.prong1IllegalInfo = .established ∨
       art4UserInfoLeakSerious.expected f.prong2UserInfoLeak = .established ∨
       art5CriminalEvidenceLossSerious.expected f.prong3EvidenceLoss = .established ∨
       art6OtherSeriousDutyBreach.expected f.prong4OtherSerious = .established) ∧
      f.manifestlyMinorNoGreatHarm = .negated) := by
  rw [← or_eq_established_iff (art5CriminalEvidenceLossSerious.expected f.prong3EvidenceLoss),
      ← or_eq_established_iff (art4UserInfoLeakSerious.expected f.prong2UserInfoLeak),
      ← or_eq_established_iff (art3MassiveIllegalInfoSpread.expected f.prong1IllegalInfo)]
  unfold art286_1Evaluation
  dsimp only
  generalize
    ((art3MassiveIllegalInfoSpread.expected f.prong1IllegalInfo).or
      ((art4UserInfoLeakSerious.expected f.prong2UserInfoLeak).or
        ((art5CriminalEvidenceLossSerious.expected f.prong3EvidenceLoss).or
          (art6OtherSeriousDutyBreach.expected f.prong4OtherSerious)))) = harms
  cases art1ProviderQualifies.expected f.provider <;>
    cases f.breachedLawOrAdminRegSecurityDuty <;>
    cases art2RegulatorOrderRefusalGate.expected f.orderRefusal <;>
    cases harms <;>
    cases f.manifestlyMinorNoGreatHarm <;>
    cases f.isUnitOffence <;>
    simp [FactStatus.all, FactStatus.and, FactStatus.not]

/-! ## 三、第287条之一（`ArticleId.inserted 287 1`）非法利用信息网络罪 ×《法释〔2019〕15号》第7至10条 -/

/-- 《刑法》第287条之一第1款第（一）至（三）项规定的三类预备型信息网络非法利用行为。 -/
@[legal_model, legal_non_action] inductive Art287_1PreparatoryAct where
  | setUpIllegalWebsiteOrCommGroup
  | publishProhibitedOrControlledItemInfo
  | publishInfoForFraudOrIllegalActivity
  deriving DecidableEq, Repr

@[legal_model] def art287_1PreparatoryActs :
    LegalModel (List Art287_1PreparatoryAct) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "1"
        "利用信息网络实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "1.1"
        "（一）设立用于实施诈骗、传授犯罪方法、制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组的；",
        .relatedProvision, "第287条之一第1款第1项设立用于实施违法犯罪活动的网站、通讯群组。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "1.2"
        "（二）发布有关制作或者销售毒品、枪支、淫秽物品等违禁物品、管制物品或者其他违法犯罪信息的；",
        .relatedProvision, "第287条之一第1款第2项发布违禁物品、管制物品或其他违法犯罪信息。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "1.3"
        "（三）为实施诈骗等违法犯罪活动发布信息的。",
        .relatedProvision, "第287条之一第1款第3项为实施诈骗等违法犯罪活动发布信息。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 8, "1"⟩,
         "以实施违法犯罪活动为目的而设立或者设立后主要用于实施违法犯罪活动的网站、通讯群组，应当认定为刑法第二百八十七条之一第一款第一项规定的“用于实施诈骗、传授犯罪方法、制作或者销售违禁物品、管制物品等违法犯罪活动的网站、通讯群组”。"⟩,
        .authoritativeInterpretation, "第8条明确设立时目的违法与设立后主要用于违法犯罪均属第1项。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 9, "1"⟩,
         "利用信息网络提供信息的链接、截屏、二维码、访问账号密码及其他指引访问服务的，应当认定为刑法第二百八十七条之一第一款第二项、第三项规定的“发布信息”。"⟩,
        .authoritativeInterpretation, "第9条明确提供链接、截屏、二维码、访问账号密码等指引访问服务均属‘发布信息’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第287条之一规制设立违法犯罪网站或通讯群组（含设立后主要用于违法犯罪）、发布违禁或管制物品等违法犯罪信息、为实施诈骗等违法犯罪活动发布信息（含链接、二维码、账号密码等指引服务）三类行为。"
     scopeNote := "实质已着手实施下游诈骗、贩毒、传授犯罪方法等正犯行为且构成更重犯罪的，依第3款择一重罪处断。" },
   [.setUpIllegalWebsiteOrCommGroup,
    .publishProhibitedOrControlledItemInfo,
    .publishInfoForFraudOrIllegalActivity]⟩

@[legal_model] def art287_1PreparatoryActTerms :
    LegalModel.EnumerationMapping art287_1PreparatoryActs :=
  { entries := [
      ("网站、通讯群组", [.setUpIllegalWebsiteOrCommGroup]),
      ("毒品、枪支、淫秽物品", [.publishProhibitedOrControlledItemInfo]),
      ("为实施诈骗等", [.publishInfoForFraudOrIllegalActivity])] }

/-- 《法释〔2019〕15号》第7条关于第287条之一“违法犯罪”外延界定事实。 -/
@[legal_model] structure Art7ConductTypeFacts where
  constitutesCrime : FactStatus
  isSpecialPartTypeUnlawfulActBelowCrimeThreshold : FactStatus

/-- 《法释〔2019〕15号》第7条“违法犯罪”概念边界模型：
涵盖已构成犯罪的行为，以及属于《刑法》分则规定的行为类型但尚未达到入罪标准的违法行为；
不属于刑法分则行为类型的纯民事违约或一般行政违规被严格排除。 -/
@[legal_model] def art7IllegalCrimeConceptScope :
    LegalModel (Art7ConductTypeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 7, "1"⟩,
        "刑法第二百八十七条之一规定的“违法犯罪”，包括犯罪行为和属于刑法分则规定的行为类型但尚未构成犯罪的违法行为。"⟩
     supporting := [
       ⟨art287_1PreparatoryActs.reading.source, .relatedProvision,
        "解释刑法第287条之一第1款中的‘违法犯罪’概念。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第287条之一所涉‘违法犯罪’限于犯罪行为与刑法分则同类型违法行为两类，防止将非刑法分则行为类型的一般行政违法泛化入罪。"
     scopeNote := "此宽口径仅适用于第287条之一‘违法犯罪’；第287条之二帮信罪明文要求‘他人利用信息网络实施犯罪’，不适用第7条未达犯罪程度的一般违法扩张（第12条第2款5倍客观无法查证例外除外）。"
     externalFacts := ["所涉目标行为是否构成犯罪，或是否属于刑法分则规定的行为类型。"] },
   fun f => f.constitutesCrime.or f.isSpecialPartTypeUnlawfulActBelowCrimeThreshold⟩

/-- 《法释〔2019〕15号》第10条第（一）至（七）项（含第4项4个子目）非法利用信息网络罪“情节严重”量化与定性事实。
`illegalGainFen` 以整数“分”计（1万元 = `1_000_000` 分）。 -/
@[legal_model] structure Art10SeriousFacts where
  impersonatedStateOrganOrFinancialInstWebsite : FactStatus
  illegalWebsiteCount : Nat
  websiteRegisteredAccountCount : Nat
  illegalCommGroupCount : Nat
  commGroupMemberAccountCount : Nat
  websitePublishedInfoCount : Nat
  targetUserAccountCount : Nat
  targetGroupMemberCount : Nat
  socialNetworkFollowerCount : Nat
  illegalGainFen : Nat
  priorCyberAdminPenaltyWithinTwoYears : FactStatus
  otherSeriousIllegalNetworkUse : FactStatus

/-- 《法释〔2019〕15号》第10条非法利用信息网络“情节严重”判定模型。 -/
@[legal_model] def art10IllegalNetworkUseSerious :
    LegalModel (Art10SeriousFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 10, "1"⟩,
        "非法利用信息网络，具有下列情形之一的，应当认定为刑法第二百八十七条之一第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.1"⟩,
         "（一）假冒国家机关、金融机构名义，设立用于实施违法犯罪活动的网站的；"⟩,
        .relatedProvision, "第10条第1项假冒国家机关、金融机构名义设立网站。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.2"⟩,
         "（二）设立用于实施违法犯罪活动的网站，数量达到三个以上或者注册账号数累计达到二千以上的；"⟩,
        .relatedProvision, "第10条第2项网站3个以上或注册账号累计2000以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.3"⟩,
         "（三）设立用于实施违法犯罪活动的通讯群组，数量达到五个以上或者群组成员账号数累计达到一千以上的；"⟩,
        .relatedProvision, "第10条第3项通讯群组5个以上或群组成员账号累计1000以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.4"⟩,
         "（四）发布有关违法犯罪的信息或者为实施违法犯罪活动发布信息，具有下列情形之一的："⟩,
        .relatedProvision, "第10条第4项发布违法犯罪信息四类数量门槛统领句。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.4.1"⟩,
         "1.在网站上发布有关信息一百条以上的；"⟩,
        .relatedProvision, "第10条第4项第1目网站发布信息100条以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.4.2"⟩,
         "2.向二千个以上用户账号发送有关信息的；"⟩,
        .relatedProvision, "第10条第4项第2目向2000个以上用户账号发送。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.4.3"⟩,
         "3.向群组成员数累计达到三千以上的通讯群组发送有关信息的；"⟩,
        .relatedProvision, "第10条第4项第3目向群成员累计3000以上的通讯群组发送。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.4.4"⟩,
         "4.利用关注人员账号数累计达到三万以上的社交网络传播有关信息的；"⟩,
        .relatedProvision, "第10条第4项第4目利用关注账号累计30000以上的社交网络传播。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.5"⟩,
         "（五）违法所得一万元以上的；"⟩,
        .relatedProvision, "第10条第5项违法所得1万元（1,000,000分）以上。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.6"⟩,
         "（六）二年内曾因非法利用信息网络、帮助信息网络犯罪活动、危害计算机信息系统安全受过行政处罚，又非法利用信息网络的；"⟩,
        .relatedProvision, "第10条第6项二年内受过三类网络违法行政处罚又非法利用信息网络（无附加数额门槛）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 10, "1.7"⟩,
         "（七）其他情节严重的情形。"⟩,
        .relatedProvision, "第10条第7项兜底严重情节。"⟩,
       ⟨art287_1PreparatoryActs.reading.source, .relatedProvision,
        "对应刑法第287条之一第1款‘情节严重’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "假冒国家机关或金融机构设站、设站≥3个或注册账号≥2000、设群≥5个或群成员≥1000、网站发帖≥100或发送账号≥2000或发送群成员≥3000或社交关注≥30000、违法所得≥1,000,000分、二年内受过三类网络行政处罚再犯或具其他严重情节的，均认定为‘情节严重’。"
     scopeNote := "注意第10条第6项文义直接规定‘二年内曾因……受过行政处罚，又非法利用信息网络的’即属情节严重，未设折半数额门槛（但仍受第15条‘情节显著轻微危害不大的，不以犯罪论处’节制）。"
     assumptions := ["金额以整数分核计，1万元 = 1,000,000分。"]
     externalFacts := ["假冒名义事实、涉案网站与群组个数、注册与群成员账号数、发布与传播覆盖数、违法所得分值及二年内行政处罚记录。"] },
   fun f =>
     if 3 ≤ f.illegalWebsiteCount ||
        2000 ≤ f.websiteRegisteredAccountCount ||
        5 ≤ f.illegalCommGroupCount ||
        1000 ≤ f.commGroupMemberAccountCount ||
        100 ≤ f.websitePublishedInfoCount ||
        2000 ≤ f.targetUserAccountCount ||
        3000 ≤ f.targetGroupMemberCount ||
        30000 ≤ f.socialNetworkFollowerCount ||
        1_000_000 ≤ f.illegalGainFen then
       .established
     else
       f.impersonatedStateOrganOrFinancialInstWebsite.or
         (f.priorCyberAdminPenaltyWithinTwoYears.or f.otherSeriousIllegalNetworkUse)⟩

/-- 第287条之一第1至3款非法利用信息网络罪综合核验事实。 -/
@[legal_model] structure Art287_1Facts where
  conductScope : Art7ConductTypeFacts
  actStatus : Art287_1PreparatoryAct → FactStatus
  seriousPlot : Art10SeriousFacts
  manifestlyMinorNoGreatHarm : FactStatus
  isUnitOffence : Bool
  concurrentOtherCrimeMaxMonths : Nat

/-- 汇总第287条之一第1款三类行为方式析取状态。 -/
@[legal_model] def art287_1AnyAct (f : Art287_1Facts) : FactStatus :=
  (f.actStatus .setUpIllegalWebsiteOrCommGroup).or
    ((f.actStatus .publishProhibitedOrControlledItemInfo).or
      (f.actStatus .publishInfoForFraudOrIllegalActivity))

/-- 第287条之一第1至3款联读《法释〔2019〕15号》第7至10条、第14至15条综合定罪、单位双罚与择一重罪最高刑期（整月）模型。 -/
@[legal_model] def art287_1Evaluation :
    LegalModel (Art287_1Facts → FactStatus × Option Nat × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "3"
        "有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     supporting := [
       ⟨art287_1PreparatoryActs.reading.source, .relatedProvision,
        "第287条之一第1款三类行为与36个月以下有期徒刑或拘役并处或单处罚金。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 1) "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。",
        .relatedProvision, "第287条之一第2款单位双罚制。"⟩,
       ⟨art7IllegalCrimeConceptScope.reading.source, .authoritativeInterpretation,
        "第7条‘违法犯罪’外延界定。"⟩,
       ⟨art10IllegalNetworkUseSerious.reading.source, .authoritativeInterpretation,
        "第10条‘情节严重’标准。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 14, "1"⟩,
         "单位实施本解释规定的犯罪的，依照本解释规定的相应自然人犯罪的定罪量刑标准，对直接负责的主管人员和其他直接责任人员定罪处罚，并对单位判处罚金。"⟩,
        .authoritativeInterpretation, "第14条单位犯罪适用相应自然人定罪量刑标准。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 15, "1"⟩,
         "综合考虑社会危害程度、认罪悔罪态度等情节，认为犯罪情节轻微的，可以不起诉或者免予刑事处罚；情节显著轻微危害不大的，不以犯罪论处。"⟩,
        .authoritativeInterpretation, "第15条情节显著轻微危害不大不以犯罪论处。"⟩]
     methods := [.literal, .systematic]
     conclusion := "目标活动属第7条‘违法犯罪’范畴、实施第287条之一第1款三类行为之一、达第10条‘情节严重’且非情节显著轻微危害不大的，成立犯罪；同时构成其他更重犯罪的依较重规定处断（`max 36 concurrentOtherCrimeMaxMonths`）。"
     scopeNote := "例如设立用于非法获取、出售或提供公民个人信息的网站、通讯群组同时构成第253条之一侵犯公民个人信息罪且达情节特别严重（84个月）时，依第3款按较重规定处断。"
     externalFacts := ["所涉违法犯罪行为类型属性、三类网络利用行为、第10条严重情节指标、显著轻微出罪事由、单位属性及竞合他罪最高刑期。"] },
   fun f =>
     let status := FactStatus.all [
       art7IllegalCrimeConceptScope.expected f.conductScope,
       art287_1AnyAct f,
       art10IllegalNetworkUseSerious.expected f.seriousPlot,
       f.manifestlyMinorNoGreatHarm.not]
     if status = .established then
       (.established, some (max 36 f.concurrentOtherCrimeMaxMonths), f.isUnitOffence)
     else
       (status, none, false)⟩

/-! ### 第三节定理群（第287条之一 ×《法释〔2019〕15号》第7至10条） -/

/-- 《法释〔2019〕15号》第7条“违法犯罪”包含犯罪与刑法分则行为类型一般违法、排除非分则行为类型违规的充要定理。 -/
theorem art7IllegalCrimeConceptScope_iff_and_exclusion :
    (∀ f : Art7ConductTypeFacts,
      art7IllegalCrimeConceptScope.expected f = .established ↔
        f.constitutesCrime = .established ∨
        f.isSpecialPartTypeUnlawfulActBelowCrimeThreshold = .established) ∧
    art7IllegalCrimeConceptScope.expected ⟨.negated, .established⟩ = .established ∧
    art7IllegalCrimeConceptScope.expected ⟨.negated, .negated⟩ = .negated ∧
    art7IllegalCrimeConceptScope.expected ⟨.negated, .undetermined⟩ = .undetermined := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro f
  simp [art7IllegalCrimeConceptScope, or_eq_established_iff]

/-- 《法释〔2019〕15号》第10条非法利用信息网络“情节严重”全通道充要刻画定理。 -/
theorem art10IllegalNetworkUseSerious_iff (f : Art10SeriousFacts) :
    art10IllegalNetworkUseSerious.expected f = .established ↔
      3 ≤ f.illegalWebsiteCount ∨
      2000 ≤ f.websiteRegisteredAccountCount ∨
      5 ≤ f.illegalCommGroupCount ∨
      1000 ≤ f.commGroupMemberAccountCount ∨
      100 ≤ f.websitePublishedInfoCount ∨
      2000 ≤ f.targetUserAccountCount ∨
      3000 ≤ f.targetGroupMemberCount ∨
      30000 ≤ f.socialNetworkFollowerCount ∨
      1_000_000 ≤ f.illegalGainFen ∨
      f.impersonatedStateOrganOrFinancialInstWebsite = .established ∨
      f.priorCyberAdminPenaltyWithinTwoYears = .established ∨
      f.otherSeriousIllegalNetworkUse = .established := by
  unfold art10IllegalNetworkUseSerious
  dsimp only
  by_cases h1 : 3 ≤ f.illegalWebsiteCount
  · simp [h1]
  · by_cases h2 : 2000 ≤ f.websiteRegisteredAccountCount
    · simp [h1, h2]
    · by_cases h3 : 5 ≤ f.illegalCommGroupCount
      · simp [h1, h2, h3]
      · by_cases h4 : 1000 ≤ f.commGroupMemberAccountCount
        · simp [h1, h2, h3, h4]
        · by_cases h5 : 100 ≤ f.websitePublishedInfoCount
          · simp [h1, h2, h3, h4, h5]
          · by_cases h6 : 2000 ≤ f.targetUserAccountCount
            · simp [h1, h2, h3, h4, h5, h6]
            · by_cases h7 : 3000 ≤ f.targetGroupMemberCount
              · simp [h1, h2, h3, h4, h5, h6, h7]
              · by_cases h8 : 30000 ≤ f.socialNetworkFollowerCount
                · simp [h1, h2, h3, h4, h5, h6, h7, h8]
                · by_cases h9 : 1_000_000 ≤ f.illegalGainFen
                  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
                  · cases f.impersonatedStateOrganOrFinancialInstWebsite <;>
                      cases f.priorCyberAdminPenaltyWithinTwoYears <;>
                      cases f.otherSeriousIllegalNetworkUse <;>
                      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, FactStatus.or]

/-- 《法释〔2019〕15号》第10条九项定量阈值（网站3个、注册账号2000、群组5个、群成员1000、网站发帖100、发送账号2000、目标群成员3000、社交关注30000、违法所得 `1_000_000` 分）±1 精确悬崖与第6项二年内行政处罚再犯零数额入罪定理。 -/
theorem art10_all_nine_cliffs_and_two_year_recidivism :
    let z : Art10SeriousFacts :=
      ⟨.negated, 0, 0, 0, 0, 0, 0, 0, 0, 0, .negated, .negated⟩
    art10IllegalNetworkUseSerious.expected { z with illegalWebsiteCount := 2 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with illegalWebsiteCount := 3 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with websiteRegisteredAccountCount := 1999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with websiteRegisteredAccountCount := 2000 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with illegalCommGroupCount := 4 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with illegalCommGroupCount := 5 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with commGroupMemberAccountCount := 999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with commGroupMemberAccountCount := 1000 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with websitePublishedInfoCount := 99 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with websitePublishedInfoCount := 100 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with targetUserAccountCount := 1999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with targetUserAccountCount := 2000 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with targetGroupMemberCount := 2999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with targetGroupMemberCount := 3000 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with socialNetworkFollowerCount := 29999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with socialNetworkFollowerCount := 30000 } = .established ∧
    art10IllegalNetworkUseSerious.expected { z with illegalGainFen := 999_999 } = .negated ∧
    art10IllegalNetworkUseSerious.expected { z with illegalGainFen := 1_000_000 } = .established ∧
    -- 二年内受过三类网络违法行政处罚又实施非法利用信息网络行为：即使全部9项数量与金额均未达常规起点，仍成立“情节严重”
    art10IllegalNetworkUseSerious.expected
      { z with illegalWebsiteCount := 1, priorCyberAdminPenaltyWithinTwoYears := .established } =
      .established ∧
    art10IllegalNetworkUseSerious.expected
      { z with impersonatedStateOrganOrFinancialInstWebsite := .established } = .established := by
  decide

/-- 《法释〔2019〕15号》第10条全九维数量与违法所得分值单调性定理：任一数量或违法所得增加绝不会使已成立的“情节严重”降格。 -/
theorem art10_count_and_fen_monotonicity (a b : Art10SeriousFacts)
    (h1 : a.illegalWebsiteCount ≤ b.illegalWebsiteCount)
    (h2 : a.websiteRegisteredAccountCount ≤ b.websiteRegisteredAccountCount)
    (h3 : a.illegalCommGroupCount ≤ b.illegalCommGroupCount)
    (h4 : a.commGroupMemberAccountCount ≤ b.commGroupMemberAccountCount)
    (h5 : a.websitePublishedInfoCount ≤ b.websitePublishedInfoCount)
    (h6 : a.targetUserAccountCount ≤ b.targetUserAccountCount)
    (h7 : a.targetGroupMemberCount ≤ b.targetGroupMemberCount)
    (h8 : a.socialNetworkFollowerCount ≤ b.socialNetworkFollowerCount)
    (h9 : a.illegalGainFen ≤ b.illegalGainFen)
    (hImp : a.impersonatedStateOrganOrFinancialInstWebsite =
            b.impersonatedStateOrganOrFinancialInstWebsite)
    (hRec : a.priorCyberAdminPenaltyWithinTwoYears = b.priorCyberAdminPenaltyWithinTwoYears)
    (hOth : a.otherSeriousIllegalNetworkUse = b.otherSeriousIllegalNetworkUse)
    (hEst : art10IllegalNetworkUseSerious.expected a = .established) :
    art10IllegalNetworkUseSerious.expected b = .established := by
  rw [art10IllegalNetworkUseSerious_iff] at hEst ⊢
  rcases hEst with c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hImp ▸ c10))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hRec ▸ c11)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hOth ▸ c12)))))))))))

/-- 第287条之一第1至3款综合定罪、三类行为覆盖与第3款择一重罪处断充要定理。 -/
theorem art287_1Evaluation_iff_and_heavier_competition :
    (∀ f : Art287_1Facts,
      art287_1Evaluation.expected f =
        (.established, some (max 36 f.concurrentOtherCrimeMaxMonths), f.isUnitOffence) ↔
        art7IllegalCrimeConceptScope.expected f.conductScope = .established ∧
        art287_1AnyAct f = .established ∧
        art10IllegalNetworkUseSerious.expected f.seriousPlot = .established ∧
        f.manifestlyMinorNoGreatHarm = .negated) ∧
    (∀ act : Art287_1PreparatoryAct,
      art287_1Evaluation.expected
        ⟨⟨.negated, .established⟩,
         fun x => if x = act then .established else .negated,
         ⟨.negated, 3, 0, 0, 0, 0, 0, 0, 0, 0, .negated, .negated⟩,
         .negated, false, 84⟩ = (.established, some 84, false)) := by
  refine ⟨?_, ?_⟩
  · intro f
    unfold art287_1Evaluation
    dsimp only
    cases h7 : art7IllegalCrimeConceptScope.expected f.conductScope <;>
      cases ha : art287_1AnyAct f <;>
      cases h10 : art10IllegalNetworkUseSerious.expected f.seriousPlot <;>
      cases hm : f.manifestlyMinorNoGreatHarm <;>
      cases hu : f.isUnitOffence <;>
      simp [FactStatus.all, FactStatus.and, FactStatus.not]
  · intro act; cases act <;> decide

/-! ## 四、第287条之二（`ArticleId.inserted 287 2`）帮助信息网络犯罪活动罪（“帮信罪”）×《法释〔2019〕15号》第11至18条 -/

/-- 《刑法》第287条之二第1款明列的六类技术支持与犯罪帮助方式。 -/
@[legal_model, legal_non_action] inductive Art287_2AidModality where
  | internetAccess
  | serverHosting
  | networkStorage
  | commTransmissionOrOtherTechSupport
  | adPromotion
  | paymentSettlementOrOtherAid
  deriving DecidableEq, Repr

@[legal_model] def art287_2AidModalities : LegalModel (List Art287_2AidModality) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 2) "1"
        "明知他人利用信息网络实施犯罪，为其犯罪提供互联网接入、服务器托管、网络存储、通讯传输等技术支持，或者提供广告推广、支付结算等帮助，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "第287条之二第1款将帮信行为划分为互联网接入、服务器托管、网络存储、通讯传输等技术支持，以及广告推广、支付结算等帮助共六类代表性方式。"
     scopeNote := "事前通谋并深度参与上游犯罪分赃或实行行为构成上游犯罪共犯且处罚更重的，依第3款择一重罪处断。" },
   [.internetAccess,
    .serverHosting,
    .networkStorage,
    .commTransmissionOrOtherTechSupport,
    .adPromotion,
    .paymentSettlementOrOtherAid]⟩

@[legal_model] def art287_2AidModalityTerms :
    LegalModel.EnumerationMapping art287_2AidModalities :=
  { entries := [
      ("互联网接入", [.internetAccess]),
      ("服务器托管", [.serverHosting]),
      ("网络存储", [.networkStorage]),
      ("通讯传输等技术支持", [.commTransmissionOrOtherTechSupport]),
      ("广告推广", [.adPromotion]),
      ("支付结算等帮助", [.paymentSettlementOrOtherAid])] }

/-- 《法释〔2019〕15号》第11条第（一）至（七）项明列的七类“明知他人利用信息网络实施犯罪”推定情形。 -/
@[legal_model, legal_non_action] inductive Art11KnowingPresumptionProng where
  | persistedAfterRegulatorNotice
  | failedStatutoryDutyAfterReport
  | obviouslyAbnormalPriceOrMethod
  | providedDedicatedIllegalProgramOrTool
  | evadedSupervisionOrInvestigation
  | aidedOthersToEvadeSupervision
  | otherSufficientKnowingGrounds
  deriving DecidableEq, Repr

@[legal_model] def art11KnowingPresumptionProngs :
    LegalModel (List Art11KnowingPresumptionProng) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 11, "1"⟩,
        "为他人实施犯罪提供技术支持或者帮助，具有下列情形之一的，可以认定行为人明知他人利用信息网络实施犯罪，但是有相反证据的除外："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.1"⟩,
         "（一）经监管部门告知后仍然实施有关行为的；"⟩,
        .relatedProvision, "第11条第1项经监管部门告知后仍实施。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.2"⟩,
         "（二）接到举报后不履行法定管理职责的；"⟩,
        .relatedProvision, "第11条第2项接到举报后不履行法定管理职责。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.3"⟩,
         "（三）交易价格或者方式明显异常的；"⟩,
        .relatedProvision, "第11条第3项交易价格或者方式明显异常。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.4"⟩,
         "（四）提供专门用于违法犯罪的程序、工具或者其他技术支持、帮助的；"⟩,
        .relatedProvision, "第11条第4项提供专门用于违法犯罪的程序、工具或其他支持帮助。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.5"⟩,
         "（五）频繁采用隐蔽上网、加密通信、销毁数据等措施或者使用虚假身份，逃避监管或者规避调查的；"⟩,
        .relatedProvision, "第11条第5项频繁隐蔽上网、加密通信、销毁数据或虚假身份逃避监管调查。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.6"⟩,
         "（六）为他人逃避监管或者规避调查提供技术支持、帮助的；"⟩,
        .relatedProvision, "第11条第6项为他人逃避监管或规避调查提供技术支持帮助。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 11, "1.7"⟩,
         "（七）其他足以认定行为人明知的情形。"⟩,
        .relatedProvision, "第11条第7项其他足以认定明知的情形（含直接供述确证等）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第11条列明监管告知后仍实施、接举报不履职、交易价格方式明显异常、提供专门违法犯罪程序工具、自身逃避监管调查、帮他人逃避监管调查及其他足以认定情形共七类可反驳的‘明知’推定事由。"
     scopeNote := "七类推定一律受第11条统领句‘但是有相反证据的除外’刚性约束。" },
   [.persistedAfterRegulatorNotice,
    .failedStatutoryDutyAfterReport,
    .obviouslyAbnormalPriceOrMethod,
    .providedDedicatedIllegalProgramOrTool,
    .evadedSupervisionOrInvestigation,
    .aidedOthersToEvadeSupervision,
    .otherSufficientKnowingGrounds]⟩

@[legal_model] def art11KnowingPresumptionProngTerms :
    LegalModel.EnumerationMapping art11KnowingPresumptionProngs :=
  { entries := [
      ("经监管部门告知后", [.persistedAfterRegulatorNotice]),
      ("接到举报后", [.failedStatutoryDutyAfterReport]),
      ("明显异常", [.obviouslyAbnormalPriceOrMethod]),
      ("专门用于违法犯罪", [.providedDedicatedIllegalProgramOrTool]),
      ("隐蔽上网", [.evadedSupervisionOrInvestigation]),
      ("为他人逃避监管", [.aidedOthersToEvadeSupervision]),
      ("其他足以认定", [.otherSufficientKnowingGrounds])] }

/-- 《法释〔2019〕15号》第11条推认信号、相反证据与《法发〔2025〕12号》第5点全案综合“明知”认定事实：
- `presumptionStatus`：第11条七类客观推定事由的查证状态；
- `contraryEvidence`：第11条但书“但是有相反证据的除外”中针对推定的相反证据状态（仅阻断第11条推认通道，不当然证明行为人主观不知）；
- `comprehensiveKnowingFinding`：结合行为时间、方式、次数、工具、规避监管、非法获利及行为人认知能力、职业身份、既往经历、与被帮助对象关系及供述辩解等作出的最终三值“明知”综合认定。 -/
@[legal_model] structure Art11KnowingFacts where
  presumptionStatus : Art11KnowingPresumptionProng → FactStatus
  contraryEvidence : FactStatus
  comprehensiveKnowingFinding : FactStatus

/-- 帮信罪“明知”三层区分核验输出：
1. `presumptionBasisAvailable`：第11条推认依据是否可用（任一推定事由确证且排除相反证据时为 `.established`，有相反证据时推认依据被阻断为 `.negated`）；
2. `rebuttalEffect`：第11条但书反证阻断作用状态（`.established` 表示第11条推认通道被反证阻断，不直接等同于证明主观不知）；
3. `finalKnowingFinding`：经全案综合判断得出的最终三值“明知”事实认定（独立进入第287条之二定罪门槛）。 -/
@[legal_model] structure Art11KnowingAssessment where
  presumptionBasisAvailable : FactStatus
  rebuttalEffect : FactStatus
  finalKnowingFinding : FactStatus
  deriving DecidableEq, Repr

/-- 汇总第11条七类推定事由析取状态。 -/
@[legal_model] def art11AnyPresumption (f : Art11KnowingFacts) : FactStatus :=
  (f.presumptionStatus .persistedAfterRegulatorNotice).or
    ((f.presumptionStatus .failedStatutoryDutyAfterReport).or
      ((f.presumptionStatus .obviouslyAbnormalPriceOrMethod).or
        ((f.presumptionStatus .providedDedicatedIllegalProgramOrTool).or
          ((f.presumptionStatus .evadedSupervisionOrInvestigation).or
            ((f.presumptionStatus .aidedOthersToEvadeSupervision).or
              (f.presumptionStatus .otherSufficientKnowingGrounds))))))

/-- 《法释〔2019〕15号》第11条与《法发〔2025〕12号》第5点“明知”三层区分核验模型：
1. `presumptionBasisAvailable` 仅刻画第11条推认依据是否可用：任一推定事由确证且相反证据标否时为 `.established`，相反证据待查时为 `.undetermined`，相反证据成立或无推定事由时为 `.negated`；
2. `rebuttalEffect` 独立记录第11条但书反证阻断作用：相反证据成立仅阻断第11条推认通道，不当然证明行为人主观不知；
3. `finalKnowingFinding` 独立承载结合认知能力、职业身份、既往经历及供述辩解等作出的最终三值“明知”综合认定，避免从推认依据可用直接跳入定罪。 -/
@[legal_model] def art11KnowingDetermination :
    LegalModel (Art11KnowingFacts → Art11KnowingAssessment) :=
  ⟨{ source := art11KnowingPresumptionProngs.reading.source
     supporting := art11KnowingPresumptionProngs.reading.supporting ++ [
       ⟨art287_2AidModalities.reading.source, .relatedProvision,
        "对应刑法第287条之二第1款‘明知他人利用信息网络实施犯罪’主观要件。"⟩,
       ⟨⟨⟨.pending "fafa_2025_12"
            "最高人民法院、最高人民检察院、公安部关于办理帮助信息网络犯罪活动等刑事案件有关问题的意见",
            "2025-07-28", 5, "1"⟩,
         "认定刑法第二百八十七条之二规定的“明知他人利用信息网络实施犯罪”，应当根据行为人提供帮助的时间、方式、次数、工具、相关行为是否违反法律禁止性规定、行为人是否逃避监管或者规避调查以及非法获利等情况，结合行为人的认知能力、职业身份、既往经历、与被帮助对象的关系及其供述和辩解等综合认定。"⟩,
        .authoritativeInterpretation,
        "两高一部2025年意见第5点：须结合行为人认知能力、职业身份、既往经历及供述辩解等全案综合认定‘明知’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "将第11条推认依据可用性、但书反证对推认通道的阻断作用与最终全案综合‘明知’认定三层分离：推认依据可用不直接替代最终‘明知’认定；反证成立阻断第11条推认通道，但不当然证明行为人主观不知。"
     scopeNote := "下游第287条之二定罪门槛仅消费最终综合认定 `finalKnowingFinding`，而不以 `presumptionBasisAvailable` 径行定罪。"
     externalFacts := ["监管告知、举报记录、交易价格方式异常度、工具专门性、隐蔽加密销毁措施、针对推定的相反证据，以及结合认知能力、职业身份、既往经历与供辩等形成的最终综合‘明知’认定。"] },
   fun f =>
     { presumptionBasisAvailable := (art11AnyPresumption f).and f.contraryEvidence.not
       rebuttalEffect := f.contraryEvidence
       finalKnowingFinding := f.comprehensiveKnowingFinding }⟩

/-- 《法释〔2019〕15号》第13条上游被帮助对象犯罪行为确认及程序状态事实。 -/
@[legal_model] structure Art13UpstreamFacts where
  upstreamCriminalActConfirmed : FactStatus
  assistedPersonNotYetArrested : Bool
  assistedPersonNotYetAdjudicated : Bool
  assistedPersonExemptUnderAgeOrIncapacity : Bool

/-- 《法释〔2019〕15号》第13条上游犯罪行为确认独立性判定模型：
只要被帮助对象实施的符合刑法分则犯罪客观阶层的行为可以确认，其尚未到案、尚未依法裁判
或者因未达刑事责任年龄等原因依法未予追究刑事责任，均不影响帮信罪上游犯罪前提的成立。 -/
@[legal_model] def art13UpstreamCrimeConfirmed :
    LegalModel (Art13UpstreamFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 13, "1"⟩,
        "被帮助对象实施的犯罪行为可以确认，但尚未到案、尚未依法裁判或者因未达到刑事责任年龄等原因依法未予追究刑事责任的，不影响帮助信息网络犯罪活动罪的认定。"⟩
     supporting := [
       ⟨art287_2AidModalities.reading.source, .relatedProvision,
        "解释刑法第287条之二第1款‘他人利用信息网络实施犯罪’的认定尺度。"⟩]
     methods := [.literal, .systematic]
     conclusion := "帮信罪对上游‘实施犯罪’采取限制从属性立场：以被帮助对象客观违法犯罪行为可以确认为准，不以被帮助人到案、生效判决或具备刑事责任年龄为前提。"
     scopeNote := "若被帮助对象行为尚未查证是否达犯罪程度，转入第12条第2款客观条件限制5倍标准核验。"
     externalFacts := ["上游被帮助对象实施犯罪行为的客观证据及被帮助人到案、裁判或责任年龄状态。"] },
   fun f => f.upstreamCriminalActConfirmed⟩

/-- 《法释〔2019〕15号》第16条单笔涉案行为记录（供跨次数量或数额累计计算）。 -/
@[legal_model] structure Art16Episode where
  quantityOrAmount : Nat
  alreadyHandled : Bool
  independentlyCriminalOrWithinTwoYears : Bool

/-- 《法释〔2019〕15号》第16条多次实施拒不履行义务、非法利用信息网络、帮信行为的数量或数额累计模型：
仅累计**未经处理**（`!alreadyHandled`）且**单独构成犯罪依法应追诉或二年内多次实施**（`independentlyCriminalOrWithinTwoYears`）的笔数。 -/
@[legal_model] def art16CumulativeTotal : LegalModel (List Art16Episode → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 16, "1"⟩,
        "多次拒不履行信息网络安全管理义务、非法利用信息网络、帮助信息网络犯罪活动构成犯罪，依法应当追诉的，或者二年内多次实施前述行为未经处理的，数量或者数额累计计算。"⟩
     methods := [.literal]
     conclusion := "已受行政或刑事处理的过往行为不得重复累计；超过二年且单笔未构成犯罪的陈旧未经处理行为亦不纳入两年累计窗口。"
     scopeNote := "适用于第286条之一、第287条之一、第287条之二全部数量（对象数、条数、点击数）与金额（分）指标的前置汇总。"
     externalFacts := ["历次涉案行为的数量或金额分值、是否已受处理及行为发生时间是否在二年追诉累计窗口内。"] },
   fun episodes =>
     episodes.foldl
       (fun acc ep =>
         if !ep.alreadyHandled && ep.independentlyCriminalOrWithinTwoYears then
           acc + ep.quantityOrAmount
         else
           acc)
       0⟩

/-- 《法释〔2019〕15号》第12条第1款与第2款界定的帮信罪三类入罪制式。 -/
@[legal_model, legal_non_action] inductive Art12AidRegime where
  | standardVerifiedUpstream1x
  | twoYearAdminRecidivistVerifiedUpstream
  | unverifiedUpstreamObjectiveLimit5x
  deriving DecidableEq, Repr

@[legal_model] def art12AidRegimes : LegalModel (List Art12AidRegime) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 12, "1"⟩,
        "明知他人利用信息网络实施犯罪，为其犯罪提供帮助，具有下列情形之一的，应当认定为刑法第二百八十七条之二第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.2"⟩,
         "（二）支付结算金额二十万元以上的；"⟩,
        .relatedProvision, "第12条第1款常规1倍查证上游犯罪标准（代表项：支付结算20万元）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.5"⟩,
         "（五）二年内曾因非法利用信息网络、帮助信息网络犯罪活动、危害计算机信息系统安全受过行政处罚，又帮助信息网络犯罪活动的；"⟩,
        .relatedProvision, "第12条第1款第5项二年内三类网络违法行政处罚再犯通道。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "2"⟩,
         "实施前款规定的行为，确因客观条件限制无法查证被帮助对象是否达到犯罪的程度，但相关数额总计达到前款第二项至第四项规定标准五倍以上，或者造成特别严重后果的，应当以帮助信息网络犯罪活动罪追究行为人的刑事责任。"⟩,
        .relatedProvision, "第12条第2款客观条件限制无法查证上游达犯罪程度时的5倍标准或特别严重后果通道。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第12条确立帮信罪三制式入罪体系：上游犯罪已确认时的1倍常规标准（第1款第1至4、6、7项）、上游犯罪已确认且二年内曾受三类网络违法行政处罚再犯通道（第1款第5项），以及确因客观条件限制无法查证被帮助对象是否达犯罪程度时的5倍高门槛或特别严重后果例外（第2款）。"
     scopeNote := "若已查明被帮助对象行为确未达到犯罪程度（而非因客观条件限制无法查证），则既不满足第1款亦不满足第2款，帮信罪严格不成立。" },
   [.standardVerifiedUpstream1x,
    .twoYearAdminRecidivistVerifiedUpstream,
    .unverifiedUpstreamObjectiveLimit5x]⟩

@[legal_model] def art12AidRegimeTerms :
    LegalModel.EnumerationMapping art12AidRegimes :=
  { entries := [
      ("二十万元以上", [.standardVerifiedUpstream1x]),
      ("受过行政处罚", [.twoYearAdminRecidivistVerifiedUpstream]),
      ("五倍以上", [.unverifiedUpstreamObjectiveLimit5x])] }

/-- 《法释〔2019〕15号》第12条第1、2款帮信罪入罪核验事实（金额统一以整数“分”计：
`1×` 支付结算20万元 = `20_000_000`分、广告推广提供资金5万元 = `5_000_000`分、违法所得1万元 = `1_000_000`分；
`5×` 支付结算100万元 = `100_000_000`分、广告推广提供资金25万元 = `25_000_000`分、违法所得5万元 = `5_000_000`分）。 -/
@[legal_model] structure Art12AidFacts where
  upstream : Art13UpstreamFacts
  objectiveLimitCannotVerifyUpstreamCrimeDegree : FactStatus
  assistedObjectCount : Nat
  paymentSettlementFen : Nat
  adPromotionFundingFen : Nat
  illegalGainFen : Nat
  priorCyberAdminPenaltyWithinTwoYears : FactStatus
  upstreamCausedSeriousConsequence : FactStatus
  otherSeriousAidCircumstance : FactStatus
  causedEspeciallySeriousConsequence : FactStatus

/-- 《法释〔2019〕15号》第12条第1款常规1倍定量与定性严重情节汇总函数。 -/
@[legal_model] def art12Std1xPlotStatus (f : Art12AidFacts) : FactStatus :=
  if 3 ≤ f.assistedObjectCount ||
     20_000_000 ≤ f.paymentSettlementFen ||
     5_000_000 ≤ f.adPromotionFundingFen ||
     1_000_000 ≤ f.illegalGainFen then
    .established
  else
    f.upstreamCausedSeriousConsequence.or
      (f.otherSeriousAidCircumstance.or f.causedEspeciallySeriousConsequence)

/-- 《法释〔2019〕15号》第12条第2款客观无法查证上游达犯罪程度时的5倍金额或特别严重后果汇总函数。 -/
@[legal_model] def art12FiveXPlotStatus (f : Art12AidFacts) : FactStatus :=
  if 100_000_000 ≤ f.paymentSettlementFen ||
     25_000_000 ≤ f.adPromotionFundingFen ||
     5_000_000 ≤ f.illegalGainFen then
    .established
  else
    f.causedEspeciallySeriousConsequence

/-- 《法释〔2019〕15号》第12条第1款与第2款帮信罪三制式定量定性判定模型：
1. 当上游犯罪行为已确认（`art13UpstreamCrimeConfirmed = .established`）：
   - 满足第1款第1至4项（帮助对象≥3个，或支付结算≥`20_000_000`分，或广告资金≥`5_000_000`分，或违法所得≥`1_000_000`分）或第6、7项的，按 `.standardVerifiedUpstream1x` 入罪；
   - 未达上述1倍常规指标但满足第1款第5项（二年内受过三类网络行政处罚又实施帮信）的，按 `.twoYearAdminRecidivistVerifiedUpstream` 入罪；
2. 当上游犯罪行为未能直接确认，但确因客观条件限制无法查证被帮助对象是否达到犯罪程度（`objectiveLimitCannotVerifyUpstreamCrimeDegree = .established`）：
   - 仅当第2至4项相关数额总计达到**五倍以上**（支付结算≥`100_000_000`分 = 100万元，或广告资金≥`25_000_000`分 = 25万元，或违法所得≥`5_000_000`分 = 5万元）或造成**特别严重后果**时，按 `.unverifiedUpstreamObjectiveLimit5x` 入罪（此时帮助对象≥3个、二年内行政处罚再犯或一般严重后果均不足以触发第2款！）。 -/
@[legal_model] def art12AidSeriousDetermination :
    LegalModel (Art12AidFacts → FactStatus × Option Art12AidRegime) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 12, "2"⟩,
        "实施前款规定的行为，确因客观条件限制无法查证被帮助对象是否达到犯罪的程度，但相关数额总计达到前款第二项至第四项规定标准五倍以上，或者造成特别严重后果的，应当以帮助信息网络犯罪活动罪追究行为人的刑事责任。"⟩
     supporting := [
       ⟨art12AidRegimes.reading.source, .relatedProvision,
        "第12条第1款帮信罪‘情节严重’统领条款。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.1"⟩,
         "（一）为三个以上对象提供帮助的；"⟩,
        .relatedProvision, "第12条第1款第1项为3个以上对象提供帮助。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.2"⟩,
         "（二）支付结算金额二十万元以上的；"⟩,
        .relatedProvision, "第12条第1款第2项支付结算20万元（20,000,000分）以上（5倍为100万元=100,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.3"⟩,
         "（三）以投放广告等方式提供资金五万元以上的；"⟩,
        .relatedProvision, "第12条第1款第3项广告推广提供资金5万元（5,000,000分）以上（5倍为25万元=25,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.4"⟩,
         "（四）违法所得一万元以上的；"⟩,
        .relatedProvision, "第12条第1款第4项违法所得1万元（1,000,000分）以上（5倍为5万元=5,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.5"⟩,
         "（五）二年内曾因非法利用信息网络、帮助信息网络犯罪活动、危害计算机信息系统安全受过行政处罚，又帮助信息网络犯罪活动的；"⟩,
        .relatedProvision, "第12条第1款第5项二年内受过三类网络行政处罚再犯。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.6"⟩,
         "（六）被帮助对象实施的犯罪造成严重后果的；"⟩,
        .relatedProvision, "第12条第1款第6项被帮助对象犯罪造成严重后果。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 12, "1.7"⟩,
         "（七）其他情节严重的情形。"⟩,
        .relatedProvision, "第12条第1款第7项其他情节严重情形。"⟩,
       ⟨art13UpstreamCrimeConfirmed.reading.source, .relatedProvision,
        "第13条上游犯罪行为确认与未到案、未裁判、未达责任年龄无关。"⟩,
       ⟨art287_2AidModalities.reading.source, .relatedProvision,
        "对应刑法第287条之二第1款‘情节严重’。"⟩]
     methods := [.literal, .systematic]
     conclusion := "严格区分上游查证属实时的1倍／行政再犯规则与客观限制无法查证上游达犯罪程度时的5倍规则（100万／25万／5万元或特别严重后果），杜绝在未查证上游犯罪且无5倍金额时仅凭帮助3人或行政前科入罪。"
     scopeNote := "第12条第2款明文限定‘达到前款第二项至第四项规定标准五倍以上’，故第1项（3个对象）与第5项（二年内行政处罚）不在第2款可五倍折算或替代的范围内。"
     assumptions := ["全部金额以整数分（1元=100分）精确比较。"]
     externalFacts := ["上游犯罪查证状态、客观查证受限事实、被帮助对象人数、支付结算分值、广告推广资金分值、违法所得分值、二年内网络行政处罚记录及后果严重程度。"] },
   fun f =>
     let up := art13UpstreamCrimeConfirmed.expected f.upstream
     let rStd := up.and (art12Std1xPlotStatus f)
     let rRec := up.and f.priorCyberAdminPenaltyWithinTwoYears
     let r5x := f.objectiveLimitCannotVerifyUpstreamCrimeDegree.and (art12FiveXPlotStatus f)
     if rStd = .established then
       (.established, some .standardVerifiedUpstream1x)
     else if rRec = .established then
       (.established, some .twoYearAdminRecidivistVerifiedUpstream)
     else if r5x = .established then
       (.established, some .unverifiedUpstreamObjectiveLimit5x)
     else
       ((rStd.or rRec).or r5x, none)⟩

/-- 《法释〔2019〕15号》第17条联读《刑法》第37条之一、第72条第2款规定的两类预防再犯罪处分措施。 -/
@[legal_model, legal_non_action] inductive Art17PreventiveMeasure where
  | occupationalProhibition36To60m
  | surveillanceOrProbationRestrainingOrder
  deriving DecidableEq, Repr

@[legal_model] def art17PreventiveMeasures : LegalModel (List Art17PreventiveMeasure) :=
  ⟨{ source := ⟨⟨.pending "fashi_2019_15"
          "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
          "2019-11-01", 17, "1"⟩,
        "对于实施本解释规定的犯罪被判处刑罚的，可以根据犯罪情况和预防再犯罪的需要，依法宣告职业禁止；被判处管制、宣告缓刑的，可以根据犯罪情况，依法宣告禁止令。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 37 1) "1"
        "因利用职业便利实施犯罪，或者实施违背职业要求的特定义务的犯罪被判处刑罚的，人民法院可以根据犯罪情况和预防再犯罪的需要，禁止其自刑罚执行完毕之日或者假释之日起从事相关职业，期限为三年至五年。",
        .relatedProvision, "刑法第37条之一第1款三年至五年（36至60个月）从业禁止。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 72 "2"
        "宣告缓刑，可以根据犯罪情况，同时禁止犯罪分子在缓刑考验期限内从事特定活动，进入特定区域、场所，接触特定的人。",
        .relatedProvision, "刑法第72条第2款缓刑考验期内禁止从事特定活动（如特定网络接入或运营活动）的禁止令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "实施《法释〔2019〕15号》所涉网络犯罪被判处刑罚的，可依第37条之一宣告36至60个月职业禁止；被判处管制或宣告缓刑的，可宣告禁止从事特定网络活动等禁止令。"
     scopeNote := "职业禁止适用于刑罚执行完毕或假释后3至5年，禁止令适用于管制执行或缓刑考验期内。" },
   [.occupationalProhibition36To60m,
    .surveillanceOrProbationRestrainingOrder]⟩

@[legal_model] def art17PreventiveMeasureTerms :
    LegalModel.EnumerationMapping art17PreventiveMeasures :=
  { entries := [
      ("依法宣告职业禁止", [.occupationalProhibition36To60m]),
      ("依法宣告禁止令", [.surveillanceOrProbationRestrainingOrder])] }

/-- 《法释〔2019〕15号》第17条职业禁止与禁止令合法性核验事实。 -/
@[legal_model] structure Art17MeasureFacts where
  measure : Art17PreventiveMeasure
  sentencedToCriminalPenalty : FactStatus
  usedOccupationalConvenienceOrBreachedSpecificDuty : FactStatus
  preventiveOrCaseNeed : FactStatus
  prohibitionMonths : Nat
  sentencedToSurveillanceOrProbation : FactStatus

/-- 《法释〔2019〕15号》第17条联读《刑法》第37条之一第1款、第72条第2款职业禁止（36至60个月）与禁止令适用合法性模型。 -/
@[legal_model] def art17PreventiveMeasureValid :
    LegalModel (Art17MeasureFacts → FactStatus) :=
  ⟨{ source := art17PreventiveMeasures.reading.source
     supporting := art17PreventiveMeasures.reading.supporting ++ [
       ⟨withinMonthBounds.reading.source, .relatedProvision,
        "三年至五年职业禁止期限包含36个月与60个月本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "宣告职业禁止必须同时满足被判处刑罚（免予刑事处罚者除外）、利用职业便利或违背职业特定义务、预防再犯罪需要且期限在[36, 60]个月闭区间内；宣告禁止令必须以被判处管制或宣告缓刑及犯罪情况需要为前提。"
     scopeNote := "违反职业禁止决定情节严重的依第37条之一第2款转依第313条拒不执行判决、裁定罪定罪处罚；违反缓刑禁止令情节严重的依第77条第2款撤销缓刑。"
     externalFacts := ["所宣告措施类别、是否被判处刑罚、职业便利或特定义务违反事实、预防再犯罪需要、宣告月数及是否适用管制或缓刑。"] },
   fun f =>
     match f.measure with
     | .occupationalProhibition36To60m =>
       if withinMonthBounds.expected (36, 60) f.prohibitionMonths then
         FactStatus.all [
           f.sentencedToCriminalPenalty,
           f.usedOccupationalConvenienceOrBreachedSpecificDuty,
           f.preventiveOrCaseNeed]
       else
         .negated
     | .surveillanceOrProbationRestrainingOrder =>
       FactStatus.all [
         f.sentencedToSurveillanceOrProbation,
         f.preventiveOrCaseNeed]⟩

/-- 第287条之二第1至3款帮助信息网络犯罪活动罪综合核验事实。 -/
@[legal_model] structure Art287_2Facts where
  aidModalityStatus : Art287_2AidModality → FactStatus
  knowing : Art11KnowingFacts
  aidThresholds : Art12AidFacts
  manifestlyMinorNoGreatHarm : FactStatus
  isUnitOffence : Bool
  concurrentOtherCrimeMaxMonths : Nat

/-- 汇总第287条之二第1款六类技术支持或帮助行为析取状态。 -/
@[legal_model] def art287_2AnyAidModality (f : Art287_2Facts) : FactStatus :=
  (f.aidModalityStatus .internetAccess).or
    ((f.aidModalityStatus .serverHosting).or
      ((f.aidModalityStatus .networkStorage).or
        ((f.aidModalityStatus .commTransmissionOrOtherTechSupport).or
          ((f.aidModalityStatus .adPromotion).or
            (f.aidModalityStatus .paymentSettlementOrOtherAid)))))

/-- 第287条之二第1至3款联读《法释〔2019〕15号》第11至15条、第18条综合定罪、入罪制式归属、择一重罪最高刑期（整月）与单位双罚模型。 -/
@[legal_model] def art287_2Evaluation :
    LegalModel
      (Art287_2Facts → FactStatus × Option Art12AidRegime × Option Nat × Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 2) "3"
        "有前两款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     supporting := [
       ⟨art287_2AidModalities.reading.source, .relatedProvision,
        "第287条之二第1款帮信罪构成要件与36个月以下有期徒刑或拘役并处或单处罚金。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 287 2) "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。",
        .relatedProvision, "第287条之二第2款单位双罚制。"⟩,
       ⟨art11KnowingPresumptionProngs.reading.source, .authoritativeInterpretation,
        "第11条七类‘明知’推认依据与但书相反证据阻断。"⟩,
       ⟨⟨⟨.pending "fafa_2025_12"
            "最高人民法院、最高人民检察院、公安部关于办理帮助信息网络犯罪活动等刑事案件有关问题的意见",
            "2025-07-28", 5, "1"⟩,
         "认定刑法第二百八十七条之二规定的“明知他人利用信息网络实施犯罪”，应当根据行为人提供帮助的时间、方式、次数、工具、相关行为是否违反法律禁止性规定、行为人是否逃避监管或者规避调查以及非法获利等情况，结合行为人的认知能力、职业身份、既往经历、与被帮助对象的关系及其供述和辩解等综合认定。"⟩,
        .authoritativeInterpretation, "两高一部2025年意见第5点：全案综合认定‘明知’后方进入定罪门槛。"⟩,
       ⟨art12AidRegimes.reading.source, .authoritativeInterpretation,
        "第12条第1款常规1倍与行政再犯入罪标准。"⟩,
       ⟨art12AidSeriousDetermination.reading.source, .authoritativeInterpretation,
        "第12条第2款客观无法查证上游达犯罪程度时的5倍标准。"⟩,
       ⟨art13UpstreamCrimeConfirmed.reading.source, .authoritativeInterpretation,
        "第13条上游犯罪行为确认规则。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 14, "1"⟩,
         "单位实施本解释规定的犯罪的，依照本解释规定的相应自然人犯罪的定罪量刑标准，对直接负责的主管人员和其他直接责任人员定罪处罚，并对单位判处罚金。"⟩,
        .authoritativeInterpretation, "第14条单位犯罪适用相应自然人标准。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 15, "1"⟩,
         "综合考虑社会危害程度、认罪悔罪态度等情节，认为犯罪情节轻微的，可以不起诉或者免予刑事处罚；情节显著轻微危害不大的，不以犯罪论处。"⟩,
        .authoritativeInterpretation, "第15条显著轻微不以犯罪论处。"⟩,
       ⟨⟨⟨.pending "fashi_2019_15"
            "最高人民法院、最高人民检察院关于办理非法利用信息网络、帮助信息网络犯罪活动等刑事案件适用法律若干问题的解释",
            "2019-11-01", 18, "1"⟩,
         "对于实施本解释规定的犯罪的，应当综合考虑犯罪的危害程度、违法所得数额以及被告人的前科情况、认罪悔罪态度等，依法判处罚金。"⟩,
        .authoritativeInterpretation, "第18条罚金刑综合裁量基准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "同时具备六类技术支持或帮助行为之一、经全案综合认定确认的‘明知’（`finalKnowingFinding = .established`，不得仅凭第11条推认依据可用直接跳过综合认定）、第12条三制式之一的严重情节且非情节显著轻微危害不大的，成立帮信罪；同时构成诈骗共犯、掩饰隐瞒犯罪所得罪等更重犯罪时依第3款按较重规定处断。"
     scopeNote := "第11条推认依据可用性与反证阻断作用由 `art11KnowingDetermination` 独立核验；定罪门槛消费最终综合认定 `finalKnowingFinding`。罚金具体金额依第18条综合裁量。"
     externalFacts := ["技术支持或帮助行为类别、第11条推认信号与相反证据、全案综合‘明知’认定、第12条三制式数额与情节、第15条显著轻微情节、单位属性及竞合他罪最高刑期。"] },
   fun f =>
     let aidOut := art12AidSeriousDetermination.expected f.aidThresholds
     let knowingOut := art11KnowingDetermination.expected f.knowing
     let status := FactStatus.all [
       art287_2AnyAidModality f,
       knowingOut.finalKnowingFinding,
       aidOut.1,
       f.manifestlyMinorNoGreatHarm.not]
     if status = .established then
       (.established, aidOut.2, some (max 36 f.concurrentOtherCrimeMaxMonths), f.isUnitOffence)
     else
       (status, none, none, false)⟩

/-! ### 第四节定理群（第287条之二 ×《法释〔2019〕15号》第11至18条 ×《法发〔2025〕12号》第5点） -/

/-- **《法释〔2019〕15号》第11条与《法发〔2025〕12号》第5点“明知”三层分离全称定理**：
1. **推认依据可用性**：`presumptionBasisAvailable = .established` 当且仅当第11条七类推定事由任一确证且相反证据标否，且七类情形任一单独确证时均使推认依据可用；
2. **反证作用仅阻断推认通道、不当然证明主观不知**：当 `contraryEvidence = .established` 时，对任意七类信号与任意全案综合认定 `k`，`rebuttalEffect = .established` 且第11条推认依据被阻断（`presumptionBasisAvailable = .negated`），但最终综合认定 `finalKnowingFinding` 严格保持 `k`（不会因阻断特定推定而被强制改写为 `.negated`）；相反证据待查时推认依据保持 `.undetermined`；
3. **最终明知认定独立性**：对任意推定信号与反证状态，`finalKnowingFinding` 严格等于 `f.comprehensiveKnowingFinding`，同一推认信号下最终待核（`.undetermined`）、已核（`.established`）与明确否定（`.negated`）严格可区分。 -/
theorem art11KnowingDetermination_three_layer_separation_iff :
    (∀ f : Art11KnowingFacts,
      (art11KnowingDetermination.expected f).presumptionBasisAvailable = .established ↔
        art11AnyPresumption f = .established ∧ f.contraryEvidence = .negated) ∧
    (∀ f : Art11KnowingFacts,
      (art11KnowingDetermination.expected f).rebuttalEffect = f.contraryEvidence ∧
      (art11KnowingDetermination.expected f).finalKnowingFinding = f.comprehensiveKnowingFinding) ∧
    -- 1. 七类推认事由逐项使推认依据可用（contraryEvidence = .negated），但最终综合认定待核时不自动跃升为已认定
    (∀ p : Art11KnowingPresumptionProng,
      art11KnowingDetermination.expected
        ⟨fun x => if x = p then .established else .negated, .negated, .undetermined⟩ =
        ⟨.established, .negated, .undetermined⟩) ∧
    -- 2. 反证成立（contraryEvidence = .established）阻断全部七类推认通道，但对任意最终综合认定 k 不强行推出不知
    (∀ (ps : Art11KnowingPresumptionProng → FactStatus) (k : FactStatus),
      art11KnowingDetermination.expected ⟨ps, .established, k⟩ =
        ⟨.negated, .established, k⟩) ∧
    -- 3. 七项全真且有相反证据但全案未否定明知时：推认依据被阻断（.negated），最终认定保持待核（.undetermined）而非 .negated
    art11KnowingDetermination.expected
      ⟨fun _ => .established, .established, .undetermined⟩ =
      ⟨.negated, .established, .undetermined⟩ ∧
    -- 4. 相反证据待查（.undetermined）时推认依据保持 .undetermined
    art11KnowingDetermination.expected
      ⟨fun _ => .established, .undetermined, .undetermined⟩ =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro f
    unfold art11KnowingDetermination
    dsimp only
    cases hp : art11AnyPresumption f <;>
      cases hc : f.contraryEvidence <;>
      simp [FactStatus.and, FactStatus.not]
  · intro f
    exact ⟨rfl, rfl⟩
  · intro p
    cases p <;> decide
  · intro ps k
    unfold art11KnowingDetermination
    dsimp only
    cases art11AnyPresumption ⟨ps, .established, k⟩ <;>
      simp [FactStatus.and, FactStatus.not]

/-- 《法释〔2019〕15号》第13条上游犯罪行为确认与被帮助人未到案、未依法裁判或因未达刑事责任年龄免责完全独立定理。 -/
theorem art13UpstreamCrimeConfirmed_invariant_under_non_prosecution
    (s : FactStatus) (atLarge unadjudicated underageExempt : Bool) :
    art13UpstreamCrimeConfirmed.expected
      ⟨s, atLarge, unadjudicated, underageExempt⟩ = s := by
  rfl

/-- 《法释〔2019〕15号》第16条跨次累计规则精确剔除已受处理笔数与超二年非犯罪陈旧笔数定理。 -/
theorem art16CumulativeTotal_excludes_handled_and_stale :
    art16CumulativeTotal.expected
      [⟨12_000_000, false, true⟩,   -- 二年内未经处理：计入 12万元
       ⟨15_000_000, true, true⟩,    -- 已受行政处罚处理：剔除
       ⟨9_000_000, false, false⟩,   -- 超过二年且单笔未构成犯罪：剔除
       ⟨8_000_000, false, true⟩] =  -- 二年内未经处理：计入 8万元（合计达20万元 = 20_000_000分）
      20_000_000 := by
  decide

/-- **《法释〔2019〕15号》第12条帮信罪三制式（`1×` 查证上游标准 vs 二年内网络行政处罚再犯 vs `5×` 客观受限未查证上游例外）完整充要刻画定理**。 -/
theorem art12AidSeriousDetermination_three_regimes_iff (f : Art12AidFacts) :
    let up := f.upstream.upstreamCriminalActConfirmed
    let std1x :=
      3 ≤ f.assistedObjectCount ∨
      20_000_000 ≤ f.paymentSettlementFen ∨
      5_000_000 ≤ f.adPromotionFundingFen ∨
      1_000_000 ≤ f.illegalGainFen ∨
      f.upstreamCausedSeriousConsequence = .established ∨
      f.otherSeriousAidCircumstance = .established ∨
      f.causedEspeciallySeriousConsequence = .established
    let fiveX :=
      100_000_000 ≤ f.paymentSettlementFen ∨
      25_000_000 ≤ f.adPromotionFundingFen ∨
      5_000_000 ≤ f.illegalGainFen ∨
      f.causedEspeciallySeriousConsequence = .established
    (art12AidSeriousDetermination.expected f =
        (.established, some .standardVerifiedUpstream1x) ↔
      up = .established ∧ std1x) ∧
    (art12AidSeriousDetermination.expected f =
        (.established, some .twoYearAdminRecidivistVerifiedUpstream) ↔
      up = .established ∧
      ¬std1x ∧
      f.priorCyberAdminPenaltyWithinTwoYears = .established) ∧
    (art12AidSeriousDetermination.expected f =
        (.established, some .unverifiedUpstreamObjectiveLimit5x) ↔
      (up ≠ .established ∨
       (¬std1x ∧ f.priorCyberAdminPenaltyWithinTwoYears ≠ .established)) ∧
      f.objectiveLimitCannotVerifyUpstreamCrimeDegree = .established ∧
      fiveX) := by
  have hStd :
      (3 ≤ f.assistedObjectCount ∨
       20_000_000 ≤ f.paymentSettlementFen ∨
       5_000_000 ≤ f.adPromotionFundingFen ∨
       1_000_000 ≤ f.illegalGainFen ∨
       f.upstreamCausedSeriousConsequence = .established ∨
       f.otherSeriousAidCircumstance = .established ∨
       f.causedEspeciallySeriousConsequence = .established) ↔
      art12Std1xPlotStatus f = .established := by
    unfold art12Std1xPlotStatus
    by_cases c1 : 3 ≤ f.assistedObjectCount
    · simp [c1]
    · by_cases c2 : 20_000_000 ≤ f.paymentSettlementFen
      · simp [c1, c2]
      · by_cases c3 : 5_000_000 ≤ f.adPromotionFundingFen
        · simp [c1, c2, c3]
        · by_cases c4 : 1_000_000 ≤ f.illegalGainFen
          · simp [c1, c2, c3, c4]
          · cases f.upstreamCausedSeriousConsequence <;>
              cases f.otherSeriousAidCircumstance <;>
              cases f.causedEspeciallySeriousConsequence <;>
              simp [c1, c2, c3, c4, FactStatus.or]
  have hFive :
      (100_000_000 ≤ f.paymentSettlementFen ∨
       25_000_000 ≤ f.adPromotionFundingFen ∨
       5_000_000 ≤ f.illegalGainFen ∨
       f.causedEspeciallySeriousConsequence = .established) ↔
      art12FiveXPlotStatus f = .established := by
    unfold art12FiveXPlotStatus
    by_cases d1 : 100_000_000 ≤ f.paymentSettlementFen
    · simp [d1]
    · by_cases d2 : 25_000_000 ≤ f.adPromotionFundingFen
      · simp [d1, d2]
      · by_cases d3 : 5_000_000 ≤ f.illegalGainFen
        · simp [d1, d2, d3]
        · cases f.causedEspeciallySeriousConsequence <;> simp [d1, d2, d3]
  have hImp : art12FiveXPlotStatus f = .established → art12Std1xPlotStatus f = .established := by
    rw [← hFive, ← hStd]
    intro hf
    rcases hf with d1 | d2 | d3 | d4
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr d4)))))
  dsimp only
  rw [hStd, hFive]
  unfold art12AidSeriousDetermination art13UpstreamCrimeConfirmed
  dsimp only
  generalize art12Std1xPlotStatus f = s1 at hImp ⊢
  generalize art12FiveXPlotStatus f = s5 at hImp ⊢
  cases f.upstream.upstreamCriminalActConfirmed <;>
    cases f.objectiveLimitCannotVerifyUpstreamCrimeDegree <;>
    cases f.priorCyberAdminPenaltyWithinTwoYears <;>
    cases s1 <;>
    cases s5 <;>
    simp_all [FactStatus.and, FactStatus.or]

/-- **《法释〔2019〕15号》第12条三制式全部 `±1` 分／人数精确分界与未查证上游排除定理**：
1. 上游犯罪已查证（`1×`）：帮助对象 `2` vs `3`、支付结算 `19_999_999` vs `20_000_000` 分（20万元）、广告推广资金 `4_999_999` vs `5_000_000` 分（5万元）、违法所得 `999_999` vs `1_000_000` 分（1万元）；
2. 上游犯罪已查证 + 二年内网络行政处罚再犯：即便帮助1人且金额低于1倍起点，仍按 `.twoYearAdminRecidivistVerifiedUpstream` 入罪；
3. 确因客观条件限制无法查证被帮助对象是否达犯罪程度（`5×`）：
   - 帮助对象达 `50` 人、具备二年内网络行政处罚前科且造成一般严重后果，但支付结算 `99_999_999` 分（999,999.99元）、广告资金 `24_999_999` 分（249,999.99元）、违法所得 `4_999_999` 分（49,999.99元）时，一律 **`.negated`**！
   - 支付结算达 `100_000_000` 分（100万元）、广告资金达 `25_000_000` 分（25万元）、违法所得达 `5_000_000` 分（5万元）或造成特别严重后果任一满足时，精确跨入 `.unverifiedUpstreamObjectiveLimit5x`；
4. 若既未查证上游构成犯罪、又非因客观条件限制无法查证（如已查明上游确不构成犯罪），即使达5倍金额亦严格为 `.negated`。 -/
theorem art12_1x_vs_recidivist_vs_5x_fen_and_count_cliffs :
    let upOk : Art13UpstreamFacts := ⟨.established, true, true, false⟩
    let upUnv : Art13UpstreamFacts := ⟨.negated, true, true, false⟩
    let base1x : Art12AidFacts :=
      ⟨upOk, .negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated⟩
    let base5x : Art12AidFacts :=
      ⟨upUnv, .established, 50, 0, 0, 0, .established, .established, .established, .negated⟩
    -- 1. 1× 四项定量阈值 ±1 悬崖
    art12AidSeriousDetermination.expected { base1x with assistedObjectCount := 2 } =
      (.negated, none) ∧
    art12AidSeriousDetermination.expected { base1x with assistedObjectCount := 3 } =
      (.established, some .standardVerifiedUpstream1x) ∧
    art12AidSeriousDetermination.expected { base1x with paymentSettlementFen := 19_999_999 } =
      (.negated, none) ∧
    art12AidSeriousDetermination.expected { base1x with paymentSettlementFen := 20_000_000 } =
      (.established, some .standardVerifiedUpstream1x) ∧
    art12AidSeriousDetermination.expected { base1x with adPromotionFundingFen := 4_999_999 } =
      (.negated, none) ∧
    art12AidSeriousDetermination.expected { base1x with adPromotionFundingFen := 5_000_000 } =
      (.established, some .standardVerifiedUpstream1x) ∧
    art12AidSeriousDetermination.expected { base1x with illegalGainFen := 999_999 } =
      (.negated, none) ∧
    art12AidSeriousDetermination.expected { base1x with illegalGainFen := 1_000_000 } =
      (.established, some .standardVerifiedUpstream1x) ∧
    -- 2. 二年内网络行政处罚再犯（上游查证属实）：低于1×数额仍入罪
    art12AidSeriousDetermination.expected
      { base1x with
        assistedObjectCount := 1
        paymentSettlementFen := 5_000_000
        priorCyberAdminPenaltyWithinTwoYears := .established } =
      (.established, some .twoYearAdminRecidivistVerifiedUpstream) ∧
    -- 3. 客观受限无法查证上游犯罪程度（5×）：50个对象+二年内行政前科+一般严重后果，但在 99_999_999 / 24_999_999 / 4_999_999 分处仍严格出罪！
    art12AidSeriousDetermination.expected
      { base5x with
        paymentSettlementFen := 99_999_999
        adPromotionFundingFen := 24_999_999
        illegalGainFen := 4_999_999 } = (.negated, none) ∧
    art12AidSeriousDetermination.expected { base5x with paymentSettlementFen := 100_000_000 } =
      (.established, some .unverifiedUpstreamObjectiveLimit5x) ∧
    art12AidSeriousDetermination.expected { base5x with adPromotionFundingFen := 25_000_000 } =
      (.established, some .unverifiedUpstreamObjectiveLimit5x) ∧
    art12AidSeriousDetermination.expected { base5x with illegalGainFen := 5_000_000 } =
      (.established, some .unverifiedUpstreamObjectiveLimit5x) ∧
    art12AidSeriousDetermination.expected
      { base5x with causedEspeciallySeriousConsequence := .established } =
      (.established, some .unverifiedUpstreamObjectiveLimit5x) ∧
    -- 4. 非客观受限无法查证且上游犯罪否定（即查明上游确非犯罪）→ 即便支付结算200万元亦严格 .negated
    art12AidSeriousDetermination.expected
      { base5x with
        objectiveLimitCannotVerifyUpstreamCrimeDegree := .negated
        paymentSettlementFen := 200_000_000 } = (.negated, none) := by
  decide

/-- 《法释〔2019〕15号》第17条联读《刑法》第37条之一、第72条第2款职业禁止（36至60个月闭区间及判处刑罚门禁）与管制缓刑禁止令充要定理。 -/
theorem art17PreventiveMeasureValid_36_to_60m_and_penalty_gate_iff :
    (∀ f : Art17MeasureFacts,
      f.measure = .occupationalProhibition36To60m →
      (art17PreventiveMeasureValid.expected f = .established ↔
        36 ≤ f.prohibitionMonths ∧
        f.prohibitionMonths ≤ 60 ∧
        f.sentencedToCriminalPenalty = .established ∧
        f.usedOccupationalConvenienceOrBreachedSpecificDuty = .established ∧
        f.preventiveOrCaseNeed = .established)) ∧
    (∀ f : Art17MeasureFacts,
      f.measure = .surveillanceOrProbationRestrainingOrder →
      (art17PreventiveMeasureValid.expected f = .established ↔
        f.sentencedToSurveillanceOrProbation = .established ∧
        f.preventiveOrCaseNeed = .established)) ∧
    -- 35 vs 36 vs 60 vs 61 个月精确边界及免予刑事处罚（sentencedToCriminalPenalty = .negated）阻断从业禁止
    art17PreventiveMeasureValid.expected
      ⟨.occupationalProhibition36To60m, .established, .established, .established, 35, .negated⟩ =
      .negated ∧
    art17PreventiveMeasureValid.expected
      ⟨.occupationalProhibition36To60m, .established, .established, .established, 36, .negated⟩ =
      .established ∧
    art17PreventiveMeasureValid.expected
      ⟨.occupationalProhibition36To60m, .established, .established, .established, 60, .negated⟩ =
      .established ∧
    art17PreventiveMeasureValid.expected
      ⟨.occupationalProhibition36To60m, .established, .established, .established, 61, .negated⟩ =
      .negated ∧
    art17PreventiveMeasureValid.expected
      ⟨.occupationalProhibition36To60m, .negated, .established, .established, 48, .negated⟩ =
      .negated := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro f hm
    unfold art17PreventiveMeasureValid withinMonthBounds
    rcases f with ⟨m, sPen, sOcc, sNeed, mos, sProb⟩
    dsimp only at hm ⊢
    subst hm
    by_cases hb : 36 ≤ mos ∧ mos ≤ 60
    · cases sPen <;> cases sOcc <;> cases sNeed <;>
        simp [hb, FactStatus.all, FactStatus.and]
    · simp [hb]
      omega
  · intro f hm
    unfold art17PreventiveMeasureValid
    rcases f with ⟨m, sPen, sOcc, sNeed, mos, sProb⟩
    dsimp only at hm ⊢
    subst hm
    cases sProb <;> cases sNeed <;> simp [FactStatus.all, FactStatus.and]

/-- 第287条之二第1至3款帮信罪综合定罪、六类帮助方式完备性、全案综合明知独立门禁及第3款择一重罪（如诈骗共犯或第312条掩隐罪）竞合定理。 -/
theorem art287_2Evaluation_iff_and_heavier_competition :
    (∀ f : Art287_2Facts,
      (art287_2Evaluation.expected f).1 = .established ↔
        art287_2AnyAidModality f = .established ∧
        (art11KnowingDetermination.expected f.knowing).finalKnowingFinding = .established ∧
        (art12AidSeriousDetermination.expected f.aidThresholds).1 = .established ∧
        f.manifestlyMinorNoGreatHarm = .negated) ∧
    -- 六类技术支持与帮助行为逐一可成立（全案综合认定明知已确证），且同时构成第312条掩隐罪重档（84个月）时择一重罪输出 some 84
    (∀ m : Art287_2AidModality,
      art287_2Evaluation.expected
        ⟨fun x => if x = m then .established else .negated,
         ⟨fun x => if x = .persistedAfterRegulatorNotice then .established else .negated,
          .negated, .established⟩,
         ⟨⟨.established, false, false, false⟩, .negated, 0, 20_000_000, 0, 0,
          .negated, .negated, .negated, .negated⟩,
         .negated, true, 84⟩ =
        (.established, some .standardVerifiedUpstream1x, some 84, true)) ∧
    -- 最终综合认定明确否定明知（comprehensiveKnowingFinding = .negated）时，即使七类推认信号全备且支付结算达200万元亦整体出罪（.negated）
    art287_2Evaluation.expected
      ⟨fun _ => .established,
       ⟨fun _ => .established, .negated, .negated⟩,
       ⟨⟨.established, false, false, false⟩, .negated, 10, 200_000_000, 0, 0,
        .established, .established, .established, .established⟩,
       .negated, false, 0⟩ = (.negated, none, none, false) := by
  refine ⟨?_, ?_, by decide⟩
  · intro f
    change
      (art287_2Evaluation.2 f).1 = FactStatus.established ↔
        art287_2AnyAidModality f = FactStatus.established ∧
        (art11KnowingDetermination.2 f.knowing).finalKnowingFinding = FactStatus.established ∧
        (art12AidSeriousDetermination.2 f.aidThresholds).1 = FactStatus.established ∧
        f.manifestlyMinorNoGreatHarm = FactStatus.negated
    unfold art287_2Evaluation
    dsimp only [LegalModel.expected]
    generalize (art12AidSeriousDetermination.2 f.aidThresholds).1 = s12
    cases art287_2AnyAidModality f <;>
      cases (art11KnowingDetermination.2 f.knowing).finalKnowingFinding <;>
      cases s12 <;>
      cases f.manifestlyMinorNoGreatHarm <;>
      simp [FactStatus.all, FactStatus.and, FactStatus.not]
  · intro m; cases m <;> decide

/-- **帮信罪“仅交易异常且综合明知待核不得直接定罪”及最终三态区分回归定理**：
1. 仅存在第11条第3项“交易价格或者方式明显异常”信号且反证标否、其余帮助及严重等要件俱足，但最终综合明知仍为 `.undetermined` 时：
   - 第11条推认依据可用（`presumptionBasisAvailable = .established`），但最终综合认定保持 `.undetermined`；
   - `art287_2Evaluation` 输出 `(.undetermined, none, none, false)`，**不直接定罪**；
2. 相同推认信号与反证状态下，将最终综合认定分别切换为 `.established`、`.undetermined`、`.negated`，三者在明知核验输出与定罪输出上均严格可区分；
3. 监管告知后仍帮助、无反证且综合证据已确认明知时成立定罪；七项全真但有反证阻断推认、最终综合明知待核时，推认依据为 `.negated` 而定罪状态保持 `.undetermined`（不将阻断推认混同为证明不知）。 -/
theorem art287_2_abnormal_signal_pending_holistic_finding_no_conviction :
    let aidBase : Art12AidFacts :=
      ⟨⟨.established, false, false, false⟩, .negated, 0, 20_000_000, 0, 0,
       .negated, .negated, .negated, .negated⟩
    let abnormalOnly : Art11KnowingPresumptionProng → FactStatus :=
      fun x => if x = .obviouslyAbnormalPriceOrMethod then .established else .negated
    let noticeOnly : Art11KnowingPresumptionProng → FactStatus :=
      fun x => if x = .persistedAfterRegulatorNotice then .established else .negated
    let mkCase (isUnit : Bool) (ps : Art11KnowingPresumptionProng → FactStatus) (ce kf : FactStatus) :
        Art287_2Facts :=
      ⟨fun x => if x = .paymentSettlementOrOtherAid then .established else .negated,
       ⟨ps, ce, kf⟩, aidBase, .negated, isUnit, 0⟩
    -- 1. 个人场景：仅交易异常 + 反证标否 + 最终综合认定待核：推认依据可用，但不直接定罪
    art11KnowingDetermination.expected ⟨abnormalOnly, .negated, .undetermined⟩ =
      ⟨.established, .negated, .undetermined⟩ ∧
    art287_2Evaluation.expected (mkCase false abnormalOnly .negated .undetermined) =
      (.undetermined, none, none, false) ∧
    -- 2. 个人场景三态区分：已核 / 待核 / 明确否定
    art11KnowingDetermination.expected ⟨abnormalOnly, .negated, .established⟩ =
      ⟨.established, .negated, .established⟩ ∧
    art287_2Evaluation.expected (mkCase false abnormalOnly .negated .established) =
      (.established, some .standardVerifiedUpstream1x, some 36, false) ∧
    art11KnowingDetermination.expected ⟨abnormalOnly, .negated, .negated⟩ =
      ⟨.established, .negated, .negated⟩ ∧
    art287_2Evaluation.expected (mkCase false abnormalOnly .negated .negated) =
      (.negated, none, none, false) ∧
    -- 3. 单位场景（isUnitOffence = true）三态区分：单位身份不将待核变为否定
    art287_2Evaluation.expected (mkCase true abnormalOnly .negated .undetermined) =
      (.undetermined, none, none, false) ∧
    art287_2Evaluation.expected (mkCase true abnormalOnly .negated .established) =
      (.established, some .standardVerifiedUpstream1x, some 36, true) ∧
    art287_2Evaluation.expected (mkCase true abnormalOnly .negated .negated) =
      (.negated, none, none, false) ∧
    -- 4. 监管告知后仍帮助 + 无反证 + 综合证据已认定明知：推认依据可用且定罪成立
    art11KnowingDetermination.expected ⟨noticeOnly, .negated, .established⟩ =
      ⟨.established, .negated, .established⟩ ∧
    art287_2Evaluation.expected (mkCase false noticeOnly .negated .established) =
      (.established, some .standardVerifiedUpstream1x, some 36, false) ∧
    -- 5. 反证阻断第11条推认但全案未否定明知：个人与单位均保持 .undetermined 而非 .negated
    art11KnowingDetermination.expected ⟨fun _ => .established, .established, .undetermined⟩ =
      ⟨.negated, .established, .undetermined⟩ ∧
    art287_2Evaluation.expected (mkCase false (fun _ => .established) .established .undetermined) =
      (.undetermined, none, none, false) ∧
    art287_2Evaluation.expected (mkCase true (fun _ => .established) .established .undetermined) =
      (.undetermined, none, none, false) ∧
    -- 6. 全称（含任意单位标志 isUnitOffence）：帮助、严重已核且排除显著轻微时，定罪状态恒等于最终综合明知三态
    (∀ f : Art287_2Facts,
      art287_2AnyAidModality f = .established →
      (art12AidSeriousDetermination.expected f.aidThresholds).1 = .established →
      f.manifestlyMinorNoGreatHarm = .negated →
      (art287_2Evaluation.expected f).1 = f.knowing.comprehensiveKnowingFinding) ∧
    -- 7. 全称：任意帮信事实下，定罪状态三值仅依赖最终综合认定，与推认信号及反证独立切换一致
    (∀ (f : Art287_2Facts) (ps : Art11KnowingPresumptionProng → FactStatus) (ce : FactStatus),
      art287_2Evaluation.expected { f with knowing := { f.knowing with
        presumptionStatus := ps, contraryEvidence := ce } } =
      art287_2Evaluation.expected f) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, ?_, ?_⟩
  · intro f hAid hSer hNotMinor
    unfold art287_2Evaluation art11KnowingDetermination
    dsimp only
    rw [hAid, hSer, hNotMinor]
    cases f.knowing.comprehensiveKnowingFinding <;> rfl
  · intro f ps ce
    rfl

/-! ## 五、辅助路由与枚举列表完备性核验及全部 LegalModel 主辅法源定位编译期锁定 -/

-- 锁定 art287SelectTargetCrime 无确证项时返回 none 及全部 14 个枚举列表长度，杜绝枚举臂省略变异。
example :
    art287SelectTargetCrime ⟨.established, fun _ => .negated⟩ = none ∧
    art16CumulativeTotal.expected [] = 0 ∧
    art285CriticalDomains.expected.length = 3 ∧
    art285OffenceRoutes.expected.length = 3 ∧
    art285SentencingBands.expected.length = 3 ∧
    art286SabotageModalities.expected.length = 3 ∧
    art286SentencingBands.expected.length = 2 ∧
    art287TargetCrimes.expected.length = 6 ∧
    art1ProviderKinds.expected.length = 3 ∧
    art286_1ConsequenceProngs.expected.length = 4 ∧
    art6OtherSeriousProngs.expected.length = 7 ∧
    art287_1PreparatoryActs.expected.length = 3 ∧
    art287_2AidModalities.expected.length = 6 ∧
    art11KnowingPresumptionProngs.expected.length = 7 ∧
    art12AidRegimes.expected.length = 3 ∧
    art17PreventiveMeasures.expected.length = 2 := by
  decide

-- 锁定全部 LegalModel 主法源与支持法源的条号及款项定位，防止任何条号字面量或插入条序号漂移。
example :
    ([withinMonthBounds.reading.source] ++ withinMonthBounds.supporting ++
     [art285CriticalDomains.reading.source] ++ art285CriticalDomains.supporting ++
     [art285OffenceRoutes.reading.source] ++ art285OffenceRoutes.supporting ++
     [art285SentencingBands.reading.source] ++ art285SentencingBands.supporting ++
     [art285BandSpec.reading.source] ++ art285BandSpec.supporting ++
     [art285Evaluation.reading.source] ++ art285Evaluation.supporting ++
     [art286SabotageModalities.reading.source] ++ art286SabotageModalities.supporting ++
     [art286SentencingBands.reading.source] ++ art286SentencingBands.supporting ++
     [art286BandSpec.reading.source] ++ art286BandSpec.supporting ++
     [art286Evaluation.reading.source] ++ art286Evaluation.supporting ++
     [art287TargetCrimes.reading.source] ++ art287TargetCrimes.supporting ++
     [art287RouteToSpecificOffence.reading.source] ++ art287RouteToSpecificOffence.supporting ++
     [art1ProviderKinds.reading.source] ++ art1ProviderKinds.supporting ++
     [art1ProviderQualifies.reading.source] ++ art1ProviderQualifies.supporting ++
     [art2RegulatorOrderRefusalGate.reading.source] ++ art2RegulatorOrderRefusalGate.supporting ++
     [art286_1ConsequenceProngs.reading.source] ++ art286_1ConsequenceProngs.supporting ++
     [art3MassiveIllegalInfoSpread.reading.source] ++ art3MassiveIllegalInfoSpread.supporting ++
     [art4UserInfoLeakSerious.reading.source] ++ art4UserInfoLeakSerious.supporting ++
     [art5CriminalEvidenceLossSerious.reading.source] ++ art5CriminalEvidenceLossSerious.supporting ++
     [art6OtherSeriousProngs.reading.source] ++ art6OtherSeriousProngs.supporting ++
     [art6OtherSeriousDutyBreach.reading.source] ++ art6OtherSeriousDutyBreach.supporting ++
     [art286_1Evaluation.reading.source] ++ art286_1Evaluation.supporting ++
     [art287_1PreparatoryActs.reading.source] ++ art287_1PreparatoryActs.supporting ++
     [art7IllegalCrimeConceptScope.reading.source] ++ art7IllegalCrimeConceptScope.supporting ++
     [art10IllegalNetworkUseSerious.reading.source] ++ art10IllegalNetworkUseSerious.supporting ++
     [art287_1Evaluation.reading.source] ++ art287_1Evaluation.supporting ++
     [art287_2AidModalities.reading.source] ++ art287_2AidModalities.supporting ++
     [art11KnowingPresumptionProngs.reading.source] ++ art11KnowingPresumptionProngs.supporting ++
     [art11KnowingDetermination.reading.source] ++ art11KnowingDetermination.supporting ++
     [art13UpstreamCrimeConfirmed.reading.source] ++ art13UpstreamCrimeConfirmed.supporting ++
     [art16CumulativeTotal.reading.source] ++ art16CumulativeTotal.supporting ++
     [art12AidRegimes.reading.source] ++ art12AidRegimes.supporting ++
     [art12AidSeriousDetermination.reading.source] ++ art12AidSeriousDetermination.supporting ++
     [art17PreventiveMeasures.reading.source] ++ art17PreventiveMeasures.supporting ++
     [art17PreventiveMeasureValid.reading.source] ++ art17PreventiveMeasureValid.supporting ++
     [art287_2Evaluation.reading.source] ++ art287_2Evaluation.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(99, "1"),
     (285, "1"),
     (285, "2"), (285, "1"), (285, "3"),
     (285, "2"), (285, "1"), (285, "3"),
     (285, "2"), (285, "1"), (42, "1"), (99, "1"),
     (285, "3"), (285, "1"), (285, "2"), (285, "4"),
     (286, "1"), (286, "2"), (286, "3"),
     (286, "1"), (45, "1"),
     (286, "1"), (42, "1"), (45, "1"), (99, "1"),
     (286, "4"), (286, "1"), (286, "2"), (286, "3"),
     (287, "1"),
     (287, "1"),
     (1, "1"), (1, "1.1"), (1, "1.2"), (1, "1.3"), (.inserted 286 1, "1"),
     (1, "1"), (1, "1.1"), (1, "1.2"), (1, "1.3"), (.inserted 286 1, "1"),
     (2, "1"), (2, "2"), (.inserted 286 1, "1"),
     (.inserted 286 1, "1"), (.inserted 286 1, "1.1"), (.inserted 286 1, "1.2"),
       (.inserted 286 1, "1.3"), (.inserted 286 1, "1.4"),
     (3, "1"), (3, "1.1"), (3, "1.2"), (3, "1.3"), (3, "1.4"), (3, "1.5"), (3, "1.6"), (3, "1.7"),
       (.inserted 286 1, "1.1"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5"), (4, "1.6"), (4, "1.7"),
       (4, "1.8"), (.inserted 286 1, "1.2"),
     (5, "1"), (5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4"), (5, "1.5"), (.inserted 286 1, "1.3"),
     (6, "1"), (6, "1.1"), (6, "1.2"), (6, "1.3"), (6, "1.4"), (6, "1.5"), (6, "1.6"), (6, "1.7"),
     (6, "1"), (6, "1.1"), (6, "1.2"), (6, "1.3"), (6, "1.4"), (6, "1.5"), (6, "1.6"), (6, "1.7"),
       (.inserted 286 1, "1.4"),
     (.inserted 286 1, "3"), (.inserted 286 1, "1"), (.inserted 286 1, "2"),
       (1, "1"), (2, "1"), (3, "1"), (4, "1"), (5, "1"), (6, "1"), (14, "1"), (15, "1"),
     (.inserted 287 1, "1"), (.inserted 287 1, "1.1"), (.inserted 287 1, "1.2"),
       (.inserted 287 1, "1.3"), (8, "1"), (9, "1"),
     (7, "1"), (.inserted 287 1, "1"),
     (10, "1"), (10, "1.1"), (10, "1.2"), (10, "1.3"), (10, "1.4"),
       (10, "1.4.1"), (10, "1.4.2"), (10, "1.4.3"), (10, "1.4.4"),
       (10, "1.5"), (10, "1.6"), (10, "1.7"), (.inserted 287 1, "1"),
     (.inserted 287 1, "3"), (.inserted 287 1, "1"), (.inserted 287 1, "2"),
       (7, "1"), (10, "1"), (14, "1"), (15, "1"),
     (.inserted 287 2, "1"),
     (11, "1"), (11, "1.1"), (11, "1.2"), (11, "1.3"), (11, "1.4"), (11, "1.5"), (11, "1.6"), (11, "1.7"),
     (11, "1"), (11, "1.1"), (11, "1.2"), (11, "1.3"), (11, "1.4"), (11, "1.5"), (11, "1.6"), (11, "1.7"),
       (.inserted 287 2, "1"), (5, "1"),
     (13, "1"), (.inserted 287 2, "1"),
     (16, "1"),
     (12, "1"), (12, "1.2"), (12, "1.5"), (12, "2"),
     (12, "2"), (12, "1"), (12, "1.1"), (12, "1.2"), (12, "1.3"), (12, "1.4"),
       (12, "1.5"), (12, "1.6"), (12, "1.7"), (13, "1"), (.inserted 287 2, "1"),
     (17, "1"), (.inserted 37 1, "1"), (72, "2"),
     (17, "1"), (.inserted 37 1, "1"), (72, "2"), (99, "1"),
     (.inserted 287 2, "3"), (.inserted 287 2, "1"), (.inserted 287 2, "2"),
       (11, "1"), (5, "1"), (12, "1"), (12, "2"), (13, "1"), (14, "1"), (15, "1"), (18, "1")] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.CybercrimeAndNetworkAid
