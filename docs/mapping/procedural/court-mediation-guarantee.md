# 法院调解中的担保、拒收与执行

模块 `CnLaw.Semantics.Procedural.CivilProcedure.CourtMediationGuarantee`，命名空间 `CnLaw.Semantics.CourtMediationGuarantee`。

[《最高人民法院关于人民法院民事调解工作若干问题的规定》](https://www.acfic.org.cn/ztzlhz/2022shtj/2022shtj_1/202311/P020250618592993777782.pdf)第9、12、15条，原法释〔2004〕12号，2008年第一次修正，2020年12月23日第二次修正，自2021年1月1日起施行；第二次修正的[最高法院公布决定](https://www.court.gov.cn/zixun/xiangqing/282651.html)。此处使用第二次修正文本，不推断此后完整沿革。法源暂用待登记键 `court_mediation_provisions` 与完整法名，不是全国法登记号，不宣称整条 NormVerify 覆盖。

[模型](../../../CnLaw/Semantics/Procedural/CivilProcedure/CourtMediationGuarantee.lean)分别输出：准许担保、案外担保人列明送交、担保符合民法典条件的生效；担保人拒收和对调解书既无权又无义务的当事人拒收的例外；条件成就且申请时依法执行、依前款承担民事责任后对方再请求法定迟延责任不予支持。列明与送交是同一输出中的两项义务；程序主体、权利义务、担保是否提供及其民法典条件都由外部核实。拒收例外并不证明其他生效条件具备；两种条件不成立或未申请只否定本条规定的特定路径，不能推定其他路径不存在。

`combined_components` 给出七项成立条件；待核不自动作否。担保是否成立、依法执行的具体措施和第15条引述的旧民诉法条文与后来版本的对应均未在此判断。本模型是对条文的条件化表达，不是具体裁判；法源身份登记、现行效力、解释及跨时适用仍待复核。
