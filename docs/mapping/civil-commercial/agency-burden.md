# 无权代理与表见代理的举证责任

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden`，命名空间 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden`。

法源为[《最高人民法院关于适用〈中华人民共和国民法典〉总则编若干问题的解释》](https://www.court.gov.cn/fabu/xiangqing/347221.html)法释〔2022〕6号（2021年12月30日通过，2022年3月1日施行）第27条及第28条第1、2款。法源使用已登记身份 `civil_code_general_interp`；尚无全国法整条投影。

上述条号属于司法解释，第27条涉及[民法典第171条](https://www.court.gov.cn/zixun/xiangqing/233181.html)的无权代理，第28条第1款明示民法典第172条；不应与民法典同号条文混淆。引文去除网页排版缩进，第28条第1款的三段以换行分隔；`quotation28_line_breaks` 检查实际字符。

- `rule27`：无权代理未被追认且相对人请求行为人履行或赔偿时，行为人证明相对人知道或应当知道；证明不能时依法支持相应请求，能证明时按照各自过错认定责任。`proofKnowledge` 为已完成的证明结果，其 negated 是证明不能，并非证明相对人不知情；undetermined 是证明结果待核。
- `rule28`：外观、行为时不知道无权、无过失三项均成立时，可以认定有理由相信。事实和裁量由外部认定；不以举证分配自动推出事实。
- `burden27`：以主体、证明对象和三态适用状态明确记录行为人就相对人知道或应当知道无权代理的举证责任；适用状态由无权、未追认和请求共同决定。
- `burden28`：争议存在时，相对人就外观承担举证责任，被代理人就相对人不符合第28条第1款第2项承担举证责任。两项以 `Burden` 记录主体、证明对象和三态适用状态，`burden_assignment` 校验各项对应关系；证明标准及证明不能的具体后果未建模。
- `combined`、`combined_established`、`combined_negated` 与 `pending_iff` 分别提供组合、成立、否定和待核的分类。各路径并列，不设先后，不推出确定的金额、裁判或两条路径的关系。`exact_sources` 固定三处法源、版次、位置及原文。

- `parties27`、`parties28`、`objects27`、`objects28` 分款对应原文中的举证主体及证明对象，`burden_enumerations` 证明明列范围与实际责任输出一致。

证明责任的适用状态不是证明对象已被证明的状态。第28条证明标准、证明不能的具体后果、事实认定及裁量均由外部判断；版本效力与个案时间适用仍需核验。
