# 协议管辖的选择、格式条款与合同转让

模块 `CnLaw.Semantics.Procedural.CivilProcedure.AgreementJurisdiction`，命名空间 `CnLaw.Semantics.Procedural.CivilProcedure.AgreementJurisdiction`。

法源为[最高人民法院关于适用《中华人民共和国民事诉讼法》的解释（2022修正）第30条第1、2款及第31—33条](https://cicc.court.gov.cn/html/1/380/385/12829.html)。第二次修正[法释〔2022〕11号](https://www.court.gov.cn/zixun/xiangqing/353731.html)自2022年4月10日起施行。来源键 `cpl-spc-2022` 为待登记司法解释标识，不是全国法律编号。

`determination` 分别表示从约定和依法确定管辖；`choice` 对输入的法院分别判断选择条件，通过输入的有限法院集合逐院检查协议和实际联系，并检查两个不同法院；集合完整性由使用者核实。`consumer` 表示支持消费者无效主张的条件。`domicile` 分别表示签约时住所地和另约例外，不推断另约内容。`transfer` 分别表示默认效力、不知情例外及另约并获原相对人同意的例外。各输出有成立、否定及待核的全称刻画；否定只表示相应规则条件未成立，并非对其他管辖根据作否定判断。`two_courts` 证明两个不同合格法院分别可选；重复编号不会增加法院数量。

具体协议效力、实际联系、级别和专属管辖、其他无效事由、个案适用时间均需另行判断；选择一个法院不表示允许重复立案。[法释〔2025〕15号批复](https://www.court.gov.cn/zixun/xiangqing/485241.html)的适用范围及时间另核，本模型未实现该批复。待独立法学复核法院集合的完整性、历史函件的效力及适用时间，并查核在审工作。
