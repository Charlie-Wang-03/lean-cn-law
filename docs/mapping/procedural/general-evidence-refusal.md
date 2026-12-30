# 一般证据拒交与认定权限

模块 `CnLaw.Semantics.Procedural.CivilProcedure.GeneralEvidenceRefusal`，命名空间 `CnLaw.Semantics.CivilProcedure.GeneralEvidenceRefusal`。

[最高人民法院关于民事诉讼证据的若干规定（2019年修正）](https://www.court.gov.cn/zixun/xiangqing/212721.html)第95条，依[修改决定](https://www.court.gov.cn/zixun/xiangqing/212711.html)由原第75条修改而来；修正决定于2019年10月14日通过、2020年5月1日施行，公布修改决定的文号为法释〔2019〕19号。这里沿用既有模块的版本键 `2020-05-01` 和待登记身份 `spc-civil-evidence-2019`；不是全国法律登记，也不表示逐条原文核验已完成。后续修订和跨时适用仍须另核。

控制人无正当理由拒交证据且负举证责任的当事人主张该证据内容不利于控制人时，法院可以认定该主张成立。控制、拒交、正当理由、举证责任和不利内容主张分别由外部核实；未查明不等于不存在。此权限不等于必须认定、已经认定或者案件最终胜败。

`compared` 顺次给出第95条主张、第48条第一款书证内容、第二款待证事实三种不同认定权限。后两项复用现有书证模型，结合[民事诉讼法解释（2022年修正）](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)第113条；其适用范围及已有模型的前提仍须法学复核。两组输入独立，若要比较同一证据，须核定主体与证据同一性，不能把一般证据都当书证。`compared_components` 给出三项成立与否定的全称条件；待核状态由三值穷尽性及这些条件确定。不存在某一条的权限，不代表其他规则不能适用。
