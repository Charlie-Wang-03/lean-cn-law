# 国家赔偿精神损害：认定与责任方式

模块 `CnLaw.Semantics.Constitutional.StateCompensation.MentalHarmRecognition`，命名空间 `CnLaw.Semantics.StateCompensationMentalHarm`。

法源为[最高人民法院关于审理国家赔偿案件确定精神损害赔偿责任适用法律若干问题的解释](https://www.court.gov.cn/fabu/xiangqing/292671.html)，法释〔2021〕3号，2021年3月24日公布、4月1日施行。该解释目前使用待登记身份 `state_compensation_mental_harm_interp`，不是国家赔偿法的登记编号。本模型针对公布初版，后续修废及个案时间适用须另核。

- `art3`：第3条的可认定依据与但书；事实不明不等于不存在精神损害。实际认定由外部作出。
- `ordinary`：第7条第1款四项列举的可认定依据；未命中不表示不存在严重后果。以外部核定的完整公历月数与六个月比较，精神状况诊断、鉴定的具体口径须复核。
- `special`：第7条第2款特别严重情形，分别呈现关联要求仅限最后分支和适用于所有分支的候选理解；均须独立法学复核，不能仅凭终止追责替代无罪；十年按120个完整公历月比较。
- `remedies`：第4条非金钱责任、受第11条裁量影响的金钱责任基线、选定方式及相当性。两种非金钱方式可单独或合并，选择及相当性由外部核定。
- `faultAdjustment`：第11条有过错时可调整支付的依据，并不自行决定减少或不支付。

`ordinary_established` 和 `remedies_established` 刻画成立条件；各 `*_spec` 全称展开输入。待核事实使用三态，不自动作否。该稿未建立司法解释的正式语料登记或逐条规范投影；具体金额与既有第8条比例模型不在本稿计算范围内。主会话须完成法学复核、查重、正式登记及全仓核验。

完整月数的起止日、连续或分段羁押及月末计数口径须外部核定；本模型不从日期计算月数。缺少月数时期限结果待核。

| 条款 | 可核查的性质 | 定理 |
| --- | --- | --- |
| 第3条 | 可认定依据和例外的全称展开。 | `art3_spec` |
| 第7条第1款 | 列举条件的全称展开与成立条件。 | `ordinary_spec`、`ordinary_established` |
| 第7条第2款 | 两种候选关联口径的全称展开。 | `special_spec` |
| 第4条 | 三项输出的全称展开与成立条件。 | `remedies_spec`、`remedies_established` |
| 第11条 | 过错调整依据的全称展开。 | `adjustment_spec` |
