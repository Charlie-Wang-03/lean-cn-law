# 商标授权确权中的姓名、特定名称和作品角色

模块 `CnLaw.Semantics.CivilCommercial.TrademarkLaw.PriorNameAndCharacter`，命名空间 `CnLaw.Semantics.CivilCommercial.TrademarkLaw.PriorNameAndCharacter`。

模型：`CnLaw/Semantics/CivilCommercial/TrademarkLaw/PriorNameAndCharacter.lean`。

法源：《最高人民法院关于审理商标授权确权行政案件若干问题的规定》，法释〔2017〕2号，2017年3月1日施行；依[法释〔2020〕19号修正后的官方全文](https://www.court.gov.cn/xinshidai/xiangqing/282641.html)建模，修正自2021年1月1日施行。第20条第一、二款分别处理公众指代及对许可或联系的认识、特定名称的知名度和对应；第22条第一款转介第19条第一款的作品、主体、侵害审查，第22条第二款处理保护期内作品名称或角色名称等。原始发布见[最高人民法院](https://www.court.gov.cn/fabu/xiangqing/34732.html)。法源使用本解释既有待登记键 `trademark-authorization-administrative-2020`；不是全国法登记号，也未声称解释的整条投影覆盖。

`combined` 依次返回姓名权路径、特定名称资格、角色形象三项审查事实和作品名称路径。许可与联系是公众认识或误认，并非判断真实许可；姓名指代的自然人与作品权益的权利人各自独立。角色形象三项输出是受主张限定的事实状态，不是司法结论。模型以三态输入表达外部事实；某条件否定只排除本模型所列路径，不排除其他保护。一定知名度与较高知名度不混同；不假设自然人主动使用名称。公开组合的条件是模型内部的等价式，不声称穷尽所有法律保护或将姓名、角色名称的知名度视为角色形象著作权。

2026年9月的[司法解释征求意见稿](https://www.court.gov.cn/hudong/xiangqing/511791.html)不是生效文本；2027年商标法施行后解释和跨时适用须另查正式决定及专业复核。本专题不处理第18条在先权利时间规则，也不据此自动作出注册、无效或侵权裁判。

`aliasRule` 的成立仅表示所列特定名称具备作为姓名权保护对象的资格，不能单独表示针对具体商标的姓名权损害主张获得支持；[最高法院发布说明](https://www.court.gov.cn/zixun/xiangqing/34702.html)指出还须依第20条第1款判断损害。`alias_qualification_not_damage` 展示资格成立时，损害路径仍可为否定、待核或成立。两组输入未编码主体同一性，不能自动拼接成完整个案结论；同一主体及事实关联须外部核实。
