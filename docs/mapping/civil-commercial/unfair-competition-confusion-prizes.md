---

## 反不正当竞争法中混淆行为与有奖销售禁止情形

[《中华人民共和国反不正当竞争法》](https://flk.npc.gov.cn/)（2025-10-15 施行，`cn_05_016`；官方来源：国家法律法规数据库，核对日期 2026-12-18）。固定镜像 `lexifina/china-law@8cfb75cf/法律/反不正当竞争法` 所载条文与本专题引文一致。本专题只取第7条（第1款至第3款）与第11条，所引原文均为该镜像中的条文本句；行政责任（第23条、第27条）不在本专题范围。

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.ConfusionAndPrizes`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.ConfusionAndPrizes`，覆盖记录见 [unfair-competition-confusion-prizes.json](../../../data/semantic_coverage/unfair-competition-confusion-prizes.json)。

| 条款 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 7.1 | 第7条第1款四类混淆行为（擅自使用有一定影响的商品名称、包装、装潢等标识 `item1`；擅自使用有一定影响的名称、姓名 `item2`；擅自使用有一定影响的域名主体部分、网站名称、网页、新媒体账号名称、应用程序名称或者图标等 `item3`；其他足以引人误认的混淆行为 `item4`）任一确认，且“引人误认为是他人商品或者与他人存在特定联系”（`misleading`）确认，才构成第7条第1款的混淆行为；`misleading` 明确否定或四类行为全部明确否定即否定；合取的两个整体条件（`misleading` 与四类行为择一）均无明确否定，且至少一项未核实时未定（即使四类行为中某单项已明确否定，只要没有一项确认、至少一项未核且 `misleading` 未被否定，整体仍为未定）。四类行为各自的“擅自使用”“有一定影响”等评价性要件作为外部事实提供。 | `art7_confusion_iff`, `art7_confusion_negated_iff`, `art7_confusion_undetermined_iff`, `art7_confusion_boundaries`, `art7_confusion_unknown_boundaries` |
| 7.2 | 擅自将他人注册商标、未注册的驰名商标作为企业名称中的字号使用（`tradeNameUse`，以“擅自”为限定，与外部事实一致），或者将他人商品名称、企业名称、注册商标、未注册的驰名商标等设置为搜索关键词（`keywords`，条文本句未另加“擅自”限定），任一确认且“引人误认”（`misleading`）确认，即属于第7条第1款规定的混淆行为（一种情形确认即可，即使另一种仍未核）；`misleading` 明确否定或两种情形均明确否定即否定；合取的两个整体条件（`misleading` 与两种情形择一）均无明确否定，且至少一项未核实时未定（一种情形已明确否定、另一种未核且 `misleading` 未被否定时，整体仍为未定）。商标是否注册、是否驰名作为外部事实提供。 | `art7_deemed_iff`, `art7_deemed_negated_iff`, `art7_deemed_undetermined_iff`, `art7_deemed_boundaries`, `art7_deemed_unknown_boundaries` |
| 7.3 | 被帮助的他人实施第7条规定的混淆行为（`targetConfusion`）且经营者实施帮助行为（`helping`），两者均确认才构成第7条第3款的帮助他人实施混淆行为；任一明确否定即否定；两者均无明确否定且至少一项未核实时未定。帮助的具体方式与主观明知作为外部事实提供。 | `art7_helping_iff`, `art7_helping_negated_iff`, `art7_helping_undetermined_iff`, `art7_helping_boundaries`, `art7_helping_unknown_boundaries` |
| 11 | 第11条四类禁止情形（信息不明确影响兑奖 `unclear`；开始后无正当理由变更 `changed`；谎称有奖或者故意让内定人员中奖等欺骗方式 `deceptive`；抽奖式有奖销售最高奖金额超过五万元 `overCap`）任一确认即违反第11条；四类全部明确否定才否定；无明确确认而仍有未核实时未定。最高奖金额上限的数值锁定见 `art11_max_prize_cap_literal`（5 万元，并与 `art11PrizeSales` 取值绑定）；是否属于有奖销售、抽奖式及金额是否超限作为外部事实提供。 | `art11_max_prize_cap_literal`, `art11_prize_sales_iff`, `art11_prize_sales_negated_iff`, `art11_prize_sales_undetermined_iff`, `art11_prize_sales_boundaries`, `art11_prize_sales_unknown_boundaries` |

第7条第1款、第2款、第3款是并列的混淆行为样态，同一行为可分别落入不同款项；三者的成立状态可按条文候选顺序作为行政责任模型的输入，但模型不互相代入，也不在本专题内展开第23条、第27条的行政责任。第11条只核有奖销售的禁止情形是否成立，不展开第27条的责令停止与罚款。不判断经营者身份、竞争关系、“有一定影响”“引人误认”等评价性概念、奖励金额的具体计算以及执法管辖与程序。

三态取值说明：明确确认（是）为 `.established`，明确否定（否）为 `.negated`，未核实为 `.undetermined`。条文中的“任一”“全部”按强三值逻辑处理：合取中出现明确否定即为否定，析取中出现明确确认即为确认；“未定”只保留在没有明确否定（合取）或没有明确确认（析取）而仍有未核实项的格子。上述各条的 `*_negated_iff`、`*_undetermined_iff` 与 `*_boundaries` 定理逐格给出三态分界与具体取值锁定。

条文抽取结果与模型的独立对照、法学复核均待开展。
