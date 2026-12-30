---

## 反食品浪费法 · 单位食堂与食品生产经营责任

模块 `CnLaw.Semantics.Administrative.FoodWaste.Enforcement`，命名空间 `CnLaw.Semantics.FoodWaste`。

[《中华人民共和国反食品浪费法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html)
（`cn_04_074`，2021-04-29 通过、公布，依第32条当日施行）。
[模块](../../../CnLaw/Semantics/Administrative/FoodWaste/Enforcement.lean) 使用
`CnLaw.Semantics.FoodWaste`。每次只查一个主体、一次行为及一个拟执法部门。
事实有成立、否定、未定三种状态。未定不作否定处理。

| 条款 | 判断与边界 | 定理 |
|---|---|---|
| 第8条第1款 | 设有食堂的单位须制定并实施措施。任一项确定欠缺即违反该项义务。 | `measures_breach_iff` |
| 第8条第3款 | 单位食堂在醒目位置张贴或摆放标识即可满足标识要求。对有浪费行为者须及时提醒并纠正。 | `canteen_breaches_iff` |
| 第29条 | 县级以上地方人民政府指定的部门责令改正并警告。已制定、实施待查时保留未定，已查明未实施时即使制定情况未知也触发处理（主体和指定均已确认）。 | `warning_iff`、`implementation_boundary` |
| 第28条第3款 | 食品生产经营者在生产经营过程中造成严重食品浪费，县级以上地方人民政府的市场监管部门或该级政府指定的部门责令改正。拒不改正才处 5,000 至 50,000 元罚款。 | `correction_iff`、`fine_iff`、`fine_edges` |

第28条第3款的合成算例以分计。仅有指定资格且处罚条件已满足时，0（省略罚款）、1、499999、5000001 均不通过，500000、500001、4999999、5000000 均通过。仅有市场监管资格、其余基础事实成立时，拒不改正待查与已否定分别使下限方案未定与不成立，均不影响责令改正。

**复核边界**　标识或现场干预失误能否证明单位未实施措施，须结合实际措施和执行证据。严重程度、因果关系及拒不改正须另行认定。各款分别求值，不推断处罚可累加或排除减免。第8条三款及第29条均已逐款对照原文。模型不判断第8条第2款采购、配餐等要求及其他未列义务是否履行。既有[第10、28条线索](../../../reports/national_300_semantic_audit/04_administrative.md#L992)与[第22、30条线索](../../../reports/national_300_semantic_audit/04_administrative.md#L416)仍待复核，本专题未就其作出缺陷判断。

### 外卖商户已提醒适量点餐，页面缺少分量等信息，还会被警告吗？

按[主席令第七十八号](https://wb.flk.npc.gov.cn/flfg/PDF/7855f9007baf46bdafa3cdfae32039a4.pdf#page=1)和[市场监管总局全文](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html)核对 2021-04-29 版。第10条两句分别定位，第28条分三款定位。

| 条款 | 如何判断 | 定理 |
|---|---|---|
| 第10条第1款第1、2句 | 平台须显著提示适量点餐。通过平台提供服务的餐饮经营者须向消费者提供页面信息。按择一口径，分量、规格、建议消费人数或其他合格信息任一项成立即可。其他信息是否足够由外部认定。 | `delivery_criteria` |
| 第28条第1款 | 县级以上地方人民政府市场监管部门或该级政府指定部门对未主动提醒的餐饮经营者责令改正并警告。仅具平台身份者即使违反第10条第一句，两种读法下均不触发该款。兼营者另查餐饮身份。 | `reminder_routes`、`page_effect`、`reminder_disagreement` |
| 第28条第2款 | 同样的部门资格。餐饮经营者诱导或误导超量点餐且因此造成明显浪费，责令改正并警告。拒改才须罚款，含两端 100000 至 1000000 分。 | `excess_action`、`excess_range` |
| 第28条第3款 | 沿用上表生产经营责任。改正阶段本款未列警告，拒改罚款含两端 500000 至 5000000 分。 | `production_first`、`production_status` |

第7条第1款第2项规定主动提示提醒。具体话术能否构成主动防浪费提醒须另核，平台提示不能直接证明商户已提醒。

复现时，在模块末尾的算例中固定线上餐厅已主动提醒、指定部门资格成立。四类信息都缺失时，单独判断提醒的口径不触发第一款，把页面信息也视作线上提醒必要内容的口径触发第一款。仅其他信息待核时，后者待定。提供建议人数后，两者均不触发。这是两种待审假设的差异。信息缺失本身不能代替诱导、因果或严重性认定。

再看仅误导、仅有指定资格且其余基础事实成立的情形。拒改待核时，100000 分方案待定，99999 分方案已越界，两者均须改正并受警告。0 表示省略罚款。模型不决定档内具体金额、程序救济或减免。可运行 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_074 --articles 10,28` 对照五条记录。

### 第28条第2款既有金额检验

模块 `CnLaw.Semantics.Administrative.FixedFines.Administrative`，命名空间 `CnLaw.Semantics.FixedFine.FoodWaste`。

[#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的[原证明](../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean)。

| 条款 | 适用范围 | 定理 |
|---|---|---|
| 第28条第2款（补登记） | 诱导或误导超量点餐造成明显浪费且拒不改正，普通罚款为 1,000 至 10,000 元。 | `admissible_iff`、`edges1` |
