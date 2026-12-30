## 增值税法第24条四项免税项目条件
《中华人民共和国增值税法》（`cn_05_067`，版别 2024-12-25）第24条第一款第（一）（二）（七）（九）项、第二款与第三十八条，配套实施条例与财政部 税务总局公告2026年第10、25号。仅判各项目级条件，不认定单独核算、放弃优惠、最终免税或应纳税额；无结论不等于应税。[增值税法](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html)、[实施条例](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html)、[2026 年第 10 号公告](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html)、[2026 年第 25 号公告](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5252024/content.html)。
### 第24条第一款第（一）项：自产初级农产品

模块 `CnLaw.Semantics.Economic.Taxation.VatOwnAgriculturalProducts`，命名空间 `CnLaw.Semantics.VatOwnAgriculturalProducts`。

核对同一卖方和同一批产品的初级农产品分类及自产事实。分开普通外购转售、外购农产品生产加工与 2026–2027 年依法设立登记的农民专业合作社销售本社成员自产初级农产品的路径。缺证不作结论；不包括农业服务。仅在适用范围已确认（2026 年起且版本与证据关联已核实）时判本项条件，不认定最终免税或应纳税额。

模型：`assessModel`；明列模型 `activities`、`origins`、`findings` 及对应构造子映射 `activitiesMapping`、`originsMapping`、`findingsMapping`。

| 条文与证明 | 条件与边界 | 定理 |
| --- | --- | --- |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L86) | 适用范围未成立（年份在 2026 年前或版本与证据关联未确认）时无结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.outside` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L89) | 初级农产品分类待核时无结论，不推定免税或应税。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.unknown_product` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L92) | 在适用范围已确认的前提下，产品已确认非初级农产品当且仅当得出项目外结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.nonprimary_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L99) | 在适用范围已确认且产品已确认属初级农产品的前提下，四类直接生产活动任一且自产已确认，当且仅当得出对应自产结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.direct_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L108) | 在适用范围已确认、产品已确认属初级农产品的前提下，合作社依法设立登记、生产者为本社成员、本批为成员生产三项均已确认且年份不晚于 2027 年，当且仅当得出合作社结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.cooperative_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L116) | 在适用范围已确认且产品已确认属初级农产品的前提下，外购转售当且仅当得出外购转售排除结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.resale_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L124) | 在适用范围已确认且产品已确认属初级农产品的前提下，用外购农产品生产加工当且仅当得出该排除结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.purchased_input_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L132) | 产品已确认属初级农产品但来源归属待核时无结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.unresolved_origin` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L136) | 产品已确认属初级农产品、来源为直接生产但自产未确认（已否定或待核）时无结论。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.incomplete_direct` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L141) | 产品已确认属初级农产品且来源为合作社路径时，无结论当且仅当适用范围未成立、年份晚于 2027 年，或三项合作社要件任一未确认。 | `CnLaw.Semantics.VatOwnAgriculturalProducts.cooperative_refusal` |

### 第24条第一款第（二）项：医疗服务

模块 `CnLaw.Semantics.Economic.Taxation.VatMedicalExemption`，命名空间 `CnLaw.Semantics.VatMedicalExemption`。

核对医疗机构执业资格，排除营利性美容医疗机构；就医者服务须在国家项目规范内且价格不高于核定参照，向社会提供的卫生防疫、卫生检疫分开判断。不判断机构间委托的另行优惠。仅在适用版本、同笔交易与同一供应者三项均已确认时判本项条件；任一已否定为模型外，任一待核且无已否定时为未决。不认定最终免税或应纳税额。

模型：`assessModel`、`qualifiedModel`；明列模型 `publicServices`、`supplies` 及对应构造子映射 `publicServicesMapping`、`suppliesMapping`。

| 条文与证明 | 条件与边界 | 定理 |
| --- | --- | --- |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L111) | 适用版本、同笔交易、同一供应者任一已否定时为模型外，不作项目否定结论。 | `CnLaw.Semantics.VatMedicalExemption.scope_mismatch` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L115) | 三项范围事实无一已否定但至少一项待核时为未决。 | `CnLaw.Semantics.VatMedicalExemption.missing_scope` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L122) | 得出项目内结论当且仅当三项范围事实均已确认，且在全确认范围下亦得出项目内结论。 | `CnLaw.Semantics.VatMedicalExemption.confirmed_pass` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L134) | 在全确认范围下，年份在 2026 年前为模型外。 | `CnLaw.Semantics.VatMedicalExemption.before_effective` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L137) | 在全确认范围下，机构间委托医疗为模型外，另行优惠不在本模型裁决。 | `CnLaw.Semantics.VatMedicalExemption.commission_out` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L140) | 在全确认范围下，项目外或分类不明供应为模型外。 | `CnLaw.Semantics.VatMedicalExemption.unsupported` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L143) | 已核定收费恰等于参照价时价格条件成立。 | `CnLaw.Semantics.VatMedicalExemption.at_limit` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L145) | 已核定收费高于参照价时价格条件已否定。 | `CnLaw.Semantics.VatMedicalExemption.above_limit` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L165) | 在全确认范围与 2026 年起的前提下，就医者服务得出项目内结论当且仅当机构四项资格均已确认、服务对象与项目规范列示均已确认，且价格已核定且不高于参照价。 | `CnLaw.Semantics.VatMedicalExemption.patient_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L172) | 在全确认范围与 2026 年起的前提下，卫生防疫或卫生检疫得出项目内结论当且仅当机构四项资格均已确认且向社会提供已确认。 | `CnLaw.Semantics.VatMedicalExemption.public_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L177) | 在全确认范围与 2026 年起的前提下，就医者服务得出项目外结论当且仅当机构资格、服务对象、项目列示、价格条件中至少一项已否定。 | `CnLaw.Semantics.VatMedicalExemption.patient_outside` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L182) | 在全确认范围与 2026 年起的前提下，公共卫生服务得出项目外结论当且仅当机构资格或向社会提供中至少一项已否定。 | `CnLaw.Semantics.VatMedicalExemption.public_outside` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L186) | 在全确认范围与 2026 年起的前提下，就医者服务未决当且仅当各项要件无一已否定且至少一项待核。 | `CnLaw.Semantics.VatMedicalExemption.patient_unresolved` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L192) | 在全确认范围与 2026 年起的前提下，公共卫生服务未决当且仅当各项要件无一已否定且至少一项待核。 | `CnLaw.Semantics.VatMedicalExemption.public_unresolved` |

### 第24条第一款第（七）项：育养、婚介与殡葬

模块 `CnLaw.Semantics.Economic.Taxation.VatCareAndCivilServices`，命名空间 `CnLaw.Semantics.VatCareAndCivilServices`。

分别核对托幼保育、养老照料、残疾人服务、婚姻介绍及殡葬服务。托幼须核对收费类型及标准，殡葬须核对服务及价格管理条件；墓位销售不推定为墓穴租赁。仅在 2026 年起且适用版本已确认时判本项条件；版本待核或已否定时为模型外，不作项目内或项目外结论。不认定最终免税或应纳税额。

模型：`assessModel`；明列模型 `providers`、`tariffs`、`childFees`、`funeralServices`、`supplies`、`funeralSupplies` 及对应构造子映射。

| 条文与证明 | 条件与边界 | 定理 |
| --- | --- | --- |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L123) | 模型外当且仅当年份在 2026 年前、适用版本未确认，或供应类型不在本模型分类内。 | `CnLaw.Semantics.VatCareAndCivilServices.scope_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L127) | 项目内当且仅当 2026 年起、适用版本已确认，且该供应全部要件均已确认。 | `CnLaw.Semantics.VatCareAndCivilServices.within_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L141) | 项目外当且仅当 2026 年起、适用版本已确认，且该供应至少一项要件已否定。 | `CnLaw.Semantics.VatCareAndCivilServices.outside_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L146) | 未决当且仅当 2026 年起、适用版本已确认，该供应要件无一已否定且至少一项待核。 | `CnLaw.Semantics.VatCareAndCivilServices.unresolved_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L151) | 在 2026 年起且适用版本已确认的前提下，托育项目内当且仅当依法设立、资格、实际育养、收费标准内均已确认，收费为保育费或保育教育费，且收费标准证据已确认。 | `CnLaw.Semantics.VatCareAndCivilServices.child_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L158) | 在 2026 年起且适用版本已确认的前提下，养老项目内当且仅当依法设立、集中住宿、照料护理、实际育养四项均已确认。 | `CnLaw.Semantics.VatCareAndCivilServices.elder_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L163) | 在 2026 年起且适用版本已确认的前提下，残疾人服务项目内当且仅当依法设立、专门服务、实际育养三项均已确认。 | `CnLaw.Semantics.VatCareAndCivilServices.disability_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L168) | 在 2026 年起且适用版本已确认的前提下，婚姻介绍项目内当且仅当介绍服务已核实。 | `CnLaw.Semantics.VatCareAndCivilServices.marriage_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L173) | 在 2026 年起且适用版本已确认的前提下，明列殡葬服务项目内当且仅当收费经核定或实行政府指导价管理至少一项已确认。 | `CnLaw.Semantics.VatCareAndCivilServices.funeral_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L178) | 墓穴销售本身在任何年份与版本状态下均为模型外，不推定为墓穴租赁。 | `CnLaw.Semantics.VatCareAndCivilServices.grave_sale_excluded` |

### 第24条第一款第（九）项：文化宗教活动门票

模块 `CnLaw.Semantics.Economic.Taxation.VatFirstGateAdmission`，命名空间 `CnLaw.Semantics.VatFirstGateAdmission`。

核对法定举办主体、活动类型和可归属的第一道门票；排除另售内部门票与附属收入。只处理已核实在举办方场所的单笔收入，不推断场外活动应税。仅在适用规则已确认、票据归属已确认且其余覆盖与匹配条件均成立时给出项目归属；任一确认字段已否定或待核时均无结论，无结论不等于应税。不认定最终免税或应纳税额。

模型：`groundModel`；明列模型 `institutions`、`organizers`、`activities`、`charges`、`grounds` 及对应构造子映射。

| 条文与证明 | 条件与边界 | 定理 |
| --- | --- | --- |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L103) | 给出任一项目归属当且仅当覆盖条件、匹配条件均成立且举办主体与活动类型分类为该归属。 | `CnLaw.Semantics.VatFirstGateAdmission.ground_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L107) | 无结论当且仅当覆盖条件不成立、匹配条件不成立，或举办主体与活动类型不属明列组合；无结论不等于应税。 | `CnLaw.Semantics.VatFirstGateAdmission.none_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L111) | 明列机构文化活动归属当且仅当覆盖与匹配均成立、举办者为明列机构且活动为文化活动。 | `CnLaw.Semantics.VatFirstGateAdmission.institution_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L117) | 宗教场所文化活动归属当且仅当覆盖与匹配均成立、举办者为宗教场所且活动为文化活动。 | `CnLaw.Semantics.VatFirstGateAdmission.venue_culture_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L123) | 宗教场所宗教活动归属当且仅当覆盖与匹配均成立、举办者为宗教场所且活动为宗教活动。 | `CnLaw.Semantics.VatFirstGateAdmission.venue_religion_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L129) | 收费不是第一道门票时无结论。 | `CnLaw.Semantics.VatFirstGateAdmission.first_gate_required` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L132) | 活动标识与票据标识不一致时无结论。 | `CnLaw.Semantics.VatFirstGateAdmission.mismatch` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L135) | 举办方场所未确认（已否定或待核）时无结论，不推断场外活动应税。 | `CnLaw.Semantics.VatFirstGateAdmission.site_required` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L138) | 在 2026 年 1 至 8 月且适用规则已确认的前提下，覆盖条件成立当且仅当过渡期事项已发生未处理已确认。 | `CnLaw.Semantics.VatFirstGateAdmission.early_transition` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L171) | 给出任一项目归属当且仅当覆盖条件成立、标识与场所与第一道门票条件均成立、票据归属已确认，且举办主体与活动类型分类为该归属。 | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L179) | 给出任一项目归属当且仅当年份月份在范围内、适用规则已确认、过渡期条件成立、匹配条件成立，且举办主体与活动类型分类为该归属。 | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_iff` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L187) | 票据归属未确认（已否定或待核）时无结论。 | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_required` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L191) | 适用规则未确认（已否定或待核）时无结论。 | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_required` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L195) | 同一已成立输入仅把票据归属改为已否定或待核即无结论，锁定该字段不可忽略。 | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_contrast` |
| [第24条](../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L200) | 同一已成立输入仅把适用规则确认改为已否定或待核即无结论，锁定该字段不可忽略。 | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_contrast` |
