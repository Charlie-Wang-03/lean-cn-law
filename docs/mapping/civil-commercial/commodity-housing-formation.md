# 商品房认购、订约定金与预售许可

模块 `CnLaw.Semantics.CivilCommercial.CommodityHousingSale.FormationAndDeposit`，命名空间 `CnLaw.Semantics.CivilCommercial.CommodityHousingSale.FormationAndDeposit`。针对《最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释》2020年修正本第2、4、5条。解释原为法释〔2003〕7号；法释〔2020〕17号修正决定于2020年12月23日通过，2021年1月1日施行。版本标识使用决定通过日期；不决定个案时间效力。原解释2003年6月1日施行。解释以待登记键 `commodity-housing-sale-interpretation` 表示，非全国法登记号。

[法院全文](https://gw.nscourt.gov.cn/nscourt/wzsy/swgk/sfwj/content/post_1473210.html)、[最高法公报全文](http://gongbao.court.gov.cn/Details/81b29f81359f5e0f216c2c5e693093.html)；[最高法修正决定](https://www.court.gov.cn/zixun/xiangqing/282621.html)；[住建部《商品房销售管理办法》第16条](https://www.mohurd.gov.cn/gongkai/zhengce/gzk/art/2022/art_17337_763912.html)，建设部令第88号，2001年6月1日施行，该规章暂用待登记键 `commodity-housing-sales-administration-measures`。

组合结果依次是：无证预售合同应认定无效、起诉前取得许可可以认定有效、单方原因按定金规定处理、双方不可归责返还定金、第5条认定本约。`components` 和 `components_negated` 分别给出五项成立及不触发的全部分量条件；待核由三值事实状态保留。可认定有效是裁量而非必然有效，也不消除行政责任。未落入第5条充分条件不代表本约不存在；主要内容须根据第16条及个案解释，不能机械认为十三项全部为必要条件。订约定金和购房款独立输入，不能仅凭名称认定用途或排除履约定金。

`same_contract_excludes_refund` 的一致性前提明确要求同一协议依第5条认定为本约时，不能同时作为同一本约未订立；这是演绎假设，不能替代事实与法律认定。第4条单方原因只转介定金规范，不自动给出没收或双倍。输入允许不一致事实，需在应用时核查。本文不涵盖时间效力、行政处罚和第6条登记备案规则；[2026年商品住房销售制度通知](https://www.mohurd.gov.cn/gongkai/zc/xzgfxwjk/art/2026/art_105194568.html)及其过渡安排和特定现房定金规定未纳入模型。独立法学审核及后续修订废止状况仍需核查。

| 对照范围 | 公开定理 |
| --- | --- |
| 五项结果成立、否定及待核的全称刻画 | `components`、`components_negated`、`components_undetermined` |
| 同一协议下一致性假设与返还结果 | `same_contract_excludes_refund` |
| 四项法源位置与原文 | `source_locations`、`licenseRule_quotation`、`depositRule_quotation`、`formationRule_quotation`、`salesTermsSource_quotation` |
| 条号、款号、版别和身份错配 | `source_mismatch_license`、`source_mismatch_deposit`、`source_mismatch_formation`、`source_mismatch_terms` |
