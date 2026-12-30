# 商标与商品服务的分层判断

模块 CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkSimilarity，命名空间 CnLaw.Semantics.IntellectualProperty.TrademarkSimilarity。

本模型依据《最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释》2020年修正本第8—12条及第23条，并以2019年商标法第57条第1、2项为局部分支；时间适用另行认定。司法解释使用待登记键 `spc-trademark-civil-interp-2020`，不是全国法编号。最高法[修正决定及附件](https://www.court.gov.cn/xinshidai/xiangqing/282641.html)。

- `public_spec` 包含相关消费者和与营销有密切关系的其他经营者。`same_spec` 采用视觉基本无差别，不加混淆。
- `mark_spec` 将综合标志相似与来源误认或联系误认相连；第10条的注意力、隔离比对及显著性与知名度作为原则保留，不机械计算；`comparisonPrincipleTerms` 将三项分别关联原文词组。
- `goods_spec`、`services_spec` 和 `cross_spec` 分别刻画三个对象组合；方面相同是外部综合认定，不是任一共同属性即成立。联系与混淆独立输入。
- `classification_spec` 和 `classification_reference` 固定综合结果时，分类意见不单独改变结果；实际综合判断仍可参考分类表。
- `paths_spec` 分别输入在同一种商品和类似商品上使用被控商标的事实，区分旧法两项；`first_no_use`、`second_no_use` 说明相应使用被否定时的结果，`first_independent` 和 `second_no_confusion` 刻画混淆的差别；`layered_spec` 将商品和商标判断接入两个路径，解释中的误认与旧法混淆不作同一化。其他侵权项、抗辩及救济不在该结果中。

三态合取只要一项否定即否定，析取只要一项成立即成立；其余证据不足时待核。全部事实和裁量由外部认定。并不主张司法解释在2027年之后当然有效或适用于具体案件。

`interpretation_source_provisions` 全部列明解释各规则的待登记身份、版别键、条号及款；`comparison_support_provisions` 列明第10条三项；`paths_source_provisions` 分别固定2019年商标法第57条第1、2项，`layered_source_provisions` 固定组合模型的主法源与支持法源。来源定位证明与对所有三态输入成立的 `*_spec` 计算证明是不同承诺；前者不替代官方语料核对或个案时间适用判断。
