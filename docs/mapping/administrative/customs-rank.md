---

## 海关工作人员职务变动时的关衔调整

[《中华人民共和国海关关衔条例》及主席令第八十五号](https://www.shanghai.gov.cn/nw9771/20200906/0001-9771_681.html)于 2003-02-28 通过、公布并施行。全国目录 `cn_04_041`，模块 `CnLaw.Semantics.Administrative.CustomsRank.Adjustment`，命名空间 `CnLaw.Semantics.CustomsRank`。

| 条款 | 模型与可核验结论 | 公开定理 |
| --- | --- | --- |
| 第七条（一）至（五） | `level` 从二级关务员到海关总监依次编码 1 至 13，无重复、无空档；五等十三级原文列表与 `level` 顺序逐一对应。 | `level_unique`、`levels_exact`、`art7_list_levels`、`art7_list_complete` |
| 第八条（一）至（十） | `band` 按新职务返回最低、最高衔，含两端；仅署级正职、署级副职各对应单一关衔；十项职务与幅度的列举列表与 `band` 图像完全一致。 | `band_ordered`、`single_rank_iff`、`art8_list_iff_band`、`intro_models_agree` |
| 第十五条 | `raiseToFloor` 在提升职务且原衔严格低于下限时要求升至下限。 | `raise_iff`、`raise_pending_iff` |
| 第十九条 | `lowerToCeiling` 在因不胜任现任职务被调任下级职务且原衔严格高于上限时要求降至上限，批准权限仍按原关衔核对。 | `lower_iff`、`lower_pending_iff` |
| 第十五、十九条 | 幅度内两条都不触发。同一原衔与新职不会同时要求升降。 | `within_band`、`exclusive` |

以新任科级正职为例。提升职务时，三级关务督办须升至二级关务督办，已是二级或一级关务督办则不触发。因不胜任下调时，一级关务督察须降至二级关务督察，批准权限按一级关务督察核对。原为二级或三级关务督察则不触发。即使超上限，事由未核定也只返回待核，已否定该事由则不触发。

输入须核实为持有关衔的海关工作人员、原衔及新任职务。模型不推定现代职级与条例职务称谓的对应关系，不适用于警衔。这里只判断指定条款的调整义务，不据此断言其他晋级事由不存在、已培训合格、已获批准或已实际调衔。本条例其余 19 条（总则、授予、晋级期限与跨等培训、保留、处分降级与取消及附则）见同目录 `CnLaw.Semantics.Administrative.CustomsRank.CustomsRankLifecycle` 及 `docs/mapping/administrative/military-fire-customs-ranks.md`，两模块合并覆盖全法全部 23 条并统一采用 `2003-02-28` 公布施行版别。

### 全法逐条原文—规则机器核验（NormVerify）接入与上游抽取边界

本条例全部 23 条已接入逐条原文—规则机器核验（独立核验登记见 `scripts/norm_verify_registrations/cn_04_041.json`，对应 `CnLawNational.N.Administrative.S041` 全部 29 款、36 条抽取记录，且同步补充了 `nv_art12_years_match_track` 与 `nv_art20_exemption_only_lowest` 等条文对齐定理）：

- **完整核验**（19 条）：第 2 至 6、9、10、12 至 23 条全部通过逐字原文映射与类型化投影校验。
- **诚实标记为部分核验**（4 条，均源于上游抽取层边界）：
  - 第 1 条：上游抽取记录在事项字段省略了“根据宪法”，本模型将带投影的映射收窄至已抽取的立法目的与制定句，另将“根据宪法”单独作无投影原文字符映射，不在不完整抽取上虚报完整核验（实质四要件规则见 `art1PurposeModel`）。
  - 第 7、8、11 条：上游抽取记录的引文仅截取各条统领句、未包含编号分项（一）至（五）／（十）／（四）；两模块保留三条完整原文字符映射，并对全部三条统领句抽取记录提供逐项输入依赖的类型化投影，待上游重新抽取分项引文后即可转入完整核验。
