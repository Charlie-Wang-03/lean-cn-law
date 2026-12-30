# 商标使用许可种类与被许可人起诉

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkLicenseStanding`，命名空间 `CnLaw.Semantics.TrademarkLicenseStanding`。

[最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释](https://ipr.mofcom.gov.cn/law/detail.shtml?id=2074)（2020年修正）第3条及第4条第1、2款是本模型依据；[修正决定](https://www.court.gov.cn/fabu/xiangqing/282671.html)自2021年1月1日起施行。`spc-trademark-civil-interp-2020` 是待登记来源键，不是全国法编号。解释保留援引的旧商标法条号；2026年修订商标法于2027年1月1日起施行，其时间衔接另核。

`Facts` 中 `scope`、`licensed`、`onlyOne`、`ownerMayUse`、`ownerMayLicenseOthers` 均针对同一商标及约定期间、地域、方式；后三项为约定结构，不是实际履行。`onlyOne` 成立表示约定仅许可该被许可人，`ownerMayLicenseOthers` 成立表示约定可另行许可他人。两者同时成立时，`agreementConflict` 报告冲突，三项 `classification` 均待核；这只报告输入矛盾，不裁断合同效力或解释优先次序。对于普通许可，本模型保守要求“不仅许可一人”也已查明；未查明不能直接定为普通许可。此处理及不同解释的法律后果须专家复核。

`paths` 依次为独占起诉、排他共同起诉、注册人不起诉时排他自行起诉、普通许可经明确授权起诉。侵权明确否定可决定路径否定；自行起诉的注册人不起诉、普通许可的起诉授权亦各为独立条件。共同起诉不要求注册人不起诉。第4条第1款的利害关系人是开放列举；否定只表示本条特定路径未确立，不排除其他诉权，也不决定受理或救济。

`classificationSpec1`–`classificationSpec3` 与 `pathsSpec1`–`pathsSpec4` 分别列示成立、否定与待核条件；对应 `classification_spec1`–`classification_spec3` 与 `paths_spec1`–`paths_spec4` 全称绑定实际输出。`agreement_conflict_iff`、`conflict_classification` 与 `conflict_paths` 明示冲突边界。各输出均有三态见证。`article3_exact`、`article4p1_exact`、`article4p2_exact` 锁定来源身份、位置和原文；来源完整快照、跨时效力与法学复核尚待完成。

`ordinary_interpretations_disagree` 比较一种不额外核实“仅许可一人”否定的条文直读候选与保守入口：在该项待核时，普通许可及其授权起诉可能出现成立与待核之别。比较不表示法院已经采纳任一口径；候选的可采性须法学复核。
