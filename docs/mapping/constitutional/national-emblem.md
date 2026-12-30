---

## 国徽法｜悬挂用国徽的制作、尺度与禁挂事由

[《中华人民共和国国徽法》](https://wb.flk.npc.gov.cn/flfg/PDF/c42d9adfc948404c993f5587a800b67a.pdf)（`cn_02_021`）于 2020-10-17 第二次修正，[修正决定](https://www.court.gov.cn/xinshidai/xiangqing/263741.html)自 2021-01-01 施行。条款引文见模块，版别日取修正日。

模块 `CnLaw.Semantics.Constitutional.NationalEmblem.Display`，命名空间 `CnLaw.Semantics.NationalEmblem`。

| 条款 | 核对问题 | 规则与定理 |
|---|---|---|
| 第十四条 | 破损、污损、不合规格任一成立即禁挂。仅当三者均排除时才能排除本条事由 | `prohibited`、`prohibited_iff`、`excluded_iff` |
| 第十六条第一款 | 所有悬挂用国徽均核国家指定资格和同一企业统一制作的事实 | `production`、`production_iff` |
| 第十六条第一款第一至三项 | 直径仅有 100、80、60 厘米三档通用尺度。正有理数按交叉相乘比较 | `standard`、`standard_iff`、`unclassified_iff`、`diameter_examples` |
| 第十六条第二款 | 非通用且确有需要才确认触发。触发后，按通用尺度成比例适当缩放、适应使用目的、所在建筑物、周边环境四项缺一不可 | `specialDuty`、`specialFailure`、`duty_iff`、`failure_iff`、`missing_size`、`special_examples` |
| 第十四条与第十六条 | 满足缩放和适应性要求仍可能因破损禁挂 | `display_examples` |

### 合成对照与复核边界

- 标称直径 79.9、80、80.1 厘米中仅 80 属通用尺度，800/10 与 80 等值。记录缺失、零直径或零分母保留未定。
- 90 厘米且确有需要，其余三项成立时，环境适应性从成立变为否定，第二款未履行从否定变为成立。该项缺证则未定。需要性被否定时，本款不触发；需要性缺证且环境不适应时，未履行仍未定。
- 同一 90 厘米样例，四项均满足且无破损、污损时，规格鉴定缺失使禁挂判断未定，确认符合规格可排除本条禁因。此时单改为破损即禁挂。排除禁因不授予许可。
- 2026-12-13 核对了 [GB 15093-2025《国徽》](https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=997D1DA5948EAAFDFA486CB9904BC8BF)的标准信息。模型只比标称值，实测公差、规格鉴定和需要性均须另核。非通用尺度本身不足以推出不合规格。

### 待审核的抽取差异与逐条机器核验状态

本专题已接入全法逐条原文—规则机器核验（NormVerify，统一采用修正版别日 `2020-10-17`，单法注册分片见 `scripts/norm_verify_registrations/cn_02_021.json`）：

- 第十四条已完成类型化投影核验并达到整条完整覆盖（`art14p1Projection`）。
- 第十六条第一款统领句已完成类型化投影核验（`art16p1LeadProjection`），三档通用直径尺度原文映射由 `standardDiametersMapping` 完整覆盖；因上游 `CnLawNational.N.Constitutional.S021.i_24` 引句未收录第（一）至（三）项，该条在机器核验中维持部分覆盖。
- `CnLawNational.N.Constitutional.S021.i_25`（第十六条第二款）的引句保留“应当”，规范类型却误抽为 `.permission`、动作改写为“可以”。本模块按条件义务建模，仅保留第二款完整逐字原文映射（`art16p2NormMapping`），不为该失真记录伪造许可投影，留待上游重抽复核；未据此认定立法缺陷。
