## 外国中央银行财产的司法强制措施豁免（第 1 至 4 条）

[《中华人民共和国外国中央银行财产司法强制措施豁免法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=11106)（cn_02_038，版别 2005-10-25，自公布之日起施行）

模块 `CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty`，命名空间 `CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty`（源码 [CentralBankProperty.lean](../../../CnLaw/Semantics/Constitutional/Immunity/CentralBankProperty.lean)）。

本法共四条。模块用三值事实（成立、不成立、待定）判断同一财产面对同一项拟采取措施时，第 1 条的豁免是否成立、第 3 条的对等原则是否启动；未核实的事实保持待定，不以否定代替未知。既有[StateProperty.lean](../../../CnLaw/Semantics/Constitutional/Immunity/StateProperty.lean)另以布尔输入将本法与《外国国家豁免法》并列比较（其 `cn_02_052` 声明及 [state-property-immunity.json](../../../data/semantic_coverage/state-property-immunity.json) 登记保持原状）；第 4 条施行日的精确公历判定见 [CentralBankImmunityAndCrossStatute.lean](../../../CnLaw/Semantics/Constitutional/Immunity/CentralBankImmunityAndCrossStatute.lean) 与 [foreign-relations-treaties.json](../../../data/semantic_coverage/foreign-relations-treaties.json)。

| 条款 | 模型与定理 | 适用条件及后果 |
|---|---|---|
| 第1条 | `coveredMeasure_iff`、`writtenWaiver_iff`、`waived_iff`、`immune_iff`、`either_written_waiver`、`unwritten_waiver_ineffective`、`designation_excludes` | 中华人民共和国对外国中央银行财产给予财产保全和执行的司法强制措施豁免。银行或其所属国政府任一方书面放弃，或者该财产已指定用于财产保全和执行，各自排除豁免。非书面放弃与未放弃结果相同 |
| 第2条第1款 | `foreignCentralBank_iff`、`kinds_and_exclusions` | 机构属于外国或区域经济一体化组织，且为中央银行或履行中央银行职能的金融管理机构，共四种组合。我国中央银行、商业银行等被排除 |
| 第2条第2款 | `centralBankProperty_iff` | 列举现金、票据、银行存款、有价证券、外汇储备、黄金储备、不动产，并以“其他财产”兜底，故只看财产是否归属该银行，不按类别或存放地点排除 |
| 第3条 | `literalCounterpart_iff`、`reciprocity_iff`、`reciprocityRoute_iff`、`defaultImmunity_iff`、`regional_organization_text_gap` | 外国对我国中央银行或特别行政区金融管理机构的财产不给予豁免，或者给予的豁免低于本法，任一情形即按对等原则办理。对等原则启动后，第 1 条的豁免结论不再直接决定结果，模型不推定对等处理的具体内容 |
| 第4条 | `art4Projection` | 本法自公布之日（2005 年 10 月 25 日）起施行，公历边界见同目录 `CentralBankImmunityAndCrossStatute` |

`enforcement_boundary` 以外国中央银行自有存款面对执行为例：无放弃、无指定时豁免成立；只有口头放弃时结果不变；所属国政府书面放弃、财产已指定、措施不属于保全或执行时豁免不成立；归属待定时结论待定；外国对我国给予较低豁免时转入对等原则。

### 留待法学复核的条文差异

第 2 条把区域经济一体化组织的中央银行纳入本法，第 3 条的对等触发主体只写“外国”。`regional_organization_text_gap` 证明：同样不给予我国中央银行财产以豁免，按文义只有外国一方会启动对等原则，区域经济一体化组织一方不会。这一差异可能属于有待解释填补的规范空白，也可能是立法有意的设计，模型按文义处理并在前提中写明，是否类推适用留待法学复核。第 1 条“所属国政府”同样以国家为前提，区域经济一体化组织中央银行的放弃主体须按个案核实。

### 原文逐条核验边界

- **第 2、3、4 条（整条完整核验）**：第 2 条第 1 款将定义原文解码为四种主体组合；第 2 条第 2 款按“、”“以及该银行的”“和”三处连接逐项解码八类财产，删项或改词均失败；第 3 条核对中华人民共和国的主体地位及两项对等触发条件（上游规则检查误把条件句中的“不给予中华人民共和国……”认作受事，主句实为中华人民共和国作主语）；第 4 条核对施行时间“自公布之日起”。
- **第 1 条（诚实保留部分核验）**：全国规范层第 1 条抽取记录（`S038.i_0`）漏掉了授予豁免的主体“中华人民共和国对”，并将受豁免对象“外国中央银行财产”误置于主动谓语“给予财产保全和执行的司法强制措施的豁免”的主体位置。本模块对第 1 条建立了覆盖全部 76 个实质字符的逐字映射，故意不附投影，避免掩盖上游抽取失真，留待上游抽取修正后再补齐结构投影。

### 复验

```sh
lake env lean CnLaw/Semantics/Constitutional/Immunity/CentralBankProperty.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty --articles 1 2 3 4
python scripts/semantic_coverage.py --law-id cn_02_038
```
