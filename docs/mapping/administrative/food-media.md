## 核验《反食品浪费法》第22、30条平台发现用户违规与自身违法的边界

[《中华人民共和国反食品浪费法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html)（cn_04_074，版别 2021-04-29，施行日 2021-04-29）

模块 `CnLaw/Semantics/Administrative/FoodWaste/MediaDuties.lean`，命名空间 `CnLaw.Semantics.FoodWaste.MediaDuties`。

对同一主体、同一节目或音视频信息，分别输入用户与平台自身行为。核实为假与尚未查明分开处理。

| 条款 | 模型与定理 | 输出 |
|---|---|---|
| 第22条第一款 | `journalism`、`journalism_criteria`、`quality` | 新闻媒体在考察期间五项任务的履行，另查宣传报道真实、公正 |
| 第二款 | `prohibited`、`content_criteria` | 内容须宣扬浪费，制作、发布、传播中任一行为足以触发禁令。只曝光浪费不能直接认定为宣扬 |
| 第三款 | `intervention`、`response_order`、`user_only` | 平台发现用户违规后立即停止传输相关信息，情节严重时还应停止提供信息服务 |
| 第30条 | `enforcement`、`authority_and_escalation`、`fine_band` | 广播电台、电视台、网络音视频服务提供者自身行为。拟执法的广播电视、网信等部门须有对应职责 |

第30条依次输出责令改正并警告、应罚款及具有可选停业措施权限、拟处罚款符合本档。拒不改正或情节严重择一升级，两处严重性单独取证。第二列不表示必然暂停相关业务或停业整顿。罚款含 1000000 分与 10000000 分两端，零表示省略罚款。直接负责的主管人员和其他直接责任人员的法律责任另核。

平台确认用户违规，但平台自身未制作、发布或传播该内容，前者可触发立即停止传输，后者不触发本条对平台自身行为的处罚。若平台本身是否传播待核，不能按已排除处理。

### 复验

```sh
lake env lean CnLaw/Semantics/Administrative/FoodWaste/MediaDuties.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.FoodWaste.MediaDuties --articles 22 30 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_074
```
