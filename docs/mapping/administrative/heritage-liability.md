## 核验《非物质文化遗产法》境外调查的合作义务和两档罚款（第38、40至42条）

[《中华人民共和国非物质文化遗产法》](https://whly.hebei.gov.cn/c/2024-04-08/576803.html)（cn_04_056，版别 2011-02-25，施行日 2011-06-01）

模块 `CnLaw/Semantics/Administrative/IntangibleHeritage/Liability.lean`，命名空间 `CnLaw.Semantics.IntangibleHeritage.Liability`。

第41条对境外组织援引第15条整条，对境外个人只援引第一款。两个入口分别用于身份已核明的组织、个人。身份未定时应保留两种条件结果。每次核同一调查、同一时点。这里只回答本条能否触发，不能据此宣告整项调查合规。

| 条款 | 模型与定理 | 适用条件及后果 |
|---|---|---|
| 第38条 | `discipline`、`discipline_routes` | 文化主管部门或其他有关部门工作人员在保护、保存工作中玩忽职守、滥用职权或徇私舞弊的，依法处分。第39条另由 `Survey.surveyDiscipline` 处理 |
| 第40条 | `destruction`、`damage_routes` | 违法破坏非遗组成部分的实物和场所，触发民事责任，治安处罚还需治安违法成立。对象归属与破坏事实外核 |
| 第41条第一款 | `organization`、`organization_outcome` | 审批、报送或与境内非遗学术研究机构合作任一路径违反即可。严重时并罚 10000000 至 50000000 分 |
| 第41条第二款 | `individual`、`individual_outcome`、`disjoint_fines` | 只核审批和报送。严重时并罚 1000000 至 5000000 分 |
| 第42条 | `criminal`、`criminal_threshold` | 违反本法且构成犯罪才进入刑事责任。情节严重不能替代犯罪构成 |

第15条第一款要求相应省级人民政府文化主管部门批准，跨两个以上省级行政区域时须报经国务院文化主管部门批准。批准层级的事实认定可对照 `PublicServices/Culture.lean`。该模块的 `completed` 还检查第16条等事实，不能将其否定直接当作第41条事由。

`common_evidence` 区别审批和报送。调查结束后向批准机关报送调查报告，以及取得的实物图片、资料复制件。何时可认定未提交由外部核实。证实没有取得相应材料时无漏交，未知时保留待核。已批准且未到报送阶段，只有欠缺合作这一事实时，`cooperation_boundary` 与 `partner_irrelevant_to_individual` 分别锁定组织的触发及个人结果不变。

第41条三列依次为文化主管部门责令改正、警告并没收违法所得及调查取得实物、资料的触发状态，严重时并罚的状态，以及具体拟罚金额是否符合。金额用分，含两端，零为省略罚款。`disjoint_fines` 证明两档无共同可接受金额。没收对象实际存在、严重性、个案减免与竞合均另查。

### 复验

```sh
lake env lean CnLaw/Semantics/Administrative/IntangibleHeritage/Liability.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.IntangibleHeritage.Liability --articles 38 40 41 42 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_056
```
