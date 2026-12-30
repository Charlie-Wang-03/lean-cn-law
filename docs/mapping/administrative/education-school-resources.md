---

## 学校建设保障、教学物资和教育信息化

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 64 至 66 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。先判断事项和主体，再核对该项措施。具体进口税收条件另见[财关税〔2026〕7 号](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247779/content.html)第一至四条和[财关税〔2026〕9 号清单通知](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247785/content.html)。学校进口教学用品与出版物进口单位为学校进口图书资料的主体、税种及清单范围须另查。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.SchoolResources`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第64条 | 地方各级政府及其有关行政部门对学校基本建设负规划和统筹职责。 | `planning_scope` |
| 第64条 | 纳入城乡建设规划、统筹用地和所需物资逐项检查。 | `works_gap`、`materials_independent` |
| 第64条 | 按国家规定确定建设优先、优惠措施的适用范围。 | `works_measure` |
| 第65条 | 出版发行、生产供应、进口分别匹配品类，进口还须核对用途。 | `operation_routes`、`separate_shipments` |
| 第65条 | 各级政府按国家规定实行具体措施，适用但未落实才有该项缺口。 | `goods_measure`、`line_gap` |
| 第65条 | 一笔即可证明缺口。政府身份未排除时，清单不全不能排除全部缺口。 | `gap_witness`、`clear_inventory`、`unresolved_inventory` |
| 第66条第1款 | 国家推进教育信息化，按基础设施、资源共享、教学和管理水平核对。 | `digital_scope` |
| 第66条第2款 | 县级以上政府及其有关部门发展教育信息技术和其他现代化教学方式。 | `development_scope` |
| 第66条第2款 | 有关行政部门应优先安排并给予扶持。只证实优先安排不能补足扶持。 | `priority_and_support`、`priority_does_not_supply_support` |
| 第66条第3款 | 国家鼓励学校及其他教育机构推广运用现代化教学方式。 | `promotion_scope` |
| 第64、65、66条 | 逐项固定法源、版本、条号和款号。 | `resources_sources` |
