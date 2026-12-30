## 核验《消防法》第19、61条居住场所同楼、间距与停产停业并罚

[《中华人民共和国消防法》](https://yjglj.gz.gov.cn/zwgk/zcfgk/yjgl/flfg/content/post_11081988.html)（cn_04_034，版别 2021-04-29，施行日 2021-04-29）

模块 `CnLaw/Semantics/Administrative/FireProtection/MixedPremises.lean`，命名空间 `CnLaw.Semantics.FireProtection.MixedPremises`。

同一生产、储存或经营场所与同一居住场所配对。场所性质、是否同楼、安全距离和标准符合性分别取证。未核事实保留待定。只问相应条款是否触发，不就整栋建筑出具安全结论。

| 条款 | 模型和证明 | 可核对的区别 |
|---|---|---|
| 第19条第一款 | `dangerous`、`separate_breaches` | 易燃易爆危险品场所同楼禁令与安全距离义务分别判断。不同楼仍可能违反间距要求 |
| 第19条第二款 | `ordinary`、`shared_standard` | 其他物品场所同楼时才核国家工程建设消防技术标准。只有传入相同标准认定才与第61条第二款对照 |
| 第61条第一款 | `hazardousOrder`、`hazard_trigger`、`hazardous_proposal` | 危险品场所同楼或间距不足，任一成立即可 |
| 第61条第二款 | `ordinaryOrder`、`ordinary_proposal` | 其他物品场所既要同楼，又要不符合消防技术标准。承接前款处罚内容 |

`package_status` 核对拟案。先返回应停产停业并处罚款的状态，再返回方案匹配状态。停产停业命令与罚款均须具备。金额为整数分，500000 和 5000000 两端均计入，零表示未罚。未查清标准时，范围内方案保留待核，越界方案可直接排除。未判断同场所多种活动间的处罚竞合或个案减免。

### 复验

```sh
lake env lean CnLaw/Semantics/Administrative/FireProtection/MixedPremises.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.FireProtection.MixedPremises --articles 19 61 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_034
```
