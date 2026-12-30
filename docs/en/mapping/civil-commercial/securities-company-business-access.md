## Business access, capital and approvals for securities firms

Module `CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess`, namespace `CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess`.

[Securities Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`), revised 2019-12-28, effective 2020-03-01. Amounts are in fen. Taking the higher applicable floor for mixed portfolios is a modeling assumption. Paid-in capital, prudential grounds and legal effect are outside scope.

| Provision | Test and limits | Theorems |
| --- | --- | --- |
| 120.1 | `categories` / `businessAccess` Keep all eight items in order, counting underwriting and sponsorship together. Each business needs its own approval and a permit. Item 5 agrees with the existing margin test and cannot supply approval for another item. | `broker_category_order`, `broker_item_access` |
| 121.1 | `capitalFloor` Activities confined to items 1–3 require RMB 50 million. Count distinct items in 4–8. One requires RMB 100 million and 2 or more require RMB 500 million. Mixed portfolios take the higher applicable floor. Brokerage plus two margin transactions still requires RMB 100 million. A missing or empty list yields no tier. | `broker_floor_missing`, `broker_portfolio_tiers`, `broker_duplicate_item` |
| 121.2 | `adjustment` A proposed minimum 1 fen below the floor fails. Equality or 1 fen above passes the amount test. A missing amount or tier leaves it open. | `broker_adjustment_pending`, `broker_adjustment_limit`, `broker_adjustment_cent` |
| 122 | `matters` / `changeReview` Check scope, major shareholder and controller changes, merger, division, suspension, dissolution and bankruptcy separately. When adding margin business changes scope and the same approval is at issue, a permit cannot replace that approval. | `firm_change_review`, `margin_expansion_gap`, `margin_expansion_access` |
| 122 | `combinedChange` For the first three changes, test whether any occurred and whether approval covers the change under review. Approval resolves the gap without cancelling the duty. Company-specific results remain open unless firm status is established. | `broker_change_trigger`, `broker_change_outstanding`, `broker_change_gap_cases`, `broker_unverified_company` |
