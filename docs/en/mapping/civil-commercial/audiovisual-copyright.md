## Ownership of audiovisual works and separate exercise of rights

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.AudiovisualCopyright`. Namespace `CnLaw.Semantics.AudiovisualCopyright`.

[Articles 17 and 19 of the Copyright Law of the PRC](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html) as amended for the third time on 11 November 2020, under the [decision effective 1 June 2021](https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html).

Article 17 governs the whole in paragraphs 1 and 2. Under paragraph 3, `assess` tests one right in one component work.

| Theorem | Result |
| --- | --- |
| `producer_for_film_or_drama` | The producer owns copyright in a film or television drama as a whole. |
| `other_fallback` | For other audiovisual works, absent or unclear terms give the producer ownership. |
| `unresolved_iff` | Ownership remains pending exactly for other audiovisual works with unknown agreement facts. |
| `nonproducer_iff` | A person other than the producer owns the whole exactly when a clear agreement names that person for an audiovisual work outside paragraph 1. An agreement may also name the producer. |
| `separate_iff` | This ground holds exactly when the claimant is the component’s author, the component is separately usable and the author holds the right. |
| `negated_iff` | This ground fails exactly when the claimant is someone else, separate use is impossible or the author lacks the right. |
| `pending_iff` | The result stays open exactly when the author claims personally, neither remaining condition fails and at least one is unknown. |
| `separate_invariant` | Changing any facts about the whole leaves the separate exercise result unchanged for the same claimant and component. |
| `agreement_and_separate` | For a separately usable component whose author holds the right, the author can exercise it whether title to the other audiovisual work is clearly allocated to anyone, unclear or unallocated. |

The version, category, producer and identities must be established independently. There is no subsequent assignment. Scripts and music are examples. Unknown identity cannot be encoded as a different person. Review employment under Article 18 separately.

### How Article 17 determines ownership of the whole

| Theorem | Result |
| --- | --- |
| `owner_from_clauses_iff` | A given holder owns the whole exactly under the producer rule in paragraph 1 or, for other audiovisual works, by clear allocation to that holder or by default as producer. |

Paragraph 1 pairs producer ownership with each of film and television drama. Paragraph 2 covers other audiovisual works. Its opening clause lets the parties determine ownership. The model takes the identity of any agreed holder from case evidence. The extracted fallback condition lists two alternatives, no agreement and unclear terms. The model also checks the category from the opening clause. Pending evidence satisfies neither alternative.

### What the text establishes

The six projections for Article 17 in national module S004 compare the extracted statements and their conditions with the text. In `i_30`, screenwriters, directors, cinematographers, lyricists, composers and other authors have attribution rights and a right to remuneration under their contracts with the producer. In `i_31`, the fallback applies only to other audiovisual works. The proviso mentions attribution and remuneration without repeating the contract language. Its scope under a clear ownership agreement remains open here. The projections do not determine a payment due. The separate exercise clause in `i_32` concerns the author’s own rights.

### Commissioned components under Articles 17(3) and 19

`commissionedComponent` uses the [commission rule](copyright-ownership.md) for a confirmed commission where initial ownership governs a single holder’s economic right. The holder’s identity may remain unresolved. Identify the author and contractor separately. Exclude joint ownership and competing grounds. The author claims personally. The second result concerns only the author’s ground under Article 17(3). It leaves the commissioning party’s permission to use the work open. For example, if the contractor owns the right by default, changing the identified author from the contractor to a different person defeats this ground even when the component is separately usable. Ownership of the film stays with the producer.

| Theorem | Result |
| --- | --- |
| `commissioned_established_iff` | The ground holds exactly for a separately usable work allocated to the author expressly or by default as contractor. Default requires no contract or no clear allocation and no conflicting named holder. |
| `commissioned_known` | With a known sole holder, separate usability controls if the author holds the right. Another holder defeats this ground. Ownership of the whole is unchanged. |
| `commissioned_pending` | When title remains unresolved, including for missing or inconsistent records, inability to use it separately still defeats this ground. Otherwise the result stays open. Ownership of the whole is unchanged. |
| `independent_agreements` | Fix unknown terms for the whole, a separately usable component and an author who is the contractor. Default ownership supports separate exercise, unknown commission terms leave it pending and clear allocation to someone else defeats this ground. |
