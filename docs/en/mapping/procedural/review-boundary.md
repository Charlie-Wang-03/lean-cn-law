# Administrative litigation: repeated treatment, supervision and actual impact

Module `CnLaw.Semantics.Procedural.AdministrativeLitigation.ReviewBoundary`, namespace `CnLaw.Semantics.AdministrativeLitigation.ReviewBoundary`.

Article 1(2), items 3, 4, 5, 6, 8 and 10 of the interpretation yield separate exclusion signals. The nature of an act is externally determined, not inferred from its title. The second sentence of opinion article 10 checks the suit, type of act, and whether rights or obligations were set. Article 12 yields separate signals for its filing condition and for possible advice about suing over the lower authority's act when a non-filing ruling has been made. Repeated litigation under the first sentence of article 10 is outside this model.

`boundary_spec` gives universally quantified equations for all nine fields; examples check pending impact, repeated treatment, supervision, and advice. Three-valued operations preserve uncertainty while a known false conjunct can decide a conjunction. Signals can coexist; they do not resolve the relationship between the instruments or establish that every filing requirement is met. Facts and other requirements are externally assessed.

The interpretation uses the repository's existing pending identity; the opinion has a provisional pending identity. Text, current effect, and interaction require formal review. The primary quotation is the introductory clause of article 1(2); the six items are separately bound as related sources at `2.3`, `2.4`, `2.5`, `2.6`, `2.8`, and `2.10`. See the [interpretation, article 1](https://www.court.gov.cn/fabu/xiangqing/80342.html) and the [opinion, articles 10 and 12](https://www.court.gov.cn/fabu/xiangqing/59772.html).

`impact_independent_of_rights` establishes the article 12 filing-condition signal when suit, hierarchical supervision, and actual impact are established even if rights or obligations were not set. `no_suit_no_opinion12` checks the negative branch without a suit. `interpretation_item_bindings` fixes the six paths and quotations, but does not replace external source verification.

[Interpretation No. 3 of 2026, article 8 and the release explanation](https://www.court.gov.cn/zixun/xiangqing/498801.html) address correction requests after the filing deadline and exceptions under special provisions, and distinguish repeated treatment from reopening administrative proceedings. These conditions are outside this model and require separate assessment.

`supporting_source_bindings` fixes the instrument identity, edition key, article, paragraph path, and quotation for each of the eight supporting sources. `source_identity` fixes the primary source and quotation. These equations check the bindings; they do not establish external authenticity or current legal force.
