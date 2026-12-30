# State compensation for mental harm: recognition and remedies

Module `CnLaw.Semantics.Constitutional.StateCompensation.MentalHarmRecognition`, namespace `CnLaw.Semantics.StateCompensationMentalHarm`.

The source is the [Supreme People's Court interpretation on determining liability for mental harm in state compensation cases](https://www.court.gov.cn/fabu/xiangqing/292671.html), Fa Shi [2021] No. 3, announced 24 March and effective 1 April 2021. The pending identity `state_compensation_mental_harm_interp` identifies the interpretation, not the State Compensation Law. This model uses the original edition; later amendments and temporal application require separate verification.

- `art3` models grounds for possible recognition and its exceptions; unknown facts are not negative findings. Actual recognition remains external.
- `ordinary` models the four enumerated grounds in Article 7(1), not a final finding. Missing all enumerated grounds does not rule out other serious consequences. The model compares externally determined complete calendar months against six months; diagnostic assessment is external.
- `special` presents both candidate readings of whether the link requirement in Article 7(2) applies only to the final branch or to all branches. Both require independent legal review; termination of prosecution does not establish acquittal. Ten years is compared as 120 complete calendar months.
- `remedies` separates non-monetary liability, the monetary baseline subject to Article 11 discretion, and the selected remedies and proportionality. Either or both non-monetary remedies may be selected; selection and proportionality are externally assessed.
- `faultAdjustment` describes grounds for discretionary adjustment under Article 11, not a determination that payment is reduced or denied.

`ordinary_established` and `remedies_established` characterize established outputs; the `*_spec` theorems expand each rule over all inputs. Unknown facts use a three-valued status. Formal registration and provision-level projections for the interpretation are not provided; the existing Article 8 amount model is outside this module. Independent legal review, duplicate checking, registration and full repository checks remain necessary.

The start and end dates, any aggregation of custody periods, and month-end counting convention require external assessment; the model does not compute months from dates. A missing month count leaves the threshold undetermined.

| Provision | Property | Theorems |
| --- | --- | --- |
| Article 3 | Universal expansion of grounds and exceptions. | `art3_spec` |
| Article 7(1) | Universal expansion and established conditions. | `ordinary_spec`, `ordinary_established` |
| Article 7(2) | Universal expansion of both candidate readings. | `special_spec` |
| Article 4 | Universal expansion and established conditions of the three outputs. | `remedies_spec`, `remedies_established` |
| Article 11 | Universal expansion of the grounds for discretionary adjustment. | `adjustment_spec` |
