# Third-party notices

## Sidon formalization

[Mark Lewko, The Sidon decomposition problem](https://github.com/mrklwk/sidon-decomposition/tree/da9acc7e8752b9d75def28d6ed71bece592f771b/Sidon)
Repository `mrklwk/sidon-decomposition`, commit `da9acc7e8752b9d75def28d6ed71bece592f771b`. The 40 Lean sources under [Sidon/](Sidon/) are distributed under Apache-2.0. The upstream [license text](Sidon/LICENSE) is preserved verbatim.

The formalization provides the implication from proportional dissociation to Sidonicity through a partition into dissociated sets and a finite union estimate. It also supplies the subset-sum bound. [SidonBridge.lean](Dichotomy/SidonBridge.lean) transfers the results to the circle.

Seven files carry compatibility changes from Lean 4.35.0-rc2 to 4.37.0. Each file has an adaptation notice.

- [Compression.lean](Sidon/Compression.lean) updates the strong induction case name.
- [Density.lean](Sidon/Density.lean), [Growth.lean](Sidon/Growth.lean), [Haar.lean](Sidon/Haar.lean), [Ordered.lean](Sidon/Ordered.lean), [Process.lean](Sidon/Process.lean) and [Sumset.lean](Sidon/Sumset.lean) update library names or tactic syntax.

The remaining 33 Lean files retain the upstream text.

## Formal Conjectures

Copyright 2026 The Formal Conjectures Authors. Licensed under [Apache-2.0](Sidon/LICENSE).

[verification/compare-statement.sh](verification/compare-statement.sh) incorporates the definitions `fourierAlgebra`, `IsSidon`, `Operates` and `IsSetOfAnalyticity` and the first theorem type from Google DeepMind's [FormalConjectures/GreensOpenProblems/96.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/96.lean). The SHA-256 of the complete reference file used for the comparison is `be2634faaa2ac7f6b5a012a69ed3a583f893ab2a09d0be14b1fa258864b89fe1`.

The adaptation imports `Audit`, uses a separate namespace, omits catalog metadata and supplies the proof directly. The four definition bodies are unchanged. A deprecation warning is disabled locally for the original unqualified spelling of `fourierCoeff`. The comparison script retains its attribution and change notice.
