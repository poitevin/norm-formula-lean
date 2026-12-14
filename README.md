# The norm formula in a Banach space and in its complete theory

Lean 4 formalization of Pedro Poitevin's paper. This version corresponds to
the revision published on arXiv on 16 November 2026. [arXiv:2611.15930v2](https://arxiv.org/abs/2611.15930v2)

## What Lean checks

| Result in the paper | Lean declaration |
| --- | --- |
| Theorem 1.1. The spaces `X`, `Y`, and the separable elementary extension `W` | [`PaperClaims.main_theorem`](NormFormula/ModelTheory/PositivePaperClaims.lean) |
| Lemma 4.3 and Theorem 4.4. The sparse threshold count and fat-shattering bound for `q` | [`HalfGraph.exists_elementary_sparse_q_trace_cover`](NormFormula/Combinatorics/ElementarySparseTrace.lean), [`HalfGraph.exists_qTranslation_fatShattering_bound`](NormFormula/Combinatorics/QFatShattering.lean) |
| Corollary 4.8. Instability and complete-theory NIP of the norm formula for every positive coefficient in Bollobás's additive renorming | [`PaperClaims.additive_norm_conclusion`](NormFormula/ModelTheory/AdditionalPaperClaims.lean) |
| Corollary 5.2. Local NIP, instability, and complete-theory IP for `X ⊕₂ Y` | [`PaperClaims.xy_positive_unstable_ballNIP_and_fullBanachBallTheoryIP`](NormFormula/ModelTheory/PositivePaperClaims.lean) |
| Table 1. Distortion at most `√3` to standard real `ℓ₂` for all five examples | [Quantitative isomorphisms](NormFormula/ModelTheory/L2Isomorphisms.lean) |

The correspondence ledger gives the declarations for the remaining results,
including the geometry of `W` and IP in every free ultrapower of `X ⊕₂ Y`.
It records the scope of the general continuous-logic lemmas and the concrete
conclusions in the standard rational Banach-ball language.
[Paper claim correspondence](PAPER_CLAIM_CORRESPONDENCE.md)

## Entry points and reading route

Use `import NormFormula` for the paper. The default Lake target builds
the proof of the main results and examples through `AdditionalPaperClaims`,
and the quantitative geometry through `L2Isomorphisms`. Follow the relevant
route below for individual ingredients.

| Topic | Reading order |
| --- | --- |
| Concrete spaces and geometry | [Half-graph seminorm](NormFormula/Analytic/HalfGraphSeminorm.lean) → [augmented norm](NormFormula/Analytic/AugmentedNorm.lean) → [X](NormFormula/Analytic/XSpace.lean), [Y](NormFormula/Analytic/YSpace.lean), and [their sum](NormFormula/Analytic/XYSpace.lean) → [quantitative ℓ₂ isomorphisms](NormFormula/ModelTheory/L2Isomorphisms.lean) |
| Elementary sparse count and fat shattering | [Finite q-forms](NormFormula/Combinatorics/ElementaryQForms.lean) → [threshold traces](NormFormula/Combinatorics/ElementaryThresholdTrace.lean) → [sparse traces](NormFormula/Combinatorics/ElementarySparseTrace.lean) → [fat-shattering bound](NormFormula/Combinatorics/QFatShattering.lean) |
| Local NIP and complete-theory NIP | [Local type spaces](NormFormula/ContinuousLogic/LocalTypeSpace.lean) → [local-type criterion](NormFormula/ContinuousLogic/LocalTypeNIP.lean) → [Hilbert predicate transfer](NormFormula/ContinuousLogic/HilbertPredicateTransfer.lean) → [Y's full-theory conclusion](NormFormula/ContinuousLogic/YFullBanachBallTheoryNIP.lean) |
| Stability and sums | [Hilbert stability](NormFormula/Analytic/HilbertStability.lean) → [ℓ₂-sum stability](NormFormula/Analytic/L2SumStability.lean) → [local NIP for sums](NormFormula/ContinuousLogic/L2SumLocalNIP.lean) → [positive paper claims](NormFormula/ModelTheory/PositivePaperClaims.lean) |
| Typed Banach-ball language | [Ball systems](NormFormula/ContinuousLogic/BanachBallSystem.lean) → [terms](NormFormula/ContinuousLogic/BanachBallTerm.lean) → [formulas](NormFormula/ContinuousLogic/BanachBallFormula.lean) → [Łoś](NormFormula/ContinuousLogic/BanachBallFormulaLos.lean) → [compactness](NormFormula/ContinuousLogic/BanachBallCompactness.lean) |
| The separable elementary model W | [Expanded X language](NormFormula/ContinuousLogic/XHilbertBallExpansion.lean) → [coherence](NormFormula/ContinuousLogic/XHilbertBallCoherence.lean) → [directed union and completion](NormFormula/ContinuousLogic/XHilbertBallDirectedUnion.lean) → [final model](NormFormula/ContinuousLogic/XHilbertBallFinalModel.lean) |
| IP in ultrapowers | [Finite patterns](NormFormula/Combinatorics/FiniteIPPattern.lean) → [Banach ultrapowers](NormFormula/Analytic/BanachUltrapower.lean) → [ultrapower IP](NormFormula/ModelTheory/UltrapowerIP.lean) → [remaining paper claims](NormFormula/ModelTheory/AdditionalPaperClaims.lean) |

The three formerly largest files now serve as compatibility imports for
smaller topic modules:

| Public import | Internal reading route |
| --- | --- |
| [LocalTypeNIP](NormFormula/ContinuousLogic/LocalTypeNIP.lean) | Independence and threshold convergence → prefix decisions and rejected extensions → finite substems and [fusion](NormFormula/ContinuousLogic/LocalTypeNIP/Fusion.lean) → [BFT](NormFormula/ContinuousLogic/LocalTypeNIP/BFT.lean) → [NIP criterion](NormFormula/ContinuousLogic/LocalTypeNIP/Criterion.lean) |
| [XHilbertBallCoherence](NormFormula/ContinuousLogic/XHilbertBallCoherence.lean) | [Inclusions](NormFormula/ContinuousLogic/XHilbertBallCoherence/Inclusions.lean) → operation compatibility → additive laws → rational scalar laws → [metric compatibility](NormFormula/ContinuousLogic/XHilbertBallCoherence/MetricCompatibility.lean) |
| [XHilbertBallDirectedUnion](NormFormula/ContinuousLogic/XHilbertBallDirectedUnion.lean) | [Directed pseudometric and separation](NormFormula/ContinuousLogic/XHilbertBallDirectedUnion/Basic.lean) → operations → additive group → rational module → [completion](NormFormula/ContinuousLogic/XHilbertBallDirectedUnion/Completion.lean) → real scalars → [auxiliary Hilbert space](NormFormula/ContinuousLogic/XHilbertBallDirectedUnion/AuxiliaryHilbert.lean) → canonical ball maps |

Each compatibility file lists the full sequence of supporting modules.
The coherence laws first give zero-distance identities in pseudometric ball
sorts. Separation turns these into the equalities used to reconstruct the
rational module; completion and extension to real scalars then produce the
Banach space and its auxiliary Hilbert norm.

## Optional miscellanea

`import NormFormulaMiscellanea` includes the paper and the additional
results below. Their declaration names still start with `NormFormula`.
For a focused import of an additional result, use the corresponding module
under `NormFormulaMiscellanea`. For example, the arrangement proof is in
`NormFormulaMiscellanea.Combinatorics.SparseParameterRepresentation`.

| Paper argument | Additional material |
| --- | --- |
| Coordinate subsequences and asymptotic Pythagoras | [Double limits from weak sequential compactness](NormFormulaMiscellanea/Analytic/CompactnessBoundary.lean) |
| Elementary cuts in Section 4.2 | [Hyperplane face count](NormFormulaMiscellanea/Combinatorics/HyperplaneArrangement.lean), [degree-`2k` sparse cover](NormFormulaMiscellanea/Combinatorics/SparseParameterRepresentation.lean), [direct truncation estimate](NormFormulaMiscellanea/Combinatorics/QFatShattering.lean) |
| Hilbert stability and continuous connectives in Section 4.3 | [Quantitative Hilbert estimate](NormFormulaMiscellanea/ModelTheory/HilbertLocalNIP.lean), [packing and Euclidean closure](NormFormulaMiscellanea/ModelTheory/ConnectiveClosure.lean) |
| Mixed radii and the general sum theorem | [Equal-radius translation](NormFormulaMiscellanea/ContinuousLogic/BanachBallNormAddReduct.lean) and [joint local types](NormFormulaMiscellanea/ContinuousLogic/XYLocalTypeNIP.lean) |
| Typed Banach-ball construction of `W` | [Two-sorted construction](NormFormulaMiscellanea/ContinuousLogic/XSeparableNormAddIP.lean), [auxiliary sentences](NormFormulaMiscellanea/ContinuousLogic/XHilbertSentences.lean), [conditional Hilbertian presentation](NormFormulaMiscellanea/ModelTheory/XHilbertianIPModel.lean) |

The [earlier statements](NormFormulaMiscellanea/ModelTheory/PaperClaims.lean)
include the normalized-language results and `main_theorem_zeroBased`.
The paper's [final model](NormFormula/ContinuousLogic/XHilbertBallFinalModel.lean)
constructs the geometry of `W` directly.

The [organization benchmark](ORGANIZATION.md) records before/after module
coverage and import counts. Run `python3 scripts/organization_metrics.py`
to reproduce the current structural measurements.

## Reproduce the verification

With Elan, Git, Bash, and ripgrep installed, run these commands from the
repository root. The first downloads the Mathlib build cache to save time.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 bash scripts/verify_formalization.sh
lake env leanchecker --fresh NormFormula
```

`lean-toolchain` pins Lean 4.29.1, and `lake-manifest.json` records the exact
Mathlib and transitive dependency revisions. The verification script builds
the paper, checks for unfinished proof declarations and custom axioms,
and audits 60 declarations. Their transitive axiom dependencies are confined
to `propext`, `Classical.choice`, and `Quot.sound`. The proof dependency audit
also checks that the two renorming results use the paper's elementary
sparse-trace argument. The final command replays the declarations in a fresh
kernel environment. [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

The paper audit also rejects any transitive import of `NormFormulaMiscellanea`.
To build both libraries and audit the additional declarations as well, run
`bash scripts/verify_formalization.sh --with-miscellanea`.

## License

The Lean formalization is available under the
[Apache License, Version 2.0](LICENSE).
