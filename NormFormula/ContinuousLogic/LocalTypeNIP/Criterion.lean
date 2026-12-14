import NormFormula.ContinuousLogic.LocalTypeNIP.BFT

/-!
# The local-type NIP criterion

This is a supporting layer of `LocalTypeNIP`. The original public module
imports the complete development.
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w

namespace MultiFormula

attribute [local instance] MultiStructure.rowPseudoMetricSpace
  MultiStructure.rowNonempty

/-- Every row sequence has a subsequence whose evaluation functions converge
pointwise on the concrete local parameter type space. -/
def HasPointwiseConvergentSubsequenceOnLocalType {Symbol : Type w}
    (M : MultiStructure.{u, v, w} Symbol)
    (φ : MultiFormula Symbol 1 1) : Prop :=
  ∀ rows : ℕ → M.Row,
    HasPointwiseConvergentSubsequence
      (localTypeEvaluationSequence (φ := φ) rows)

/-- The local evaluation sequence consists of continuous functions. -/
theorem continuous_localTypeEvaluationSequence
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} (rows : ℕ → M.Row) :
    ∀ n, Continuous (localTypeEvaluationSequence (φ := φ) rows n) := by
  intro n
  exact continuous_localTypeValue (rows n)

/-- Every local evaluation lies in the bounded truth-value interval. -/
theorem localTypeEvaluationSequence_mem_Icc
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} (rows : ℕ → M.Row) :
    ∀ n type,
      localTypeEvaluationSequence (φ := φ) rows n type ∈
        Set.Icc (0 : ℝ) 1 := by
  intro n type
  exact (type.1 (rows n)).2

/-- NIP excludes not only an independent evaluation sequence, but an
independent subsequence of every row-indexed evaluation sequence. The latter
is itself the evaluation sequence of the corresponding subsequence of rows. -/
theorem IsNIPOnStructure.no_independentSubsequence_localTypeEvaluationSequence
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1}
    (hNIP : IsNIPOnStructure M φ) (rows : ℕ → M.Row) :
    ¬ HasIndependentSubsequence
      (localTypeEvaluationSequence (φ := φ) rows) := by
  intro hindependentSubsequence
  obtain ⟨subsequence, _hsubsequence, hindependent⟩ :=
    hindependentSubsequence
  have hNoIndependent :=
    isNIPOnStructure_iff_no_independent_localTypeEvaluationSequence.mp hNIP
  apply hNoIndependent (rows ∘ subsequence)
  simpa [localTypeEvaluationSequence, Function.comp_def] using hindependent

/-- A fixed-gap IP witness supplies, along every row subsequence, a local type
whose values alternate across the original gap. In particular, that
subsequence cannot converge pointwise on the local type space. -/
theorem HasInfiniteIPWitness.no_pointwiseConvergentSubsequence_localType
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} {low high : ℝ}
    (hgap : low < high) (hIP : HasInfiniteIPWitness M φ low high)
    (subsequence : ℕ → ℕ) (hsubsequence : StrictMono subsequence) :
    ¬ ∀ type : LocalParameterType M φ, ∃ limit : ℝ,
        Tendsto
          (fun n ↦ localTypeValue (Classical.choose hIP (subsequence n)) type)
          atTop (𝓝 limit) := by
  classical
  let rows : ℕ → M.Row := Classical.choose hIP
  have hrows := Classical.choose_spec hIP
  have hindependent : HasIndependentSequence
      (localTypeEvaluationSequence (φ := φ) rows) := by
    refine ⟨low, high, hgap, ?_⟩
    intro E F hdisjoint
    obtain ⟨parameter, hlow, hhigh⟩ := hrows E F hdisjoint
    refine ⟨homeParameterType M φ parameter, ?_, ?_⟩
    · intro i hi
      change φ.binaryValue M (rows i) parameter ≤ low
      exact hlow i hi
    · intro i hi
      change high ≤ φ.binaryValue M (rows i) parameter
      exact hhigh i hi
  simpa [rows, localTypeEvaluationSequence] using
    hindependent.no_pointwiseConvergence_along
      (continuous_localTypeEvaluationSequence rows)
      subsequence hsubsequence

/-- The pointwise-subsequence property on the concrete local type space
implies NIP on the distinguished structure. This is the elementary direction
of the model-theoretic BFT equivalence. -/
theorem isNIPOnStructure_of_pointwiseConvergentSubsequenceOnLocalType
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1}
    (hpointwise : HasPointwiseConvergentSubsequenceOnLocalType M φ) :
    IsNIPOnStructure M φ := by
  rintro ⟨low, high, hgap, hIP⟩
  obtain ⟨subsequence, hsubsequence, hconverges⟩ :=
    hpointwise (Classical.choose hIP)
  exact hIP.no_pointwiseConvergentSubsequence_localType
    hgap subsequence hsubsequence hconverges

/-- The abstract BFT dichotomy supplies the NIP-to-subsequence
direction on the concrete local type space. All formula-specific hypotheses
are discharged by continuity and `[0,1]`-boundedness of coordinate
evaluation. -/
theorem hasPointwiseConvergentSubsequenceOnLocalType_of_bftPointwiseDichotomy
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1}
    (hBFT : BFTPointwiseDichotomy (LocalParameterType M φ))
    (hNIP : IsNIPOnStructure M φ) :
    HasPointwiseConvergentSubsequenceOnLocalType M φ := by
  intro rows
  rcases hBFT (localTypeEvaluationSequence (φ := φ) rows)
      (continuous_localTypeEvaluationSequence rows)
      (localTypeEvaluationSequence_mem_Icc rows) with
    hconverges | hindependent
  · exact hconverges
  · exact
      (hNIP.no_independentSubsequence_localTypeEvaluationSequence
        rows hindependent).elim

/-- Subject only to the abstract BFT dichotomy, the concrete local type space
gives the full model-theoretic pointwise-subsequence characterization. -/
theorem isNIPOnStructure_iff_pointwiseConvergentSubsequenceOnLocalType_of_bft
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1}
    (hBFT : BFTPointwiseDichotomy (LocalParameterType M φ)) :
    IsNIPOnStructure M φ ↔
      HasPointwiseConvergentSubsequenceOnLocalType M φ :=
  ⟨hasPointwiseConvergentSubsequenceOnLocalType_of_bftPointwiseDichotomy
      hBFT,
    isNIPOnStructure_of_pointwiseConvergentSubsequenceOnLocalType⟩

/-- The local-type sequential criterion with no additional modulus or
separability hypothesis. The general pointwise dichotomy supplies the BFT
input, and local types are the compact closure of home profiles. -/
theorem isNIPOnStructure_iff_pointwiseConvergentSubsequenceOnLocalType_general
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} :
    IsNIPOnStructure M φ ↔
      HasPointwiseConvergentSubsequenceOnLocalType M φ :=
  isNIPOnStructure_iff_pointwiseConvergentSubsequenceOnLocalType_of_bft
    (bftPointwiseDichotomy _)

/-- For separable row sorts with a common Lipschitz modulus, the local type
space is compact metrizable. This compatibility wrapper accepts the general
compact-metrizable BFT theorem explicitly; the next wrapper supplies it
internally. -/
theorem hasPointwiseConvergentSubsequenceOnLocalType_of_compactMetrizableBFT
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} {K : NNReal}
    [SeparableSpace M.Row]
    (hLipschitz : ParameterProfilesLipschitzWith M φ K)
    (hBFT : CompactMetrizableBFT.{u})
    (hNIP : IsNIPOnStructure M φ) :
    HasPointwiseConvergentSubsequenceOnLocalType M φ := by
  letI : MetrizableSpace (LocalParameterType M φ) :=
    localParameterTypeMetrizableSpace M φ K hLipschitz
  exact
    hasPointwiseConvergentSubsequenceOnLocalType_of_bftPointwiseDichotomy
      (hBFT (LocalParameterType M φ)) hNIP

/-- On a separable row sort with the common Lipschitz bound, structure-level
NIP unconditionally yields pointwise sequential compactness on the local type
space. The compact-metrizable BFT theorem is now supplied internally. -/
theorem hasPointwiseConvergentSubsequenceOnLocalType_of_isNIPOnStructure
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} {K : NNReal}
    [SeparableSpace M.Row]
    (hLipschitz : ParameterProfilesLipschitzWith M φ K)
    (hNIP : IsNIPOnStructure M φ) :
    HasPointwiseConvergentSubsequenceOnLocalType M φ :=
  hasPointwiseConvergentSubsequenceOnLocalType_of_compactMetrizableBFT
    hLipschitz compactMetrizableBFT hNIP

/-- The unconditional local-type BFT characterization for separable row
sorts with a common Lipschitz modulus. -/
theorem isNIPOnStructure_iff_pointwiseConvergentSubsequenceOnLocalType
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} {K : NNReal}
    [SeparableSpace M.Row]
    (hLipschitz : ParameterProfilesLipschitzWith M φ K) :
    IsNIPOnStructure M φ ↔
      HasPointwiseConvergentSubsequenceOnLocalType M φ :=
  ⟨hasPointwiseConvergentSubsequenceOnLocalType_of_isNIPOnStructure
      hLipschitz,
    isNIPOnStructure_of_pointwiseConvergentSubsequenceOnLocalType⟩

/-- Complete-theory NIP implies NIP on the distinguished structure. -/
theorem IsNIPInCompleteTheory.isNIPOnStructure
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1}
    (hNIP : IsNIPInCompleteTheory M φ) :
    IsNIPOnStructure M φ := by
  rintro ⟨low, high, hgap, hIP⟩
  apply hNIP
  exact ⟨M, MultiSameCompleteTheory.refl M, low, high, hgap, hIP⟩

/-- Complete-theory NIP therefore supplies the unconditional local-type
pointwise-subsequence property under the separable Lipschitz hypotheses. -/
theorem IsNIPInCompleteTheory.hasPointwiseConvergentSubsequenceOnLocalType
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} {K : NNReal}
    [SeparableSpace M.Row]
    (hNIP : IsNIPInCompleteTheory M φ)
    (hLipschitz : ParameterProfilesLipschitzWith M φ K) :
    HasPointwiseConvergentSubsequenceOnLocalType M φ :=
  hasPointwiseConvergentSubsequenceOnLocalType_of_isNIPOnStructure
    hLipschitz hNIP.isNIPOnStructure

end MultiFormula

end

end NormFormula.ContinuousLogic
