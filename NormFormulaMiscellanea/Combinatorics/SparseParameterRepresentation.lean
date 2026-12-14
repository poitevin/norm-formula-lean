import NormFormula.Combinatorics.SparseParameterRepresentation
import NormFormulaMiscellanea.Combinatorics.PolynomialSparseTrace

/-!
# The sparse trace cover from hyperplane arrangements
-/

namespace NormFormula.HalfGraph

@[simp]
theorem sparsePairLabelCount_eq (A B : Finset ℕ) :
    sparsePairLabelCount A B = A.card + B.card := by
  simp [sparsePairLabelCount, SparsePairCoordinate]

/-- Every pair of finitely supported sequences has a labelled sparse
representation whose label count is the sum of the two support sizes. -/
theorem exists_labelled_sparse_parameter_representation
    (u v : RealL2) (A B : Finset ℕ)
    (hU : ∀ n, n ∉ A → u n = 0)
    (hV : ∀ n, n ∉ B → v n = 0) :
    ∃ (ℓ : ℕ) (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ)
        (t : Fin ℓ → ℝ),
      ℓ = A.card + B.card ∧
      (∀ row n, (labelledCoordinateForm row copy index .first n).eval t =
        row n + u n) ∧
      (∀ row n, (labelledCoordinateForm row copy index .second n).eval t =
        row n + v n) := by
  refine ⟨sparsePairLabelCount A B, sparsePairCopy A B, sparsePairIndex A B,
    sparsePairAmplitude u v A B, sparsePairLabelCount_eq A B, ?_, ?_⟩
  · intro row n
    exact labelledCoordinateForm_eval_sparsePair_first row u v A B hU n
  · intro row n
    exact labelledCoordinateForm_eval_sparsePair_second row u v A B hV n

/-- An unlabelled parameter supported on at most `k` coordinates produces a
trace in the global finite sparse trace collection. -/
theorem sparseQParameterThresholdTrace_mem_sparseParameterThresholdTraces
    {ρ : Type*} [Fintype ρ] {m k : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m)
    (hrowU : ∀ r n, n ∉ firstSupport r → rowU r n = 0)
    (hrowV : ∀ r n, n ∉ secondSupport r → rowV r n = 0)
    (u v : RealL2) (A B : Finset ℕ)
    (hU : ∀ n, n ∉ A → u n = 0)
    (hV : ∀ n, n ∉ B → v n = 0)
    (hcard : A.card + B.card ≤ k) :
    sparseQParameterThresholdTrace rowU rowV threshold u v ∈
      sparseParameterThresholdTraces m k
        rowU rowV firstSupport secondSupport threshold := by
  classical
  let ℓ := sparsePairLabelCount A B
  let copy := sparsePairCopy A B
  let index := sparsePairIndex A B
  let t := sparsePairAmplitude u v A B
  have hℓ : ℓ ≤ k := by
    simpa [ℓ] using hcard
  have hmem := fixedTypeSymbolicThresholdTrace_mem_sparseParameterThresholdTraces
    rowU rowV firstSupport secondSupport threshold copy index t hℓ
    hsupport hrowU hrowV
  have htrace : fixedTypeSymbolicThresholdTrace
      rowU rowV firstSupport secondSupport copy index threshold t =
      sparseQParameterThresholdTrace rowU rowV threshold u v := by
    ext r
    rw [mem_fixedTypeSymbolicThresholdTrace_iff_qSeminorm
      rowU rowV firstSupport secondSupport copy index threshold t r
      (rowU r + u) (rowV r + v) (hrowU r) (hrowV r)]
    · simp [sparseQParameterThresholdTrace]
    · intro n
      simpa [copy, index, t] using
        (labelledCoordinateForm_eval_sparsePair_first
          (fun i ↦ rowU r i) u v A B hU n).symm
    · intro n
      simpa [copy, index, t] using
        (labelledCoordinateForm_eval_sparsePair_second
          (fun i ↦ rowV r i) u v A B hV n).symm
  rw [← htrace]
  exact hmem

/-- Coverage theorem stated directly using the unlabelled function supports
of the sparse parameter. -/
theorem sparseQParameterThresholdTrace_mem_of_support_ncard_le
    {ρ : Type*} [Fintype ρ] {m k : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m)
    (hrowU : ∀ r n, n ∉ firstSupport r → rowU r n = 0)
    (hrowV : ∀ r n, n ∉ secondSupport r → rowV r n = 0)
    (u v : RealL2)
    (hUfinite : (Function.support fun n ↦ u n).Finite)
    (hVfinite : (Function.support fun n ↦ v n).Finite)
    (hcard : (Function.support fun n ↦ u n).ncard +
      (Function.support fun n ↦ v n).ncard ≤ k) :
    sparseQParameterThresholdTrace rowU rowV threshold u v ∈
      sparseParameterThresholdTraces m k
        rowU rowV firstSupport secondSupport threshold := by
  let A := hUfinite.toFinset
  let B := hVfinite.toFinset
  apply sparseQParameterThresholdTrace_mem_sparseParameterThresholdTraces
    rowU rowV firstSupport secondSupport threshold
    hsupport hrowU hrowV u v A B
  · exact eq_zero_outside_support_toFinset u hUfinite
  · exact eq_zero_outside_support_toFinset v hVfinite
  · dsimp [A, B]
    rw [← Set.ncard_eq_toFinset_card _ hUfinite,
      ← Set.ncard_eq_toFinset_card _ hVfinite]
    exact hcard

/-- Supplementary vector-valued sparse trace theorem: one finite trace collection
of degree `2k` covers every parameter whose two function supports have total
cardinality at most `k`. -/
theorem exists_polynomial_sparse_q_trace_cover
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] (m k : ℕ)
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m)
    (hrowU : ∀ r n, n ∉ firstSupport r → rowU r n = 0)
    (hrowV : ∀ r n, n ∉ secondSupport r → rowV r n = 0) :
    ∃ traces : Finset (Finset ρ),
      traces.card ≤ sparseTracePolynomialConstant m k *
          (Fintype.card ρ + 1) ^ (2 * k) ∧
        ∀ (u v : RealL2),
          (Function.support fun n ↦ u n).Finite →
          (Function.support fun n ↦ v n).Finite →
          (Function.support fun n ↦ u n).ncard +
              (Function.support fun n ↦ v n).ncard ≤ k →
          sparseQParameterThresholdTrace rowU rowV threshold u v ∈ traces := by
  refine ⟨sparseParameterThresholdTraces m k
    rowU rowV firstSupport secondSupport threshold, ?_, ?_⟩
  · exact card_sparseParameterThresholdTraces_le_polynomial
      m k rowU rowV firstSupport secondSupport threshold hsupport
  · intro u v hUfinite hVfinite hcard
    exact sparseQParameterThresholdTrace_mem_of_support_ncard_le
      rowU rowV firstSupport secondSupport threshold
      hsupport hrowU hrowV u v hUfinite hVfinite hcard

end NormFormula.HalfGraph
