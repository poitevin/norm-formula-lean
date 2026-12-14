import NormFormula.Combinatorics.QFatShattering

/-!
# Direct quantitative fat-shattering estimate for truncated translations
-/

namespace NormFormula.HalfGraph

/-- The truncated evaluation used to encode a bounded translate by a sparse
threshold trace. -/
noncomputable def truncatedQTranslationValue {ρ : Type*}
    (rows : ρ → HilbertSpace) (η : ℝ) : ρ → HilbertSpace → ℝ :=
  fun r y ↦ qSeminorm (truncate (rows r) η + y)

/-- Generic and sparse-vector formulations of the truncated threshold trace
agree exactly. -/
theorem thresholdTrace_truncatedQTranslationValue_eq_sparse
    {ρ : Type*} [Fintype ρ] (rows : ρ → HilbertSpace) (η : ℝ)
    (threshold : ρ → ℝ) (y : HilbertSpace) :
    NormFormula.thresholdTrace (truncatedQTranslationValue rows η)
        threshold (truncate y η) =
      sparseQParameterThresholdTrace
        (fun r ↦ (truncate (rows r) η).fst)
        (fun r ↦ (truncate (rows r) η).snd)
        threshold (truncate y η).fst (truncate y η).snd := by
  classical
  ext r
  simp only [NormFormula.thresholdTrace, sparseQParameterThresholdTrace,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Quantitative contradiction at a fixed truncation scale: fat-shattering
forces the exponential number of subsets below the sparse polynomial trace
bound. -/
theorem two_pow_le_sparseTracePolynomial_of_q_fat_shattered
    {ρ : Type*} [Fintype ρ] [Nonempty ρ]
    (rows : ρ → HilbertSpace) {R_x R_y ε η : ℝ}
    (hrows : ∀ r, ‖rows r‖ ≤ R_x)
    (hη : 0 < η) (hmargin : 4 * η < ε)
    (hfat : NormFormula.IsFatShattered (qTranslationValue rows R_y) ε) :
    2 ^ Fintype.card ρ ≤
      elementarySparseTraceConstant ⌊R_x ^ 2 / η ^ 2⌋₊
          ⌊R_y ^ 2 / η ^ 2⌋₊ *
        (Fintype.card ρ + 1) ^ (elementarySparseTraceDegree ⌊R_y ^ 2 / η ^ 2⌋₊) := by
  classical
  let m := ⌊R_x ^ 2 / η ^ 2⌋₊
  let k := ⌊R_y ^ 2 / η ^ 2⌋₊
  let rowU : ρ → RealL2 := fun r ↦ (truncate (rows r) η).fst
  let rowV : ρ → RealL2 := fun r ↦ (truncate (rows r) η).snd
  have hUfinite : ∀ r, (Function.support fun n ↦ rowU r n).Finite := by
    intro r
    simpa [rowU] using support_truncate_fst_finite (rows r) hη
  have hVfinite : ∀ r, (Function.support fun n ↦ rowV r n).Finite := by
    intro r
    simpa [rowV] using support_truncate_snd_finite (rows r) hη
  let firstSupport : ρ → Finset ℕ := fun r ↦ (hUfinite r).toFinset
  let secondSupport : ρ → Finset ℕ := fun r ↦ (hVfinite r).toFinset
  have hsupport : ∀ r,
      (firstSupport r).card + (secondSupport r).card ≤ m := by
    intro r
    dsimp [firstSupport, secondSupport]
    rw [← Set.ncard_eq_toFinset_card _ (hUfinite r),
      ← Set.ncard_eq_toFinset_card _ (hVfinite r)]
    simpa [m, rowU, rowV] using
      truncate_support_count_le_floor (rows r) (hrows r) hη
  have hrowU : ∀ r n, n ∉ firstSupport r → rowU r n = 0 := by
    intro r
    exact eq_zero_outside_support_toFinset (rowU r) (hUfinite r)
  have hrowV : ∀ r n, n ∉ secondSupport r → rowV r n = 0 := by
    intro r
    exact eq_zero_outside_support_toFinset (rowV r) (hVfinite r)
  obtain ⟨threshold, hthreshold⟩ := hfat
  obtain ⟨traces, htracesCard, htraces⟩ :=
    exists_elementary_sparse_q_trace_cover m k rowU rowV
      firstSupport secondSupport threshold hsupport hrowU hrowV
  have hlarge : 2 ^ Fintype.card ρ ≤ traces.card := by
    apply NormFormula.two_pow_card_le_trace_cover_of_fat_witness hthreshold
        (approxValue := truncatedQTranslationValue rows η)
        (approx := fun y ↦ truncate y.1 η)
    · intro r y
      have herror := abs_qSeminorm_add_sub_truncate_le (rows r) y.1 hη
      dsimp [qTranslationValue, truncatedQTranslationValue]
      exact herror.trans_lt hmargin
    · intro y
      rw [thresholdTrace_truncatedQTranslationValue_eq_sparse]
      apply htraces
      · exact support_truncate_fst_finite y.1 hη
      · exact support_truncate_snd_finite y.1 hη
      · simpa [k] using truncate_support_count_le_floor y.1 y.2 hη
  exact hlarge.trans (by simpa [m, k] using htracesCard)

end NormFormula.HalfGraph
