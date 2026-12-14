import NormFormula.Combinatorics.SymbolicQList

/-!
# Row threshold traces realized by amplitude vectors
-/

namespace NormFormula.HalfGraph

/-- The threshold trace at an amplitude vector: the finite set of rows whose
list contains a form with absolute value at least the row threshold. -/
noncomputable def rowThresholdTrace {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (forms : ρ → Finset (AffineForm ℓ)) (threshold : ρ → ℝ)
    (t : Fin ℓ → ℝ) : Finset ρ := by
  classical
  exact Finset.univ.filter fun r ↦
    ∃ f : forms r, threshold r ≤ |f.1.eval t|

/-- The traces realized as the amplitude vector varies. -/
noncomputable def realizableRowThresholdTraces
    {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (forms : ρ → Finset (AffineForm ℓ)) (threshold : ρ → ℝ) :
    Finset (Finset ρ) := by
  classical
  exact Finset.univ.filter fun trace ↦ ∃ t, rowThresholdTrace forms threshold t = trace

@[simp]
theorem mem_realizableRowThresholdTraces
    {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (forms : ρ → Finset (AffineForm ℓ)) (threshold : ρ → ℝ)
    (trace : Finset ρ) :
    trace ∈ realizableRowThresholdTraces forms threshold ↔
      ∃ t, rowThresholdTrace forms threshold t = trace := by
  classical
  simp [realizableRowThresholdTraces]

end NormFormula.HalfGraph
