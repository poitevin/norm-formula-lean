import NormFormula.Analytic.Separability
import NormFormula.Analytic.XYUniformConvex
import NormFormula.ContinuousLogic.XYLocalTypeNIP
import NormFormula.Examples.XYInstability

/-!
# Quantitative geometry of the direct sum
-/

namespace NormFormula.XY

noncomputable section

/-- The unconditional separability and quantitative geometric conclusions
for the concrete direct sum. -/
theorem verified_geometric_conclusions :
    TopologicalSpace.IsSeparable (Set.univ : Set XYSpace) ∧
      (∀ x y : XYSpace, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤
          1 - (1 / 12 : ℝ) * ‖x - y‖ ^ 2) ∧
      (∀ z : XYSpace, ‖toHilbert z‖ ≤ ‖z‖) ∧
      (∀ z : XYHilbertSpace,
        ‖ofHilbert z‖ ≤ Real.sqrt 3 * ‖z‖) := by
  exact ⟨TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
    fun _ _ hx hy ↦ norm_midpoint_sq_le hx hy,
    norm_toHilbert_le, norm_ofHilbert_le⟩

end

end NormFormula.XY
