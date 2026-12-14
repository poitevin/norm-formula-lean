import NormFormula.Analytic.Separability
import NormFormula.Analytic.XUniformConvex
import NormFormula.ModelTheory.XStability

/-!
# Quantitative geometry of X
-/

namespace NormFormula.X

noncomputable section

/-- The unconditional separability and quantitative geometric conclusions
for the concrete space `X`. -/
theorem verified_geometric_conclusions :
    TopologicalSpace.IsSeparable (Set.univ : Set XSpace) ∧
      (∀ x y : XSpace, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤
          1 - (1 / 12 : ℝ) * ‖x - y‖ ^ 2) ∧
      (∀ x : XSpace, ‖toHilbert x‖ ≤ ‖x‖) ∧
      (∀ z : XHilbertSpace,
        ‖ofHilbert z‖ ≤ Real.sqrt 3 * ‖z‖) := by
  exact ⟨TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
    fun _ _ hx hy ↦ norm_midpoint_sq_le hx hy,
    norm_toHilbert_le, norm_ofHilbert_le⟩

end

end NormFormula.X
