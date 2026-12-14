import NormFormula.Analytic.XWeakCompactness
import NormFormulaMiscellanea.Analytic.CompactnessBoundary

/-!
# A weak-compactness proof of the double-limit identity on X
-/

namespace NormFormula.X

noncomputable section

open Filter
open TopologicalSpace
open scoped Topology

/-- The two iterated norm limits for bounded sequences in `XSpace` agree,
with no remaining functional-analytic hypothesis. -/
theorem iterated_norm_limits_eq
    {xSeq ySeq : ℕ → XSpace} {Cx Cy firstLimit secondLimit : ℝ}
    (hxBounded : ∀ m, ‖xSeq m‖ ≤ Cx)
    (hyBounded : ∀ n, ‖ySeq n‖ ≤ Cy)
    (hFirst : HasSuccessiveLimit (fun m n ↦ ‖xSeq m + ySeq n‖) firstLimit)
    (hSecond : HasSuccessiveLimit (fun n m ↦ ‖xSeq m + ySeq n‖) secondLimit) :
    firstLimit = secondLimit :=
  iterated_norm_limits_eq_of_weakSequentialCompactness
    weakSequentialCompactnessOnBounded hxBounded hyBounded hFirst hSecond

end

end NormFormula.X
