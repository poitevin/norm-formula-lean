import NormFormula.ModelTheory.YNormLocalNIP
import NormFormulaMiscellanea.ModelTheory.ConnectiveClosure
import NormFormulaMiscellanea.ModelTheory.YLocalNIP

/-!
# A quantitative proof of NIP for the norm on Y
-/

namespace NormFormula.HalfGraph.Y

/-- The Hilbert translation predicate is bounded on every pair of `Y`-balls. -/
theorem hilbertNormPredicateTranslate_boundedOnNormBalls :
    NormFormula.IsBoundedOnNormBalls hilbertNormPredicateTranslate := by
  intro R_x R_y
  refine ⟨|R_x| + |R_y|, ?_⟩
  intro x y hx hy
  have hx' : ‖x‖ ≤ |R_x| := hx.trans (le_abs_self R_x)
  have hy' : ‖y‖ ≤ |R_y| := hy.trans (le_abs_self R_y)
  rw [hilbertNormPredicateTranslate,
    abs_of_nonneg (hilbertNormPredicate_nonneg (x + y))]
  exact (hilbertNormPredicate_le_norm (x + y)).trans
    ((norm_add_le x y).trans (add_le_add hx' hy'))

/-- The `q` translation predicate is bounded on every pair of `Y`-balls. -/
theorem qPredicateTranslate_boundedOnNormBalls :
    NormFormula.IsBoundedOnNormBalls qPredicateTranslate := by
  intro R_x R_y
  refine ⟨|R_x| + |R_y|, ?_⟩
  intro x y hx hy
  have hx' : ‖x‖ ≤ |R_x| := hx.trans (le_abs_self R_x)
  have hy' : ‖y‖ ≤ |R_y| := hy.trans (le_abs_self R_y)
  rw [qPredicateTranslate, abs_of_nonneg (qPredicate_nonneg (x + y))]
  exact (qPredicate_le_norm (x + y)).trans
    ((norm_add_le x y).trans (add_le_add hx' hy'))

/-- Pointwise reduction of the norm translation predicate to the Euclidean
connective applied to the two named predicates. -/
theorem normPredicateTranslate_eq_connective (x y : Y) :
    normPredicateTranslate x y =
      NormFormula.euclideanConnective
        (hilbertNormPredicateTranslate x y) (qPredicateTranslate x y) := by
  exact norm_eq_sqrt_predicates (x + y)

/-- A supplied binary-connective closure theorem yields bounded local NIP for
the actual `Y`-norm translation predicate. -/
theorem normPredicateTranslate_isBoundedLocalNIP_of_connectiveClosure
    (hclosure : NormFormula.PreservesBoundedLocalNIP₂
      NormFormula.euclideanConnective) :
    NormFormula.IsBoundedLocalNIP normPredicateTranslate := by
  have h : NormFormula.IsBoundedLocalNIP
      (fun x y : Y ↦ NormFormula.euclideanConnective
        (hilbertNormPredicateTranslate x y) (qPredicateTranslate x y)) :=
    hclosure (X := Y) (Y := Y)
      hilbertNormPredicateTranslate qPredicateTranslate
      hilbertNormPredicateTranslate_boundedOnNormBalls
      qPredicateTranslate_boundedOnNormBalls
      hilbertNormPredicateTranslate_isBoundedLocalNIP
      qPredicateTranslate_isBoundedLocalNIP
  simpa [normPredicateTranslate, NormFormula.euclideanConnective,
    hilbertNormPredicateTranslate, qPredicateTranslate,
    hilbertNormPredicate, qPredicate] using h

end NormFormula.HalfGraph.Y
