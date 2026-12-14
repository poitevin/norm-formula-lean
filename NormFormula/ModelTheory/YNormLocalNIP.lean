import NormFormula.ContinuousLogic.AugmentedNormTheoryNIP
import NormFormula.ModelTheory.YLocalNIP

/-!
# Local NIP for Y by the quadratic Hilbert–seminorm criterion
-/

namespace NormFormula.HalfGraph.Y

/-- Translation followed by the actual ambient norm on `Y`. -/
noncomputable def normPredicateTranslate (x y : Y) : ℝ := ‖x + y‖

/-- The actual `Y`-norm translation predicate has bounded local NIP by the
general quadratic Hilbert--seminorm criterion. -/
theorem normPredicateTranslate_isBoundedLocalNIP :
    NormFormula.IsBoundedLocalNIP normPredicateTranslate :=
  NormFormula.ContinuousLogic.quadratic_norm_isBoundedLocalNIP
    linearEquivHilbert.toLinearMap hilbert_norm_le_norm
    (qSeminorm.comp linearEquivHilbert.toLinearMap) qPredicate_le_norm
    norm_sq_eq_predicates qPredicateTranslate_isBoundedLocalNIP

end NormFormula.HalfGraph.Y
