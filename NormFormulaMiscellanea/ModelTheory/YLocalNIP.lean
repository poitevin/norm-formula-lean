import NormFormula.ModelTheory.YLocalNIP
import NormFormulaMiscellanea.ModelTheory.HilbertLocalNIP

/-!
# The Hilbert summand of the half-graph space
-/

namespace NormFormula.HalfGraph.Y

/-- Translation followed by the named Hilbert norm predicate on `Y`. -/
noncomputable def hilbertNormPredicateTranslate (x y : Y) : ℝ :=
  hilbertNormPredicate (x + y)

/-- The named Hilbert norm predicate has bounded local NIP on `Y`. -/
theorem hilbertNormPredicateTranslate_isBoundedLocalNIP :
    NormFormula.IsBoundedLocalNIP hilbertNormPredicateTranslate := by
  have hpullback :=
    (NormFormula.hilbertNormTranslate_isBoundedLocalNIP
      (E := HilbertSpace)).comap
        (fun x : Y ↦ x.toHilbert) (fun y : Y ↦ y.toHilbert)
        hilbert_norm_le_norm hilbert_norm_le_norm
  simpa [hilbertNormPredicateTranslate, hilbertNormPredicate,
    NormFormula.hilbertNormTranslate] using hpullback

end NormFormula.HalfGraph.Y
