import NormFormula.ModelTheory.YTheorem
import NormFormulaMiscellanea.ModelTheory.YTheoryNIP

/-!
# The Y theorem for an abstract NIP presentation
-/

namespace NormFormula.HalfGraph.Y

noncomputable section

universe w z

namespace CompleteTheoryPresentation

variable {S : NormFormula.ContinuousNIPSemantics Y Y}

/-- The logical conclusions of the paper's theorem about `Y`. -/
theorem normFormula_unstableInY_and_isNIPInCompleteTheory
    (P : CompleteTheoryPresentation S) :
    (¬ NormFormula.IsStableOnBounded (S.reductValue P.normFormula)) ∧
      S.IsNIPInReduct P.normFormula := by
  constructor
  · intro hstable
    exact normPredicateTranslate_not_isStableOnBounded
      (hstable.congr P.normFormula_value)
  · exact P.normFormula_isNIPInCompleteTheory

end CompleteTheoryPresentation

end

end NormFormula.HalfGraph.Y
