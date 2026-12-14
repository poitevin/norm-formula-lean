import NormFormula.Analytic.Separability
import NormFormula.ContinuousLogic.LocalTypeNIP
import NormFormula.ContinuousLogic.NormAddLocalType
import NormFormula.ModelTheory.YNormLocalNIP

/-!
# Local-type NIP for the normalized norm formula on Y
-/

namespace NormFormula.HalfGraph.Y

noncomputable section

open NormFormula.ContinuousLogic
open TopologicalSpace

attribute [local instance] MultiStructure.rowPseudoMetricSpace
  MultiStructure.rowNonempty

/-- In the common one-symbol norm-addition language, the normalized norm
formula is NIP on every positive `Y`-ball. -/
theorem normAddMultiFormula_isNIPOnStructure
    (R : ℝ) (hR : 0 < R) :
    MultiFormula.IsNIPOnStructure
      (normAddMultiStructure (E := Y) R hR) normAddMultiFormula := by
  apply MultiFormula.normAddMultiFormula_isNIPOnStructure_of_boundedLocalNIP
  simpa [normPredicateTranslate] using
    normPredicateTranslate_isBoundedLocalNIP

/-- Every sequence in a positive `Y`-ball has a subsequence whose normalized
norm profiles converge pointwise on the local parameter type space in the
same generic syntax used for `X` and the direct sum. -/
theorem normAddMultiFormula_hasPointwiseConvergentSubsequenceOnLocalType
    (R : ℝ) (hR : 0 < R) :
    MultiFormula.HasPointwiseConvergentSubsequenceOnLocalType
      (normAddMultiStructure (E := Y) R hR) normAddMultiFormula := by
  letI : SeparableSpace
      (normAddMultiStructure (E := Y) R hR).Row :=
    inferInstanceAs (SeparableSpace (PositiveNormBall Y R))
  exact
    MultiFormula.hasPointwiseConvergentSubsequenceOnLocalType_of_isNIPOnStructure
      (MultiFormula.normAddMultiFormula_parameterProfilesLipschitzWith R hR)
      (normAddMultiFormula_isNIPOnStructure R hR)

end

end NormFormula.HalfGraph.Y
