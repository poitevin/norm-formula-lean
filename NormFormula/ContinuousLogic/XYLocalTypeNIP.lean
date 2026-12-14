import NormFormula.ContinuousLogic.L2SumLocalNIP
import NormFormula.ContinuousLogic.XLocalTypeNIP
import NormFormula.ContinuousLogic.YLocalTypeNIP

/-!
# NIP on the binary sum by the general finite-sum theorem
-/

namespace NormFormula.XY

noncomputable section

open Filter
open scoped Topology
open NormFormula.ContinuousLogic

attribute [local instance] MultiStructure.rowPseudoMetricSpace
  MultiStructure.rowNonempty

/-- Hence the normalized norm formula is NIP on every distinguished positive
ball of `X ⊕₂ Y`. -/
theorem normAddMultiFormula_isNIPOnStructure
    (R : ℝ) (hR : 0 < R) :
    MultiFormula.IsNIPOnStructure
      (normAddMultiStructure (E := XYSpace) R hR) normAddMultiFormula :=
  normAddMultiFormula_isNIPOnStructure_l2Sum R hR
    (X.normAddMultiFormula_isNIPOnStructure R hR)
    (HalfGraph.Y.normAddMultiFormula_isNIPOnStructure R hR)

end

end NormFormula.XY
