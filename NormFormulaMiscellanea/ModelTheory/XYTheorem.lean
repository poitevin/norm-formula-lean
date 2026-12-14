import NormFormula.ModelTheory.XYTheorem
import NormFormulaMiscellanea.ContinuousLogic.XYLocalTypeNIP
import NormFormulaMiscellanea.ContinuousLogic.XYTheoryIP
import NormFormulaMiscellanea.ModelTheory.XYLocalNIP
import NormFormulaMiscellanea.ModelTheory.XYTheoryIP

/-!
# The direct sum in abstract and normalized languages
-/

namespace NormFormula.XY

noncomputable section

universe w

open NormFormula.ContinuousLogic

/-- The logical conclusions of the direct-sum corollary: the norm formula is
unstable but NIP on the distinguished direct sum, while it has IP in the
complete theory. -/
theorem normFormula_unstable_nip_and_theoryIP
    {SX : NormFormula.SequentialLocalNIPSemantics X.XSpace}
    {SY : NormFormula.SequentialLocalNIPSemantics HalfGraph.Y}
    {SXY : NormFormula.SequentialLocalNIPSemantics XYSpace}
    {SIP : NormFormula.CompleteTheoryIPSemantics XYSpace XYSpace}
    (PLocal : LocalNIPSumPresentation SX SY SXY)
    (PIP : CompleteTheoryIPPresentation SIP)
    (hx : SX.IsNIPOnDistinguished PLocal.xNormFormula)
    (hy : SY.IsNIPOnDistinguished PLocal.yNormFormula) :
    (¬ NormFormula.IsStableOnBounded
      (fun x y ↦ SXY.formulaValue PLocal.xyNormFormula
        x (PLocal.xyHomeParameter y))) ∧
      SXY.IsNIPOnDistinguished PLocal.xyNormFormula ∧
      SIP.IsIPInTheory PIP.normFormula := by
  have hvalue :
      (fun x y ↦ SXY.formulaValue PLocal.xyNormFormula
        x (PLocal.xyHomeParameter y)) = normTranslate := by
    funext x y
    exact PLocal.xyNormFormula_value x y
  refine ⟨?_, PLocal.normFormula_isNIPOnDistinguished hx hy,
    PIP.normFormula_isIPInCompleteTheory⟩
  intro hstable
  exact normTranslate_not_isStableOnBounded (hstable.congr hvalue)

/-- The logical direct-sum corollary in the concrete bounded-sorts continuous
syntax, with no presentation or factor-NIP hypotheses: the norm formula is
unstable on the home space, NIP on every positive ball sort, and IP in the
complete theory. -/
theorem normFormula_unstable_locallyNIP_and_theoryIP :
    (¬ NormFormula.IsStableOnBounded normTranslate) ∧
      NormFormulaIsNIPOnPositiveBalls XYSpace ∧
      NormFormulaHasIPInCompleteTheory XYSpace := by
  exact ⟨normTranslate_not_isStableOnBounded,
    fun R hR ↦ normAddMultiFormula_isNIPOnStructure R hR,
    normFormula_hasIPInSemanticCompleteTheory⟩

end

end NormFormula.XY
