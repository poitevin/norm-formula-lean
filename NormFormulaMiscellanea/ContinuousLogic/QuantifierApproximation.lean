import NormFormula.ContinuousLogic.QuantifierApproximation
import NormFormulaMiscellanea.ContinuousLogic.RationalFormulaSemantics

/-!
# Approximation of the four two-sorted quantifiers
-/

namespace NormFormula.ContinuousLogic

noncomputable section

namespace MultiFormula

/-- Row-sort supremum quantification is nonexpansive for uniform semantic
error. -/
theorem abs_realize_iSupRow_sub_iSupRow_le
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (first second : MultiFormula Symbol (rowVars + 1) parameterVars)
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ}
    (h : ∀ x,
      |(first.realize M (Fin.cons x rows) parameters : ℝ) -
        (second.realize M (Fin.cons x rows) parameters : ℝ)| ≤ ε) :
    |((MultiFormula.iSupRow first).realize M rows parameters : ℝ) -
      ((MultiFormula.iSupRow second).realize M rows parameters : ℝ)| ≤ ε := by
  letI := M.rowNonempty
  exact abs_coe_iSup_sub_coe_iSup_le _ _ h

/-- Row-sort infimum quantification is nonexpansive for uniform semantic
error. -/
theorem abs_realize_iInfRow_sub_iInfRow_le
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (first second : MultiFormula Symbol (rowVars + 1) parameterVars)
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ}
    (h : ∀ x,
      |(first.realize M (Fin.cons x rows) parameters : ℝ) -
        (second.realize M (Fin.cons x rows) parameters : ℝ)| ≤ ε) :
    |((MultiFormula.iInfRow first).realize M rows parameters : ℝ) -
      ((MultiFormula.iInfRow second).realize M rows parameters : ℝ)| ≤ ε := by
  letI := M.rowNonempty
  exact abs_coe_iInf_sub_coe_iInf_le _ _ h

/-- Parameter-sort supremum quantification is nonexpansive for uniform
semantic error. -/
theorem abs_realize_iSupParameter_sub_iSupParameter_le
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (first second : MultiFormula Symbol rowVars (parameterVars + 1))
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ}
    (h : ∀ y,
      |(first.realize M rows (Fin.cons y parameters) : ℝ) -
        (second.realize M rows (Fin.cons y parameters) : ℝ)| ≤ ε) :
    |((MultiFormula.iSupParameter first).realize M rows parameters : ℝ) -
      ((MultiFormula.iSupParameter second).realize M rows parameters : ℝ)| ≤ ε := by
  letI := M.parameterNonempty
  exact abs_coe_iSup_sub_coe_iSup_le _ _ h

/-- Parameter-sort infimum quantification is nonexpansive for uniform
semantic error. -/
theorem abs_realize_iInfParameter_sub_iInfParameter_le
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (first second : MultiFormula Symbol rowVars (parameterVars + 1))
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ}
    (h : ∀ y,
      |(first.realize M rows (Fin.cons y parameters) : ℝ) -
        (second.realize M rows (Fin.cons y parameters) : ℝ)| ≤ ε) :
    |((MultiFormula.iInfParameter first).realize M rows parameters : ℝ) -
      ((MultiFormula.iInfParameter second).realize M rows parameters : ℝ)| ≤ ε := by
  letI := M.parameterNonempty
  exact abs_coe_iInf_sub_coe_iInf_le _ _ h

end MultiFormula

end

end NormFormula.ContinuousLogic
