import NormFormula.ContinuousLogic.QuantifierWitness
import NormFormulaMiscellanea.ContinuousLogic.FormulaDensity

/-!
# Approximating the four quantifiers of MultiFormula
-/

namespace NormFormula.ContinuousLogic

noncomputable section

namespace MultiFormula

/-- A row can approximate a row-supremum value from below at any positive
tolerance. -/
theorem exists_row_iSup_approximation
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (formula : MultiFormula Symbol (rowVars + 1) parameterVars)
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M.Row,
      (((MultiFormula.iSupRow formula).realize M rows parameters : ℝ) <
        (formula.realize M (Fin.cons x rows) parameters : ℝ) + ε) := by
  letI := M.rowNonempty
  exact exists_iSup_approximation _ hε

/-- A row can approximate a row-infimum value from above at any positive
tolerance. -/
theorem exists_row_iInf_approximation
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (formula : MultiFormula Symbol (rowVars + 1) parameterVars)
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M.Row,
      ((formula.realize M (Fin.cons x rows) parameters : ℝ) <
        ((MultiFormula.iInfRow formula).realize M rows parameters : ℝ) + ε) := by
  letI := M.rowNonempty
  exact exists_iInf_approximation _ hε

/-- A parameter can approximate a parameter-supremum value from below at any
positive tolerance. -/
theorem exists_parameter_iSup_approximation
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (formula : MultiFormula Symbol rowVars (parameterVars + 1))
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : M.Parameter,
      (((MultiFormula.iSupParameter formula).realize M rows parameters : ℝ) <
        (formula.realize M rows (Fin.cons y parameters) : ℝ) + ε) := by
  letI := M.parameterNonempty
  exact exists_iSup_approximation _ hε

/-- A parameter can approximate a parameter-infimum value from above at any
positive tolerance. -/
theorem exists_parameter_iInf_approximation
    {Symbol : Type*} {rowVars parameterVars : ℕ}
    (formula : MultiFormula Symbol rowVars (parameterVars + 1))
    (M : MultiStructure Symbol)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : M.Parameter,
      ((formula.realize M rows (Fin.cons y parameters) : ℝ) <
        ((MultiFormula.iInfParameter formula).realize M rows parameters : ℝ) + ε) := by
  letI := M.parameterNonempty
  exact exists_iInf_approximation _ hε

end MultiFormula

end

end NormFormula.ContinuousLogic
