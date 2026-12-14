import NormFormula.Combinatorics.SparseTrace
import NormFormulaMiscellanea.Combinatorics.ThresholdTrace

/-!
# Face bounds for a fixed sparse order type
-/

namespace NormFormula.HalfGraph

/-- Uniform upper bound for one row's symbolic affine `q` list when the total
row support size is at most `m`. -/
def symbolicRowFormBound (m ℓ : ℕ) : ℕ :=
  1 + (m + ℓ) * (m + ℓ) + (m + ℓ) + (m + ℓ)

/-- Every symbolic row list contains the zero affine form. -/
theorem symbolicRowQForms_nonempty
    {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ) (r : ρ) :
    (symbolicRowQForms rowU rowV firstSupport secondSupport copy index r).Nonempty := by
  refine ⟨AffineForm.zero ℓ, ?_⟩
  simp [symbolicRowQForms, symbolicAffineQForms]

/-- The symbolic list bound depends only on the total row support bound and
the number of parameter labels. -/
theorem card_symbolicRowQForms_le
    {ρ : Type*} [Fintype ρ] {ℓ m : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m)
    (r : ρ) :
    (symbolicRowQForms rowU rowV firstSupport secondSupport copy index r).card ≤
      symbolicRowFormBound m ℓ := by
  have hforms := card_symbolicAffineQForms_le
    (fun n ↦ rowU r n) (fun n ↦ rowV r n)
    (firstSupport r) (secondSupport r) copy index
  have hs := hsupport r
  have hA : (firstSupport r).card ≤ m := by
    omega
  have hB : (secondSupport r).card ≤ m := by
    omega
  have hAℓ : (firstSupport r).card + ℓ ≤ m + ℓ := Nat.add_le_add_right hA ℓ
  have hBℓ : (secondSupport r).card + ℓ ≤ m + ℓ := Nat.add_le_add_right hB ℓ
  have hmul := Nat.mul_le_mul hAℓ hBℓ
  unfold symbolicRowQForms symbolicRowFormBound
  omega

/-- Exact arrangement bound for the traces realized inside one fixed sparse
type. -/
theorem card_realizableFixedTypeSymbolicThresholdTraces_le_faceBound
    {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ)
    (threshold : ρ → ℝ) :
    (realizableFixedTypeSymbolicThresholdTraces
      rowU rowV firstSupport secondSupport copy index threshold).card ≤
      hyperplaneFaceBound
        (Fintype.card (RowThresholdIndex
          (symbolicRowQForms rowU rowV firstSupport secondSupport copy index))) ℓ :=
  card_realizableRowThresholdTraces_le_faceBound _ threshold

/-- Polynomial trace bound of degree `ℓ` in the number of rows for one fixed
sparse order type. -/
theorem card_realizableFixedTypeSymbolicThresholdTraces_le_polynomial
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] {ℓ m : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ)
    (threshold : ρ → ℝ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m) :
    (realizableFixedTypeSymbolicThresholdTraces
      rowU rowV firstSupport secondSupport copy index threshold).card ≤
      (ℓ + 1) *
        (2 * (Fintype.card ρ * (2 * symbolicRowFormBound m ℓ))) ^ ℓ := by
  exact card_realizableRowThresholdTraces_le_polynomial
    (symbolicRowQForms rowU rowV firstSupport secondSupport copy index)
    threshold
    (card_symbolicRowQForms_le rowU rowV firstSupport secondSupport
      copy index hsupport)
    (symbolicRowQForms_nonempty rowU rowV firstSupport secondSupport copy index)

end NormFormula.HalfGraph
