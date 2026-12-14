import NormFormula.Combinatorics.PolynomialSparseTrace
import NormFormulaMiscellanea.Combinatorics.SparseTraceUnion

/-!
# The polynomial bound from hyperplane arrangements
-/

namespace NormFormula.HalfGraph

/-- The bound on one symbolic row list is monotone in the support and label
bounds. -/
theorem symbolicRowFormBound_mono_left (m : ℕ) {ℓ k : ℕ} (hℓ : ℓ ≤ k) :
    symbolicRowFormBound m ℓ ≤ symbolicRowFormBound m k := by
  have hbase : m + ℓ ≤ m + k := Nat.add_le_add_left hℓ m
  have hmul := Nat.mul_le_mul hbase hbase
  unfold symbolicRowFormBound
  omega

/-- A constant depending only on the row-support and parameter-support bounds
for the final degree-`2k` polynomial. -/
def sparseTracePolynomialConstant (m k : ℕ) : ℕ :=
  (k + 1) *
    (orderTypeConstant k *
      (2 * (m + (m + k + 1)) + 1) ^ k *
      ((k + 1) * (4 * symbolicRowFormBound m k) ^ k))

/-- The hyperplane-count base for one fixed type is also bounded by a
constant times `n+1`. -/
theorem fixedTraceBase_le (n m : ℕ) {ℓ k : ℕ} (hℓ : ℓ ≤ k) :
    2 * (n * (2 * symbolicRowFormBound m ℓ)) ≤
      (4 * symbolicRowFormBound m k) * (n + 1) := by
  have hL := symbolicRowFormBound_mono_left m hℓ
  have hprod : n * symbolicRowFormBound m ℓ ≤
      (n + 1) * symbolicRowFormBound m k :=
    Nat.mul_le_mul (Nat.le_succ n) hL
  calc
    _ = 4 * (n * symbolicRowFormBound m ℓ) := by ring
    _ ≤ 4 * ((n + 1) * symbolicRowFormBound m k) :=
      Nat.mul_le_mul_left 4 hprod
    _ = _ := by ring

/-- Each summand in the union over label counts is controlled by the common
degree-`2k` monomial. -/
theorem sparseTraceSummand_le_polynomial
    (n m k : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ k) (D : Finset ℕ)
    (hD : D.card ≤ n * m + (m + k + 1)) :
    Fintype.card (SparseOrderType D ℓ) *
        ((ℓ + 1) *
          (2 * (n * (2 * symbolicRowFormBound m ℓ))) ^ ℓ) ≤
      (orderTypeConstant k *
        (2 * (m + (m + k + 1)) + 1) ^ k *
        ((k + 1) * (4 * symbolicRowFormBound m k) ^ k)) *
          (n + 1) ^ (2 * k) := by
  let A := 2 * (m + (m + k + 1)) + 1
  let B := 4 * symbolicRowFormBound m k
  have hApos : 1 ≤ A * (n + 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.mul_ne_zero
    · dsimp [A]
      omega
    · omega
  have hBpos : 1 ≤ B * (n + 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.mul_ne_zero
    · dsimp [B, symbolicRowFormBound]
      omega
    · omega
  have horderPow : (2 * (n * m + (m + k + 1)) + 1) ^ ℓ ≤
      (A * (n + 1)) ^ k := by
    exact (pow_le_pow_left' (by simpa [A] using protectedOrderBase_le n m k) ℓ).trans
      (pow_le_pow_right' hApos hℓ)
  have htracePow : (2 * (n * (2 * symbolicRowFormBound m ℓ))) ^ ℓ ≤
      (B * (n + 1)) ^ k := by
    exact (pow_le_pow_left' (by simpa [B] using fixedTraceBase_le n m hℓ) ℓ).trans
      (pow_le_pow_right' hBpos hℓ)
  have hcode := card_sparseOrderType_le D ℓ
    (n * m + (m + k + 1)) hD
  have hcode' : Fintype.card (SparseOrderType D ℓ) ≤
      orderTypeConstant k * (A * (n + 1)) ^ k :=
    hcode.trans (Nat.mul_le_mul (orderTypeConstant_mono hℓ) horderPow)
  have htrace : (ℓ + 1) *
      (2 * (n * (2 * symbolicRowFormBound m ℓ))) ^ ℓ ≤
      (k + 1) * (B * (n + 1)) ^ k :=
    Nat.mul_le_mul (Nat.add_le_add_right hℓ 1) htracePow
  calc
    _ ≤ (orderTypeConstant k * (A * (n + 1)) ^ k) *
        ((k + 1) * (B * (n + 1)) ^ k) := Nat.mul_le_mul hcode' htrace
    _ = (orderTypeConstant k * A ^ k * ((k + 1) * B ^ k)) *
        (n + 1) ^ (2 * k) := by
      simp only [mul_pow]
      rw [show 2 * k = k + k by omega, pow_add]
      ring
    _ = _ := by rfl

/-- The finite trace collection used for parameters having at most `k`
labelled nonzero coordinates. -/
noncomputable def sparseParameterThresholdTraces
    {ρ : Type*} [Fintype ρ] (m k : ℕ)
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ) : Finset (Finset ρ) :=
  realizableBoundedLabelSparseTypeTraces k
    rowU rowV firstSupport secondSupport threshold
    (sparseTraceProtectedSet firstSupport secondSupport m k)

/-- Every labelled parameter realization with at most `k` coordinates is
covered by the global sparse trace collection. -/
theorem fixedTypeSymbolicThresholdTrace_mem_sparseParameterThresholdTraces
    {ρ : Type*} [Fintype ρ] {ℓ m k : ℕ}
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ)
    (copy : Fin ℓ → CoordinateCopy) (index : Fin ℓ → ℕ)
    (t : Fin ℓ → ℝ) (hℓ : ℓ ≤ k)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m)
    (hrowU : ∀ r n, n ∉ firstSupport r → rowU r n = 0)
    (hrowV : ∀ r n, n ∉ secondSupport r → rowV r n = 0) :
    fixedTypeSymbolicThresholdTrace
        rowU rowV firstSupport secondSupport copy index threshold t ∈
      sparseParameterThresholdTraces m k
        rowU rowV firstSupport secondSupport threshold := by
  apply fixedTypeSymbolicThresholdTrace_mem_boundedLabelUnion (s := m + k)
    rowU rowV firstSupport secondSupport threshold
    (sparseTraceProtectedSet firstSupport secondSupport m k)
    copy index t hℓ
  · exact firstSupport_subset_sparseTraceProtectedSet
      firstSupport secondSupport m k
  · exact secondSupport_subset_sparseTraceProtectedSet
      firstSupport secondSupport m k
  · exact hrowU
  · exact hrowV
  · intro r
    have hs := hsupport r
    omega
  · exact initialBlock_subset_sparseTraceProtectedSet
      firstSupport secondSupport m k

/-- Supplementary degree-`2k` sparse trace estimate, with an explicit
constant depending only on `m` and `k`. -/
theorem card_sparseParameterThresholdTraces_le_polynomial
    {ρ : Type*} [Fintype ρ] [Nonempty ρ] (m k : ℕ)
    (rowU rowV : ρ → RealL2) (firstSupport secondSupport : ρ → Finset ℕ)
    (threshold : ρ → ℝ)
    (hsupport : ∀ r, (firstSupport r).card + (secondSupport r).card ≤ m) :
    (sparseParameterThresholdTraces m k
      rowU rowV firstSupport secondSupport threshold).card ≤
      sparseTracePolynomialConstant m k *
        (Fintype.card ρ + 1) ^ (2 * k) := by
  let D := sparseTraceProtectedSet firstSupport secondSupport m k
  have hD : D.card ≤ Fintype.card ρ * m + (m + k + 1) :=
    card_sparseTraceProtectedSet_le firstSupport secondSupport m k hsupport
  have hsum := card_realizableBoundedLabelSparseTypeTraces_le_sum
    (k := k) (m := m) rowU rowV firstSupport secondSupport threshold D hsupport
  unfold sparseParameterThresholdTraces
  calc
    _ ≤ ∑ ℓ ∈ Finset.range (k + 1),
        Fintype.card (SparseOrderType D ℓ) *
          ((ℓ + 1) *
            (2 * (Fintype.card ρ * (2 * symbolicRowFormBound m ℓ))) ^ ℓ) := hsum
    _ ≤ ∑ _ℓ ∈ Finset.range (k + 1),
        (orderTypeConstant k *
          (2 * (m + (m + k + 1)) + 1) ^ k *
          ((k + 1) * (4 * symbolicRowFormBound m k) ^ k)) *
            (Fintype.card ρ + 1) ^ (2 * k) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      exact sparseTraceSummand_le_polynomial (Fintype.card ρ) m k
        (by have := Finset.mem_range.mp hℓ; omega) D hD
    _ = sparseTracePolynomialConstant m k *
        (Fintype.card ρ + 1) ^ (2 * k) := by
      simp [sparseTracePolynomialConstant]
      ring

end NormFormula.HalfGraph
