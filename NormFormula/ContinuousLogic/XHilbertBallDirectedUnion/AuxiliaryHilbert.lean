import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.RealScalars

/-!
# The auxiliary Hilbert space and continuous equivalence

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-! ## The auxiliary Hilbert renorming carrier -/

/-- The completed auxiliary Hilbert value vanishes exactly at zero. -/
theorem completedHilbertValue_eq_zero_iff
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    A.completedHilbertValue x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hnorm_le := A.norm_le_sqrtThree_mul_completedHilbertValue x
    rw [hx, mul_zero] at hnorm_le
    exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg x))
  · intro hx
    subst x
    exact le_antisymm
      (by simpa using A.completedHilbertValue_le_norm 0)
      (A.completedHilbertValue_nonneg 0)

/-- A separate carrier for the reconstructed vector space equipped with its
auxiliary Hilbert norm.  Keeping a distinct type prevents collision with the
already installed Banach norm. -/
structure AuxiliaryHilbertCarrier (A : XBallTheoryModel.{u}) where
  toCompletedDirectedPoint : A.CompletedDirectedPoint

/-- The auxiliary carrier is canonically equivalent to the reconstructed
Banach carrier as a plain type. -/
def auxiliaryHilbertCarrierEquiv (A : XBallTheoryModel.{u}) :
    A.AuxiliaryHilbertCarrier ≃ A.CompletedDirectedPoint where
  toFun := AuxiliaryHilbertCarrier.toCompletedDirectedPoint
  invFun := fun x ↦ ⟨x⟩
  left_inv := fun x ↦ by cases x; rfl
  right_inv := fun _ ↦ rfl

noncomputable instance (A : XBallTheoryModel.{u}) :
    AddCommGroup A.AuxiliaryHilbertCarrier :=
  Equiv.addCommGroup A.auxiliaryHilbertCarrierEquiv

noncomputable instance (A : XBallTheoryModel.{u}) :
    Module ℝ A.AuxiliaryHilbertCarrier :=
  Equiv.module ℝ A.auxiliaryHilbertCarrierEquiv

/-- The transported additive structure makes the carrier equivalence additive. -/
noncomputable def auxiliaryHilbertCarrierAddEquiv (A : XBallTheoryModel.{u}) :
    A.AuxiliaryHilbertCarrier ≃+ A.CompletedDirectedPoint :=
  Equiv.addEquiv A.auxiliaryHilbertCarrierEquiv

/-- The transported module structure makes the carrier equivalence real-linear. -/
noncomputable def auxiliaryHilbertCarrierLinearEquiv (A : XBallTheoryModel.{u}) :
    A.AuxiliaryHilbertCarrier ≃ₗ[ℝ] A.CompletedDirectedPoint :=
  Equiv.linearEquiv ℝ A.auxiliaryHilbertCarrierEquiv

/-- The norm operation on the auxiliary carrier is exactly the completed
Hilbert value.  Its triangle inequality will be obtained from polarization
in the next layer. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    Norm A.AuxiliaryHilbertCarrier where
  norm x := A.completedHilbertValue x.toCompletedDirectedPoint

@[simp] theorem norm_auxiliaryHilbertCarrier
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    ‖x‖ = A.completedHilbertValue x.toCompletedDirectedPoint :=
  rfl

@[simp] theorem auxiliaryHilbertCarrierEquiv_apply
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryHilbertCarrierEquiv x = x.toCompletedDirectedPoint :=
  rfl

theorem norm_auxiliaryHilbertCarrier_nonneg
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    0 ≤ ‖x‖ :=
  A.completedHilbertValue_nonneg x.toCompletedDirectedPoint

theorem norm_auxiliaryHilbertCarrier_eq_zero_iff
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    ‖x‖ = 0 ↔ x = 0 := by
  rw [A.norm_auxiliaryHilbertCarrier,
    A.completedHilbertValue_eq_zero_iff]
  constructor
  · intro hx
    apply A.auxiliaryHilbertCarrierEquiv.injective
    simpa using hx
  · intro hx
    subst x
    rfl

theorem norm_auxiliaryHilbertCarrier_smul
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x : A.AuxiliaryHilbertCarrier) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := by
  change A.completedHilbertValue
      (A.auxiliaryHilbertCarrierEquiv (r • x)) =
    ‖r‖ * A.completedHilbertValue
      (A.auxiliaryHilbertCarrierEquiv x)
  rw [show A.auxiliaryHilbertCarrierEquiv (r • x) =
      r • A.auxiliaryHilbertCarrierEquiv x by
    exact A.auxiliaryHilbertCarrierLinearEquiv.map_smul r x]
  exact A.completedHilbertValue_smul_real r
    (A.auxiliaryHilbertCarrierEquiv x)

theorem norm_auxiliaryHilbertCarrier_le_original
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    ‖x‖ ≤ ‖x.toCompletedDirectedPoint‖ :=
  A.completedHilbertValue_le_norm x.toCompletedDirectedPoint

theorem original_norm_le_sqrtThree_mul_auxiliaryHilbertCarrier
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    ‖x.toCompletedDirectedPoint‖ ≤ Real.sqrt 3 * ‖x‖ :=
  A.norm_le_sqrtThree_mul_completedHilbertValue
    x.toCompletedDirectedPoint

/-- The auxiliary norm operation satisfies the parallelogram identity. -/
theorem norm_auxiliaryHilbertCarrier_parallelogram
    (A : XBallTheoryModel.{u}) (x y : A.AuxiliaryHilbertCarrier) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 =
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  change A.completedHilbertValue
        (A.auxiliaryHilbertCarrierEquiv (x + y)) ^ 2 +
      A.completedHilbertValue
        (A.auxiliaryHilbertCarrierEquiv (x - y)) ^ 2 =
    2 *
      (A.completedHilbertValue (A.auxiliaryHilbertCarrierEquiv x) ^ 2 +
        A.completedHilbertValue (A.auxiliaryHilbertCarrierEquiv y) ^ 2)
  rw [show A.auxiliaryHilbertCarrierEquiv (x + y) =
      A.auxiliaryHilbertCarrierEquiv x +
        A.auxiliaryHilbertCarrierEquiv y by
    exact A.auxiliaryHilbertCarrierAddEquiv.map_add x y,
    show A.auxiliaryHilbertCarrierEquiv (x - y) =
      A.auxiliaryHilbertCarrierEquiv x -
        A.auxiliaryHilbertCarrierEquiv y by
    exact A.auxiliaryHilbertCarrierAddEquiv.map_sub x y]
  exact A.completedHilbertValue_parallelogram
    (A.auxiliaryHilbertCarrierEquiv x)
    (A.auxiliaryHilbertCarrierEquiv y)

/-! ## Real polarization of the auxiliary norm -/

@[simp] theorem norm_auxiliaryHilbertCarrier_zero
    (A : XBallTheoryModel.{u}) :
    ‖(0 : A.AuxiliaryHilbertCarrier)‖ = 0 :=
  (A.norm_auxiliaryHilbertCarrier_eq_zero_iff 0).2 rfl

@[simp] theorem norm_auxiliaryHilbertCarrier_neg
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    ‖-x‖ = ‖x‖ := by
  simpa using A.norm_auxiliaryHilbertCarrier_smul (-1) x

/-- The real polarization associated to the reconstructed auxiliary norm. -/
noncomputable def auxiliaryPolarization
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) : ℝ :=
  (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4

/-- Real polarization is symmetric. -/
theorem auxiliaryPolarization_comm
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x y = A.auxiliaryPolarization y x := by
  unfold auxiliaryPolarization
  rw [add_comm x y,
    show y - x = -(x - y) by abel,
    A.norm_auxiliaryHilbertCarrier_neg]

/-- Polarization recovers the square of the auxiliary norm on the diagonal. -/
@[simp] theorem auxiliaryPolarization_self
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x x = ‖x‖ ^ 2 := by
  unfold auxiliaryPolarization
  rw [sub_self, A.norm_auxiliaryHilbertCarrier_zero,
    show x + x = (2 : ℝ) • x by module,
    A.norm_auxiliaryHilbertCarrier_smul]
  norm_num
  ring

@[simp] theorem auxiliaryPolarization_zero_left
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization 0 x = 0 := by
  unfold auxiliaryPolarization
  rw [zero_add, zero_sub, A.norm_auxiliaryHilbertCarrier_neg]
  ring

@[simp] theorem auxiliaryPolarization_zero_right
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x 0 = 0 := by
  rw [A.auxiliaryPolarization_comm]
  exact A.auxiliaryPolarization_zero_left x

/-- Diagonal polarization is nonnegative. -/
theorem auxiliaryPolarization_self_nonneg
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    0 ≤ A.auxiliaryPolarization x x := by
  rw [A.auxiliaryPolarization_self]
  positivity

/-- Diagonal polarization vanishes exactly at the zero vector. -/
@[simp] theorem auxiliaryPolarization_self_eq_zero_iff
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x x = 0 ↔ x = 0 := by
  rw [A.auxiliaryPolarization_self, sq_eq_zero_iff,
    A.norm_auxiliaryHilbertCarrier_eq_zero_iff]

/-- Polarization changes sign when its first argument is negated. -/
theorem auxiliaryPolarization_neg_left
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization (-x) y = -A.auxiliaryPolarization x y := by
  unfold auxiliaryPolarization
  rw [show -x + y = -(x - y) by abel,
    show -x - y = -(x + y) by abel,
    A.norm_auxiliaryHilbertCarrier_neg,
    A.norm_auxiliaryHilbertCarrier_neg]
  ring

/-- Polarization changes sign when its second argument is negated. -/
theorem auxiliaryPolarization_neg_right
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x (-y) = -A.auxiliaryPolarization x y := by
  rw [A.auxiliaryPolarization_comm,
    A.auxiliaryPolarization_neg_left,
    A.auxiliaryPolarization_comm]

/-- The Jordan--von Neumann four-parallelogram calculation: polarization is
additive in its first argument. -/
theorem auxiliaryPolarization_add_left
    (A : XBallTheoryModel.{u})
    (x y z : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization (x + y) z =
      A.auxiliaryPolarization x z + A.auxiliaryPolarization y z := by
  unfold auxiliaryPolarization
  have h1 := A.norm_auxiliaryHilbertCarrier_parallelogram
    (x + y + z) (x - z)
  have h2 := A.norm_auxiliaryHilbertCarrier_parallelogram
    (x + y - z) (x + z)
  have h3 := A.norm_auxiliaryHilbertCarrier_parallelogram
    (y + z) z
  have h4 := A.norm_auxiliaryHilbertCarrier_parallelogram
    (y - z) z
  abel_nf at *
  linear_combination (-h1 + h2 + h3 - h4) / 8

/-- Symmetry upgrades left additivity to additivity in the second argument. -/
theorem auxiliaryPolarization_add_right
    (A : XBallTheoryModel.{u})
    (x y z : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x (y + z) =
      A.auxiliaryPolarization x y + A.auxiliaryPolarization x z := by
  rw [A.auxiliaryPolarization_comm,
    A.auxiliaryPolarization_add_left,
    A.auxiliaryPolarization_comm y x,
    A.auxiliaryPolarization_comm z x]

theorem auxiliaryPolarization_sub_left
    (A : XBallTheoryModel.{u})
    (x y z : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization (x - y) z =
      A.auxiliaryPolarization x z - A.auxiliaryPolarization y z := by
  rw [sub_eq_add_neg, A.auxiliaryPolarization_add_left,
    A.auxiliaryPolarization_neg_left, sub_eq_add_neg]

theorem auxiliaryPolarization_sub_right
    (A : XBallTheoryModel.{u})
    (x y z : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x (y - z) =
      A.auxiliaryPolarization x y - A.auxiliaryPolarization x z := by
  rw [sub_eq_add_neg, A.auxiliaryPolarization_add_right,
    A.auxiliaryPolarization_neg_right, sub_eq_add_neg]

/-- Polarization against a fixed second argument as an additive homomorphism. -/
noncomputable def auxiliaryPolarizationAddHomLeft
    (A : XBallTheoryModel.{u}) (y : A.AuxiliaryHilbertCarrier) :
    A.AuxiliaryHilbertCarrier →+ ℝ where
  toFun x := A.auxiliaryPolarization x y
  map_zero' := A.auxiliaryPolarization_zero_left y
  map_add' x z := A.auxiliaryPolarization_add_left x z y

@[simp] theorem auxiliaryPolarizationAddHomLeft_apply
    (A : XBallTheoryModel.{u}) (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarizationAddHomLeft y x =
      A.auxiliaryPolarization x y :=
  rfl

/-- Polarization against a fixed first argument as an additive homomorphism. -/
noncomputable def auxiliaryPolarizationAddHomRight
    (A : XBallTheoryModel.{u}) (x : A.AuxiliaryHilbertCarrier) :
    A.AuxiliaryHilbertCarrier →+ ℝ where
  toFun y := A.auxiliaryPolarization x y
  map_zero' := A.auxiliaryPolarization_zero_right x
  map_add' y z := A.auxiliaryPolarization_add_right x y z

@[simp] theorem auxiliaryPolarizationAddHomRight_apply
    (A : XBallTheoryModel.{u}) (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarizationAddHomRight x y =
      A.auxiliaryPolarization x y :=
  rfl

/-- Every additive map between rational vector spaces is rational-linear;
applied to polarization this gives scalar homogeneity on the dense rational
subfield of `ℝ`. -/
theorem auxiliaryPolarization_rat_smul_left
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization ((q : ℝ) • x) y =
      (q : ℝ) * A.auxiliaryPolarization x y := by
  simpa [smul_eq_mul] using
    map_ratCast_smul (A.auxiliaryPolarizationAddHomLeft y)
      ℝ ℝ q x

theorem auxiliaryPolarization_rat_smul_right
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x ((q : ℝ) • y) =
      (q : ℝ) * A.auxiliaryPolarization x y := by
  rw [A.auxiliaryPolarization_comm,
    A.auxiliaryPolarization_rat_smul_left,
    A.auxiliaryPolarization_comm]

/-- Polarization expressed entirely on the original completed Banach carrier.
This is the bridge used to inherit continuity before the auxiliary triangle
inequality has been constructed. -/
theorem auxiliaryPolarization_eq_completed
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x y =
      (A.completedHilbertValue
          (A.auxiliaryHilbertCarrierEquiv x +
            A.auxiliaryHilbertCarrierEquiv y) ^ 2 -
        A.completedHilbertValue
          (A.auxiliaryHilbertCarrierEquiv x -
            A.auxiliaryHilbertCarrierEquiv y) ^ 2) / 4 := by
  unfold auxiliaryPolarization
  rw [A.norm_auxiliaryHilbertCarrier,
    A.norm_auxiliaryHilbertCarrier]
  change
    (A.completedHilbertValue
          (A.auxiliaryHilbertCarrierEquiv (x + y)) ^ 2 -
        A.completedHilbertValue
          (A.auxiliaryHilbertCarrierEquiv (x - y)) ^ 2) / 4 = _
  rw [
    show A.auxiliaryHilbertCarrierEquiv (x + y) =
      A.auxiliaryHilbertCarrierEquiv x +
        A.auxiliaryHilbertCarrierEquiv y by
      exact A.auxiliaryHilbertCarrierAddEquiv.map_add x y,
    show A.auxiliaryHilbertCarrierEquiv (x - y) =
      A.auxiliaryHilbertCarrierEquiv x -
        A.auxiliaryHilbertCarrierEquiv y by
      exact A.auxiliaryHilbertCarrierAddEquiv.map_sub x y]

/-- Scalarized polarization is continuous in the real scalar, measured via
the already constructed Banach topology on the original carrier. -/
theorem continuous_auxiliaryPolarization_smul_left
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    Continuous (fun r : ℝ ↦ A.auxiliaryPolarization (r • x) y) := by
  rw [show (fun r : ℝ ↦ A.auxiliaryPolarization (r • x) y) =
      fun r : ℝ ↦
        (A.completedHilbertValue
            (r • A.auxiliaryHilbertCarrierEquiv x +
              A.auxiliaryHilbertCarrierEquiv y) ^ 2 -
          A.completedHilbertValue
            (r • A.auxiliaryHilbertCarrierEquiv x -
              A.auxiliaryHilbertCarrierEquiv y) ^ 2) / 4 by
    funext r
    rw [A.auxiliaryPolarization_eq_completed,
      show A.auxiliaryHilbertCarrierEquiv (r • x) =
        r • A.auxiliaryHilbertCarrierEquiv x by
        exact A.auxiliaryHilbertCarrierLinearEquiv.map_smul r x]]
  have hsmul : Continuous
      (fun r : ℝ ↦ r • A.auxiliaryHilbertCarrierEquiv x) :=
    (A.realSmul_uniformContinuous_fixed
      (A.auxiliaryHilbertCarrierEquiv x)).continuous
  exact ((((A.completedHilbertValue_uniformContinuous.continuous.comp
      (hsmul.add continuous_const)).pow 2).sub
        ((A.completedHilbertValue_uniformContinuous.continuous.comp
          (hsmul.sub continuous_const)).pow 2)).div_const 4)

/-- Rational homogeneity extends to every real scalar by continuity and
density of the rational subfield. -/
theorem auxiliaryPolarization_smul_left
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization (r • x) y =
      r * A.auxiliaryPolarization x y := by
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      (A.continuous_auxiliaryPolarization_smul_left x y)
      (continuous_id.mul continuous_const)) ?_
  intro q
  exact A.auxiliaryPolarization_rat_smul_left q x y

theorem auxiliaryPolarization_smul_right
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x (r • y) =
      r * A.auxiliaryPolarization x y := by
  rw [A.auxiliaryPolarization_comm,
    A.auxiliaryPolarization_smul_left,
    A.auxiliaryPolarization_comm]

/-- Polarization against a fixed vector is now a genuine real-linear map. -/
noncomputable def auxiliaryPolarizationLinearMapLeft
    (A : XBallTheoryModel.{u}) (y : A.AuxiliaryHilbertCarrier) :
    A.AuxiliaryHilbertCarrier →ₗ[ℝ] ℝ where
  toFun x := A.auxiliaryPolarization x y
  map_add' x z := A.auxiliaryPolarization_add_left x z y
  map_smul' r x := by
    simpa [smul_eq_mul] using
      A.auxiliaryPolarization_smul_left r x y

@[simp] theorem auxiliaryPolarizationLinearMapLeft_apply
    (A : XBallTheoryModel.{u}) (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarizationLinearMapLeft y x =
      A.auxiliaryPolarization x y :=
  rfl

/-- The reconstructed polarization satisfies exactly the algebraic and
positivity axioms from which Mathlib derives an inner-product norm and its
triangle inequality. -/
@[implicit_reducible]
noncomputable def auxiliaryInnerProductCore
    (A : XBallTheoryModel.{u}) :
    InnerProductSpace.Core ℝ A.AuxiliaryHilbertCarrier where
  inner := A.auxiliaryPolarization
  conj_inner_symm x y := by
    simpa using A.auxiliaryPolarization_comm y x
  re_inner_nonneg x := by
    simpa using A.auxiliaryPolarization_self_nonneg x
  add_left x y z := A.auxiliaryPolarization_add_left x y z
  smul_left x y r := by
    simpa using A.auxiliaryPolarization_smul_left r x y
  definite x hx :=
    (A.auxiliaryPolarization_self_eq_zero_iff x).1 hx

/-- The norm generated abstractly by the inner-product core is exactly the
already installed auxiliary norm operation. -/
theorem sqrt_auxiliaryPolarization_self
    (A : XBallTheoryModel.{u})
    (x : A.AuxiliaryHilbertCarrier) :
    Real.sqrt (A.auxiliaryPolarization x x) = ‖x‖ := by
  rw [A.auxiliaryPolarization_self,
    Real.sqrt_sq (A.norm_auxiliaryHilbertCarrier_nonneg x)]

/-- Cauchy--Schwarz for the reconstructed polarization, expressed using the
existing auxiliary norm operation. -/
theorem auxiliaryPolarization_le_norm_mul_norm
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    A.auxiliaryPolarization x y ≤ ‖x‖ * ‖y‖ := by
  letI : InnerProductSpace.Core ℝ A.AuxiliaryHilbertCarrier :=
    A.auxiliaryInnerProductCore
  have h := InnerProductSpace.Core.inner_mul_inner_self_le
    (𝕜 := ℝ) x y
  have hsq :
      |A.auxiliaryPolarization x y| *
          |A.auxiliaryPolarization x y| ≤
        (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    change
      |A.auxiliaryPolarization x y| *
          |A.auxiliaryPolarization y x| ≤
        A.auxiliaryPolarization x x *
          A.auxiliaryPolarization y y at h
    rw [A.auxiliaryPolarization_comm y x,
      A.auxiliaryPolarization_self,
      A.auxiliaryPolarization_self] at h
    calc
      |A.auxiliaryPolarization x y| *
          |A.auxiliaryPolarization x y| ≤
          ‖x‖ ^ 2 * ‖y‖ ^ 2 := h
      _ = (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖) := by ring
  exact (le_abs_self (A.auxiliaryPolarization x y)).trans
    (nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg
        (A.norm_auxiliaryHilbertCarrier_nonneg x)
        (A.norm_auxiliaryHilbertCarrier_nonneg y)) hsq)

/-- The missing triangle inequality for the auxiliary norm, derived from the
inner-product core's Cauchy--Schwarz theorem. -/
theorem norm_auxiliaryHilbertCarrier_triangle
    (A : XBallTheoryModel.{u})
    (x y : A.AuxiliaryHilbertCarrier) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq
    (add_nonneg
      (A.norm_auxiliaryHilbertCarrier_nonneg x)
      (A.norm_auxiliaryHilbertCarrier_nonneg y))
  calc
    ‖x + y‖ * ‖x + y‖ =
        A.auxiliaryPolarization (x + y) (x + y) := by
      rw [A.auxiliaryPolarization_self, pow_two]
    _ = A.auxiliaryPolarization x x +
          A.auxiliaryPolarization x y +
          A.auxiliaryPolarization y x +
          A.auxiliaryPolarization y y := by
      rw [A.auxiliaryPolarization_add_left,
        A.auxiliaryPolarization_add_right,
        A.auxiliaryPolarization_add_right]
      ring
    _ ≤ (‖x‖ + ‖y‖) * (‖x‖ + ‖y‖) := by
      rw [A.auxiliaryPolarization_self,
        A.auxiliaryPolarization_self,
        A.auxiliaryPolarization_comm y x]
      have hxy := A.auxiliaryPolarization_le_norm_mul_norm x y
      nlinarith

/-- The minimal normed-space axioms for the auxiliary norm. The triangle field
is the theorem derived above from the inner-product core. -/
@[implicit_reducible]
noncomputable def auxiliaryNormedSpaceCore
    (A : XBallTheoryModel.{u}) :
    NormedSpace.Core ℝ A.AuxiliaryHilbertCarrier where
  norm_nonneg := A.norm_auxiliaryHilbertCarrier_nonneg
  norm_smul := A.norm_auxiliaryHilbertCarrier_smul
  norm_triangle := A.norm_auxiliaryHilbertCarrier_triangle
  norm_eq_zero_iff := A.norm_auxiliaryHilbertCarrier_eq_zero_iff

/-- The reconstructed auxiliary norm is now a genuine normed additive-group
structure. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    NormedAddCommGroup A.AuxiliaryHilbertCarrier :=
  NormedAddCommGroup.ofCore A.auxiliaryNormedSpaceCore

/-- The transported real module and reconstructed auxiliary norm form a
normed real vector space. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    NormedSpace ℝ A.AuxiliaryHilbertCarrier :=
  NormedSpace.ofCore A.auxiliaryNormedSpaceCore

/-- The auxiliary polarization is the inner product inducing the reconstructed
auxiliary norm. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    InnerProductSpace ℝ A.AuxiliaryHilbertCarrier where
  inner := A.auxiliaryPolarization
  norm_sq_eq_re_inner x := by
    simp
  conj_inner_symm x y := by
    simpa using A.auxiliaryPolarization_comm y x
  add_left x y z := A.auxiliaryPolarization_add_left x y z
  smul_left x y r := by
    simpa using A.auxiliaryPolarization_smul_left r x y

/-- The auxiliary Hilbert norm and the original reconstructed Banach norm are
continuously linearly equivalent with the paper's exact constants. -/
noncomputable def auxiliaryHilbertContinuousLinearEquiv
    (A : XBallTheoryModel.{u}) :
    A.AuxiliaryHilbertCarrier ≃L[ℝ] A.CompletedDirectedPoint :=
  A.auxiliaryHilbertCarrierLinearEquiv.toContinuousLinearEquivOfBounds
    (Real.sqrt 3) 1
    (fun x ↦ A.original_norm_le_sqrtThree_mul_auxiliaryHilbertCarrier x)
    (fun x ↦ by
      have h := A.norm_auxiliaryHilbertCarrier_le_original
        (A.auxiliaryHilbertCarrierLinearEquiv.symm x)
      rw [one_mul]
      calc
        ‖A.auxiliaryHilbertCarrierLinearEquiv.symm x‖ ≤
            ‖AuxiliaryHilbertCarrier.toCompletedDirectedPoint
              (A.auxiliaryHilbertCarrierLinearEquiv.symm x)‖ := h
        _ = ‖x‖ := by
          congr 1)

/-- Completeness transfers from the original Banach completion through the
continuous linear equivalence. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    CompleteSpace A.AuxiliaryHilbertCarrier :=
  (completeSpace_congr
    A.auxiliaryHilbertContinuousLinearEquiv.isUniformEmbedding).mpr
      inferInstance

/-- Sortwise separability of the typed ball model also transfers to the
auxiliary Hilbert norm. -/
theorem auxiliaryHilbertCarrier_separableSpace
    (A : XBallTheoryModel.{u})
    (hseparable : ∀ radius : ℚ≥0,
      IsSeparable (Set.univ : Set (A.model.Ball radius))) :
    SeparableSpace A.AuxiliaryHilbertCarrier := by
  letI : SeparableSpace A.CompletedDirectedPoint :=
    A.completedDirectedPoint_separableSpace hseparable
  exact
    A.auxiliaryHilbertContinuousLinearEquiv.symm.surjective.denseRange.separableSpace
      A.auxiliaryHilbertContinuousLinearEquiv.symm.continuous

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
