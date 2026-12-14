import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.RationalModule

/-!
# Metric completion and the completed norm

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-! ## Metric completion of the reconstructed rational module -/

/-- The complete one-sorted metric carrier reconstructed from all rational
ball sorts. Algebraic operations will be extended to this carrier after their
uniform-continuity estimates have been established. -/
abbrev CompletedDirectedPoint (A : XBallTheoryModel.{u}) :=
  UniformSpace.Completion A.SeparatedDirectedPoint

/-- Canonical embedding of the separated directed union into its metric
completion. -/
def toCompletedDirectedPoint (A : XBallTheoryModel.{u}) :
    A.SeparatedDirectedPoint → A.CompletedDirectedPoint :=
  fun x ↦ (x : UniformSpace.Completion A.SeparatedDirectedPoint)

/-- The canonical embedding into the completed reconstruction is an
isometry. -/
theorem toCompletedDirectedPoint_isometry (A : XBallTheoryModel.{u}) :
    Isometry A.toCompletedDirectedPoint :=
  UniformSpace.Completion.coe_isometry

@[simp] theorem dist_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (x y : A.SeparatedDirectedPoint) :
    dist (A.toCompletedDirectedPoint x) (A.toCompletedDirectedPoint y) =
      dist x y :=
  A.toCompletedDirectedPoint_isometry.dist_eq x y

/-- The auxiliary Hilbert value extended uniquely to the completed
reconstruction. -/
def completedHilbertValue (A : XBallTheoryModel.{u}) :
    A.CompletedDirectedPoint → ℝ :=
  UniformSpace.Completion.extension A.separatedHilbertValue

/-- The completed Hilbert value agrees exactly with the descended value on
the canonical dense image. -/
@[simp] theorem completedHilbertValue_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    A.completedHilbertValue (A.toCompletedDirectedPoint x) =
      A.separatedHilbertValue x := by
  exact UniformSpace.Completion.extension_coe
    A.separatedHilbertValue_uniformContinuous x

/-- The completed auxiliary Hilbert value retains the sharp Lipschitz
constant. -/
theorem completedHilbertValue_lipschitzWith
    (A : XBallTheoryModel.{u}) :
    LipschitzWith 1 A.completedHilbertValue :=
  A.separatedHilbertValue_lipschitzWith.completion_extension

theorem completedHilbertValue_uniformContinuous
    (A : XBallTheoryModel.{u}) :
    UniformContinuous A.completedHilbertValue :=
  A.completedHilbertValue_lipschitzWith.uniformContinuous

theorem completedHilbertValue_nonneg
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    0 ≤ A.completedHilbertValue x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le continuous_const
      A.completedHilbertValue_uniformContinuous.continuous) ?_
  intro y
  change 0 ≤ A.completedHilbertValue (A.toCompletedDirectedPoint y)
  rw [A.completedHilbertValue_toCompletedDirectedPoint]
  exact A.separatedHilbertValue_nonneg y

/-- The separated directed union is dense in the completed reconstruction. -/
theorem denseRange_toCompletedDirectedPoint (A : XBallTheoryModel.{u}) :
    DenseRange A.toCompletedDirectedPoint :=
  UniformSpace.Completion.denseRange_coe

/-- The reconstructed completed carrier is complete. -/
theorem completedDirectedPoint_completeSpace (A : XBallTheoryModel.{u}) :
    CompleteSpace A.CompletedDirectedPoint :=
  inferInstance

/-- Sortwise separability of the typed ball model implies separability of
the metric-separated directed union.  A countable dense family is obtained
by taking one dense sequence in every rational-radius sort. -/
theorem separatedDirectedPoint_separableSpace
    (A : XBallTheoryModel.{u})
    (hseparable : ∀ radius : ℚ≥0,
      IsSeparable (Set.univ : Set (A.model.Ball radius))) :
    SeparableSpace A.SeparatedDirectedPoint := by
  letI (radius : ℚ≥0) : SeparableSpace (A.model.Ball radius) :=
    TopologicalSpace.isSeparable_univ_iff.mp (hseparable radius)
  let densePoints : ℚ≥0 × ℕ → A.SeparatedDirectedPoint := fun index ↦
    A.toSeparatedDirectedPoint
      ⟨index.1, TopologicalSpace.denseSeq (A.model.Ball index.1) index.2⟩
  apply SeparableSpace.of_denseRange densePoints
  rw [Metric.denseRange_iff]
  intro point
  refine Quotient.inductionOn' point ?_
  rintro ⟨radius, x⟩ ε hε
  let scale : ℝ :=
    rationalBallMetricBound radius / A.model.sortBound radius
  have hscale : 0 < scale :=
    div_pos (rationalBallMetricBound_pos radius)
      (A.model.sortBound_pos radius)
  obtain ⟨n, hn⟩ :=
    (TopologicalSpace.denseRange_denseSeq (A.model.Ball radius)).exists_dist_lt
      x (div_pos hε hscale)
  refine ⟨(radius, n), ?_⟩
  change dist
      (A.toSeparatedDirectedPoint ⟨radius, x⟩)
      (A.toSeparatedDirectedPoint
        ⟨radius, TopologicalSpace.denseSeq (A.model.Ball radius) n⟩) < ε
  rw [A.dist_toSeparatedDirectedPoint, A.directedDistance_sameRadius]
  rw [show rationalBallMetricBound radius *
      (dist x (TopologicalSpace.denseSeq (A.model.Ball radius) n) /
        A.model.sortBound radius) =
      scale * dist x
        (TopologicalSpace.denseSeq (A.model.Ball radius) n) by
    unfold scale
    ring]
  exact (lt_div_iff₀' hscale).mp hn

/-- The completion of the reconstructed directed union is separable whenever
all typed radius sorts are separable. -/
theorem completedDirectedPoint_separableSpace
    (A : XBallTheoryModel.{u})
    (hseparable : ∀ radius : ℚ≥0,
      IsSeparable (Set.univ : Set (A.model.Ball radius))) :
    SeparableSpace A.CompletedDirectedPoint := by
  letI : SeparableSpace A.SeparatedDirectedPoint :=
    A.separatedDirectedPoint_separableSpace hseparable
  infer_instance

/-- The distinguished zero in the completed reconstruction.  This is the
canonical image of the separated zero and agrees definitionally with the
zero operation that Mathlib installs on a completion. -/
def completedZero (A : XBallTheoryModel.{u}) : A.CompletedDirectedPoint :=
  A.toCompletedDirectedPoint A.separatedZero

@[simp] theorem completedZero_eq_zero (A : XBallTheoryModel.{u}) :
    A.completedZero = 0 :=
  rfl

/-- Negation on the separated reconstruction is uniformly continuous.  It
is the already-controlled scalar map for the rational scalar `-1`. -/
theorem separatedNeg_uniformContinuous (A : XBallTheoryModel.{u}) :
    UniformContinuous A.separatedNeg := by
  have hfun : A.separatedNeg = A.separatedSmul (-1) := by
    funext x
    change -x = (-1 : ℚ) • x
    exact (neg_one_smul ℚ x).symm
  rw [hfun]
  exact A.separatedSmul_uniformContinuous (-1)

/-- The transferred additive laws and metric estimates make the separated
reconstruction a uniform additive group.  This is the sole topological
certificate needed by Mathlib to transport the `AddCommGroup` structure to
the completion. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    IsUniformAddGroup A.SeparatedDirectedPoint :=
  IsUniformAddGroup.mk' A.separatedAdd_uniformContinuous₂
    A.separatedNeg_uniformContinuous

/-- Every fixed rational scalar acts uniformly continuously on the separated
reconstruction.  Together with the already installed `Module ℚ` structure,
this lets Mathlib transport the full rational module structure to the
completion. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    UniformContinuousConstSMul ℚ A.SeparatedDirectedPoint where
  uniformContinuous_const_smul := A.separatedSmul_uniformContinuous

/-- Negation extended uniformly continuously to the completed
reconstruction. -/
def completedNeg (A : XBallTheoryModel.{u}) :
    A.CompletedDirectedPoint → A.CompletedDirectedPoint :=
  UniformSpace.Completion.map A.separatedNeg

/-- The explicit completed negation agrees with Mathlib's canonical
completion negation. -/
@[simp] theorem completedNeg_eq_neg (A : XBallTheoryModel.{u})
    (x : A.CompletedDirectedPoint) :
    A.completedNeg x = -x :=
  rfl

/-- Completed negation agrees exactly with descended negation on the dense
canonical image. -/
@[simp] theorem completedNeg_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    A.completedNeg (A.toCompletedDirectedPoint x) =
      A.toCompletedDirectedPoint (A.separatedNeg x) := by
  exact UniformSpace.Completion.map_coe A.separatedNeg_uniformContinuous x

/-- Completed negation remains uniformly continuous. -/
theorem completedNeg_uniformContinuous (A : XBallTheoryModel.{u}) :
    UniformContinuous A.completedNeg :=
  UniformSpace.Completion.uniformContinuous_map

/-- Addition extended jointly and uniformly continuously to the completed
reconstruction. -/
def completedAdd (A : XBallTheoryModel.{u}) :
    A.CompletedDirectedPoint → A.CompletedDirectedPoint →
      A.CompletedDirectedPoint :=
  UniformSpace.Completion.map₂ A.separatedAdd

/-- The explicit completed addition agrees with Mathlib's canonical
completion addition. -/
@[simp] theorem completedAdd_eq_add (A : XBallTheoryModel.{u})
    (x y : A.CompletedDirectedPoint) :
    A.completedAdd x y = x + y :=
  rfl

/-- Completed addition agrees exactly with descended addition on the dense
canonical image. -/
@[simp] theorem completedAdd_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (x y : A.SeparatedDirectedPoint) :
    A.completedAdd (A.toCompletedDirectedPoint x)
        (A.toCompletedDirectedPoint y) =
      A.toCompletedDirectedPoint (A.separatedAdd x y) := by
  exact UniformSpace.Completion.map₂_coe_coe
    x y A.separatedAdd A.separatedAdd_uniformContinuous₂

/-- Completed addition remains jointly uniformly continuous. -/
theorem completedAdd_uniformContinuous₂ (A : XBallTheoryModel.{u}) :
    UniformContinuous₂ A.completedAdd :=
  UniformSpace.Completion.uniformContinuous_map₂ A.separatedAdd

/-- Multiplication by a fixed rational scalar, extended to the completed
reconstruction. -/
def completedSmul (A : XBallTheoryModel.{u}) (q : ℚ) :
    A.CompletedDirectedPoint → A.CompletedDirectedPoint :=
  UniformSpace.Completion.map (A.separatedSmul q)

/-- The explicit fixed-scalar completion map is definitionally the scalar
action of the canonical completed rational module. -/
@[simp] theorem completedSmul_eq_smul (A : XBallTheoryModel.{u})
    (q : ℚ) (x : A.CompletedDirectedPoint) :
    A.completedSmul q x = q • x :=
  rfl

/-- Completed scalar multiplication agrees exactly with the descended scalar
map on the canonical dense image. -/
@[simp] theorem completedSmul_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.completedSmul q (A.toCompletedDirectedPoint x) =
      A.toCompletedDirectedPoint (A.separatedSmul q x) := by
  exact UniformSpace.Completion.map_coe
    (A.separatedSmul_uniformContinuous q) x

/-- Every completed fixed-scalar map is uniformly continuous. -/
theorem completedSmul_uniformContinuous
    (A : XBallTheoryModel.{u}) (q : ℚ) :
    UniformContinuous (A.completedSmul q) :=
  UniformSpace.Completion.uniformContinuous_map

/-- The completed auxiliary Hilbert value is exactly homogeneous under every
rational scalar. -/
theorem completedHilbertValue_smul_rat
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.CompletedDirectedPoint) :
    A.completedHilbertValue (q • x) =
      (q.nnabs : ℝ) * A.completedHilbertValue x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq
      (A.completedHilbertValue_uniformContinuous.continuous.comp
        (A.completedSmul_uniformContinuous q).continuous)
      (continuous_const.mul
        A.completedHilbertValue_uniformContinuous.continuous)) ?_
  intro y
  change A.completedHilbertValue
      (A.completedSmul q (A.toCompletedDirectedPoint y)) =
    (q.nnabs : ℝ) *
      A.completedHilbertValue (A.toCompletedDirectedPoint y)
  rw [A.completedSmul_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint]
  exact A.separatedHilbertValue_smul q y

/-- The syntax-transferred parallelogram identity extends from the dense
separated union to the completed auxiliary Hilbert value. -/
theorem completedHilbertValue_parallelogram
    (A : XBallTheoryModel.{u}) (x y : A.CompletedDirectedPoint) :
    A.completedHilbertValue (x + y) ^ 2 +
        A.completedHilbertValue (x - y) ^ 2 =
      2 * (A.completedHilbertValue x ^ 2 +
        A.completedHilbertValue y ^ 2) := by
  let hH : Continuous A.completedHilbertValue :=
    A.completedHilbertValue_uniformContinuous.continuous
  refine UniformSpace.Completion.induction_on₂ x y
    (isClosed_eq
      (((hH.comp (continuous_fst.add continuous_snd)).pow 2).add
        ((hH.comp (continuous_fst.sub continuous_snd)).pow 2))
      (continuous_const.mul
        (((hH.comp continuous_fst).pow 2).add
          ((hH.comp continuous_snd).pow 2)))) ?_
  intro x y
  rw [sub_eq_add_neg,
    ← A.completedAdd_eq_add, ← A.completedNeg_eq_neg,
    ← A.completedAdd_eq_add]
  change A.completedHilbertValue
        (A.completedAdd
          (A.toCompletedDirectedPoint x)
          (A.toCompletedDirectedPoint y)) ^ 2 +
      A.completedHilbertValue
        (A.completedAdd
          (A.toCompletedDirectedPoint x)
          (A.completedNeg (A.toCompletedDirectedPoint y))) ^ 2 =
    2 *
      (A.completedHilbertValue (A.toCompletedDirectedPoint x) ^ 2 +
        A.completedHilbertValue (A.toCompletedDirectedPoint y) ^ 2)
  rw [A.completedAdd_toCompletedDirectedPoint,
    A.completedNeg_toCompletedDirectedPoint,
    A.completedAdd_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint]
  exact A.separatedHilbertValue_parallelogram x y

/-- Completion preserves the sharp `|q|` Lipschitz bound. -/
theorem completedSmul_lipschitzWith
    (A : XBallTheoryModel.{u}) (q : ℚ) :
    LipschitzWith (rationalSmulLipschitzConstant q) (A.completedSmul q) :=
  (A.separatedSmul_lipschitzWith q).completion_map

/-! ## The canonical completed norm -/

/-- Left translation preserves the completed metric exactly.  The equality
is transported from the dense separated union by three-variable completion
induction. -/
theorem dist_completedAdd_left (A : XBallTheoryModel.{u})
    (x y z : A.CompletedDirectedPoint) :
    dist (z + x) (z + y) = dist x y := by
  refine UniformSpace.Completion.induction_on₃ x y z
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x y z
  change dist
      (A.completedAdd (A.toCompletedDirectedPoint z)
        (A.toCompletedDirectedPoint x))
      (A.completedAdd (A.toCompletedDirectedPoint z)
        (A.toCompletedDirectedPoint y)) =
    dist (A.toCompletedDirectedPoint x) (A.toCompletedDirectedPoint y)
  rw [A.completedAdd_toCompletedDirectedPoint,
    A.completedAdd_toCompletedDirectedPoint,
    A.dist_toCompletedDirectedPoint, A.dist_toCompletedDirectedPoint]
  exact A.dist_separatedAdd_left x y z

/-- The completed norm is its translation-invariant distance from zero. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    Norm A.CompletedDirectedPoint where
  norm x := dist 0 x

/-- The reconstructed completed carrier is canonically a normed additive
commutative group, with its existing completion metric unchanged. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    NormedAddCommGroup A.CompletedDirectedPoint :=
  NormedAddCommGroup.ofAddDist (fun _ ↦ rfl)
    (fun x y z ↦ (A.dist_completedAdd_left x y z).ge)

/-- The reconstructed norm is definitionally distance from zero. -/
@[simp] theorem norm_completedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    ‖x‖ = dist 0 x :=
  rfl

/-- On the canonical dense image, the reconstructed norm is exactly the
separated distance from zero. -/
@[simp] theorem norm_toCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    ‖A.toCompletedDirectedPoint x‖ = dist x A.separatedZero := by
  rw [A.norm_completedDirectedPoint, ← A.completedZero_eq_zero]
  unfold completedZero
  rw [A.dist_toCompletedDirectedPoint, dist_comm]

/-- The completed auxiliary Hilbert value is bounded above by the
reconstructed norm. -/
theorem completedHilbertValue_le_norm
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    A.completedHilbertValue x ≤ ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le A.completedHilbertValue_uniformContinuous.continuous
      continuous_norm) ?_
  intro y
  change A.completedHilbertValue (A.toCompletedDirectedPoint y) ≤
    ‖A.toCompletedDirectedPoint y‖
  rw [A.completedHilbertValue_toCompletedDirectedPoint,
    A.norm_toCompletedDirectedPoint]
  exact A.separatedHilbertValue_le_dist_zero y

/-- The reconstructed norm is bounded above by `sqrt 3` times the completed
auxiliary Hilbert value. -/
theorem norm_le_sqrtThree_mul_completedHilbertValue
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    ‖x‖ ≤ Real.sqrt 3 * A.completedHilbertValue x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_le continuous_norm
      (continuous_const.mul
        A.completedHilbertValue_uniformContinuous.continuous)) ?_
  intro y
  change ‖A.toCompletedDirectedPoint y‖ ≤
    Real.sqrt 3 *
      A.completedHilbertValue (A.toCompletedDirectedPoint y)
  rw [A.norm_toCompletedDirectedPoint,
    A.completedHilbertValue_toCompletedDirectedPoint]
  exact A.dist_zero_le_sqrtThree_mul_separatedHilbertValue y

/-- Rational scalar multiplication satisfies the sharp norm upper bound on
the reconstructed completion.  The estimate is the completed form of the
typed ball language's exact `|q|` Lipschitz modulus. -/
theorem norm_completedSmul_le
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.CompletedDirectedPoint) :
    ‖q • x‖ ≤ ‖q‖ * ‖x‖ := by
  have h := (A.completedSmul_lipschitzWith q).dist_le_mul x 0
  rw [A.completedSmul_eq_smul, A.completedSmul_eq_smul, smul_zero] at h
  have hq : (rationalSmulLipschitzConstant q : ℝ) = ‖q‖ := by
    rw [coe_rationalSmulLipschitzConstant]
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    norm_cast
  rw [dist_zero_right, dist_zero_right, hq] at h
  exact h

/-- The reconstructed completion is canonically a normed rational vector
space.  Mathlib derives the reverse scalar inequality from the displayed
upper bound by applying it to the inverse of a nonzero scalar. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    NormedSpace ℚ A.CompletedDirectedPoint where
  norm_smul_le := A.norm_completedSmul_le

/-- Rational scalar multiplication scales the reconstructed norm exactly. -/
theorem norm_completedSmul
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.CompletedDirectedPoint) :
    ‖q • x‖ = ‖q‖ * ‖x‖ :=
  norm_smul q x

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
