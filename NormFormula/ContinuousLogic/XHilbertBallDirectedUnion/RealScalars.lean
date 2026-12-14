import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.Completion

/-!
# Extension to real scalars

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-! ## Continuous extension of rational scalars -/

/-- For a fixed completed vector, its rational-scalar orbit is Lipschitz as a
function of the scalar. -/
theorem completedRationalSmul_lipschitzWith
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    LipschitzWith ‖x‖₊ (fun q : ℚ ↦ q • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro q p
  rw [dist_eq_norm, ← sub_smul, A.norm_completedSmul, dist_eq_norm]
  simp only [coe_nnnorm]
  exact le_of_eq (mul_comm _ _)

/-- Real scalar multiplication, defined as the unique continuous extension of
the rational scalar orbit along the dense embedding `ℚ → ℝ`. -/
def completedRealSmul (A : XBallTheoryModel.{u})
    (r : ℝ) (x : A.CompletedDirectedPoint) : A.CompletedDirectedPoint :=
  Rat.isDenseEmbedding_coe_real.extend (fun q : ℚ ↦ q • x) r

/-- The extended real-scalar orbit remains uniformly continuous in its scalar
argument. -/
theorem completedRealSmul_uniformContinuous
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    UniformContinuous (fun r : ℝ ↦ A.completedRealSmul r x) := by
  unfold completedRealSmul
  exact uniformContinuous_uniformly_extend
    Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast
    (A.completedRationalSmul_lipschitzWith x).uniformContinuous

/-- The real extension agrees exactly with the original rational action on
the dense rational subfield. -/
theorem completedRealSmul_ratCast
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.CompletedDirectedPoint) :
    A.completedRealSmul (q : ℝ) x = q • x := by
  unfold completedRealSmul
  exact Rat.isDenseEmbedding_coe_real.extend_eq
    (A.completedRationalSmul_lipschitzWith x).continuous q

/-- The canonical real scalar operation on the reconstructed completion. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    SMul ℝ A.CompletedDirectedPoint where
  smul := A.completedRealSmul

/-- Real scalar multiplication restricts to the pre-existing rational module
action. -/
@[simp] theorem real_smul_ratCast
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.CompletedDirectedPoint) :
    (q : ℝ) • x = q • x :=
  A.completedRealSmul_ratCast q x

/-- For every fixed completed vector, the installed real scalar action is
uniformly continuous in the scalar. -/
theorem realSmul_uniformContinuous_fixed
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    UniformContinuous (fun r : ℝ ↦ r • x) :=
  A.completedRealSmul_uniformContinuous x

/-- Extended real scalar multiplication distributes over vector addition. -/
theorem completedRealSmul_add
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x y : A.CompletedDirectedPoint) :
    r • (x + y) = r • x + r • y := by
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      (A.realSmul_uniformContinuous_fixed (x + y)).continuous
      ((A.realSmul_uniformContinuous_fixed x).continuous.add
        (A.realSmul_uniformContinuous_fixed y).continuous)) ?_
  intro q
  rw [A.real_smul_ratCast, A.real_smul_ratCast, A.real_smul_ratCast]
  exact smul_add q x y

/-- Extended real scalar multiplication distributes over scalar addition. -/
theorem completedRealAdd_smul
    (A : XBallTheoryModel.{u}) (r s : ℝ)
    (x : A.CompletedDirectedPoint) :
    (r + s) • x = r • x + s • x := by
  refine Rat.denseRange_cast.induction_on₂
    (isClosed_eq
      ((A.realSmul_uniformContinuous_fixed x).continuous.comp
        (continuous_fst.add continuous_snd))
      (((A.realSmul_uniformContinuous_fixed x).continuous.comp continuous_fst).add
        ((A.realSmul_uniformContinuous_fixed x).continuous.comp continuous_snd))) ?_ r s
  intro q p
  rw [← Rat.cast_add, A.real_smul_ratCast,
    A.real_smul_ratCast, A.real_smul_ratCast]
  exact add_smul q p x

/-- Multiplication first by a real scalar and then by a rational scalar agrees
with multiplication by their product. -/
theorem ratCast_mul_completedRealSmul
    (A : XBallTheoryModel.{u}) (q : ℚ) (r : ℝ)
    (x : A.CompletedDirectedPoint) :
    ((q : ℝ) * r) • x = q • (r • x) := by
  have hq : Continuous (fun y : A.CompletedDirectedPoint ↦ q • y) := by
    simpa only [A.completedSmul_eq_smul] using
      (A.completedSmul_lipschitzWith q).continuous
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      ((A.realSmul_uniformContinuous_fixed x).continuous.comp
        (continuous_const.mul continuous_id))
      (hq.comp (A.realSmul_uniformContinuous_fixed x).continuous)) ?_
  intro p
  rw [← Rat.cast_mul, A.real_smul_ratCast, A.real_smul_ratCast]
  exact mul_smul q p x

/-- Extended real scalar multiplication is associative. -/
theorem completedRealMul_smul
    (A : XBallTheoryModel.{u}) (r s : ℝ)
    (x : A.CompletedDirectedPoint) :
    (r * s) • x = r • (s • x) := by
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      ((A.realSmul_uniformContinuous_fixed x).continuous.comp
        (continuous_id.mul continuous_const))
      (A.realSmul_uniformContinuous_fixed (s • x)).continuous) ?_
  intro q
  rw [A.real_smul_ratCast]
  exact A.ratCast_mul_completedRealSmul q s x

/-- Scalar multiplication by real one is the identity. -/
theorem completedRealOne_smul
    (A : XBallTheoryModel.{u}) (x : A.CompletedDirectedPoint) :
    (1 : ℝ) • x = x := by
  simpa using A.real_smul_ratCast 1 x

/-- The completed reconstruction is canonically a real vector space. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    Module ℝ A.CompletedDirectedPoint :=
  Module.ofMinimalAxioms
    (fun r x y ↦ A.completedRealSmul_add r x y)
    (fun r s x ↦ A.completedRealAdd_smul r s x)
    (fun r s x ↦ A.completedRealMul_smul r s x)
    (fun x ↦ A.completedRealOne_smul x)

/-- The continuously extended real action scales the reconstructed norm
exactly.  The identity is extended from the dense rational subfield. -/
theorem norm_completedRealSmul
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x : A.CompletedDirectedPoint) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := by
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      (A.realSmul_uniformContinuous_fixed x).continuous.norm
      (continuous_norm.mul continuous_const)) ?_
  intro q
  rw [A.real_smul_ratCast, A.norm_completedSmul, Rat.norm_cast_real]

/-- The reconstructed completion is canonically a real normed space.  Since
the underlying metric completion is already complete, this is the desired
real Banach carrier. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    NormedSpace ℝ A.CompletedDirectedPoint where
  norm_smul_le r x := (A.norm_completedRealSmul r x).le

/-- Rational homogeneity and continuity extend the completed auxiliary
Hilbert value to exact homogeneity under every real scalar. -/
theorem completedHilbertValue_smul_real
    (A : XBallTheoryModel.{u}) (r : ℝ)
    (x : A.CompletedDirectedPoint) :
    A.completedHilbertValue (r • x) =
      ‖r‖ * A.completedHilbertValue x := by
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq
      (A.completedHilbertValue_uniformContinuous.continuous.comp
        (A.realSmul_uniformContinuous_fixed x).continuous)
      (continuous_norm.mul continuous_const)) ?_
  intro q
  rw [A.real_smul_ratCast, A.completedHilbertValue_smul_rat]
  congr 1
  rw [Real.norm_eq_abs]
  norm_cast

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
