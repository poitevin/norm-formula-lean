import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.AuxiliaryHilbert

/-!
# Canonical maps from ball sorts into the completion

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-! ## Canonical maps from the typed ball sorts into the completion -/

/-- The canonical map from one rational-radius sort into the reconstructed
completed one-sorted carrier. -/
def ballToCompletedDirectedPoint (A : XBallTheoryModel.{u}) (radius : ℚ≥0) :
    A.model.Ball radius → A.CompletedDirectedPoint := fun x ↦
  A.toCompletedDirectedPoint
    (A.toSeparatedDirectedPoint ⟨radius, x⟩)

/-- The typed-sort metric and reconstructed metric differ by exactly the
language normalization used in the directed union. -/
theorem dist_ballToCompletedDirectedPoint
    (A : XBallTheoryModel.{u}) (radius : ℚ≥0)
    (x y : A.model.Ball radius) :
    dist (A.ballToCompletedDirectedPoint radius x)
        (A.ballToCompletedDirectedPoint radius y) =
      rationalBallMetricBound radius *
        (dist x y / A.model.sortBound radius) := by
  rw [ballToCompletedDirectedPoint, ballToCompletedDirectedPoint,
    A.dist_toCompletedDirectedPoint, A.dist_toSeparatedDirectedPoint,
    A.directedDistance_sameRadius]

/-- Radius inclusions do not change the reconstructed completed point. -/
theorem ballToCompletedDirectedPoint_inclusion
    (A : XBallTheoryModel.{u}) {r s : ℚ≥0} (h : r ≤ s)
    (x : A.model.Ball r) :
    A.ballToCompletedDirectedPoint s (A.model.inclusion h x) =
      A.ballToCompletedDirectedPoint r x := by
  unfold ballToCompletedDirectedPoint
  rw [A.toSeparatedDirectedPoint_inclusion]

/-- Every typed zero maps to the completed zero. -/
@[simp] theorem ballToCompletedDirectedPoint_zero
    (A : XBallTheoryModel.{u}) (radius : ℚ≥0) :
    A.ballToCompletedDirectedPoint radius (A.model.zero radius) = 0 := by
  unfold ballToCompletedDirectedPoint
  rw [A.toSeparatedDirectedPoint_zero]
  exact UniformSpace.Completion.coe_zero

/-- Every point from the radius-`r` sort lands in the reconstructed closed
ball of metric radius `rationalBallMetricBound r`. -/
theorem dist_ballToCompletedDirectedPoint_zero_le
    (A : XBallTheoryModel.{u}) (radius : ℚ≥0)
    (x : A.model.Ball radius) :
    dist (A.ballToCompletedDirectedPoint radius x) 0 ≤
      rationalBallMetricBound radius := by
  rw [← A.ballToCompletedDirectedPoint_zero radius,
    A.dist_ballToCompletedDirectedPoint]
  calc
    rationalBallMetricBound radius *
        (dist x (A.model.zero radius) / A.model.sortBound radius) ≤
      rationalBallMetricBound radius * 1 :=
        mul_le_mul_of_nonneg_left
          ((div_le_one (A.model.sortBound_pos radius)).2
            (A.model.dist_le_sortBound radius x (A.model.zero radius)))
          (rationalBallMetricBound_pos radius).le
    _ = rationalBallMetricBound radius := mul_one _

/-- The canonical typed-sort maps preserve negation. -/
@[simp] theorem ballToCompletedDirectedPoint_neg
    (A : XBallTheoryModel.{u}) (radius : ℚ≥0)
    (x : A.model.Ball radius) :
    A.ballToCompletedDirectedPoint radius (A.model.neg radius x) =
      -A.ballToCompletedDirectedPoint radius x := by
  unfold ballToCompletedDirectedPoint
  change A.toCompletedDirectedPoint
      (A.toSeparatedDirectedPoint (A.directedNeg ⟨radius, x⟩)) =
    -A.toCompletedDirectedPoint (A.toSeparatedDirectedPoint ⟨radius, x⟩)
  rw [← A.separatedNeg_toSeparatedDirectedPoint]
  exact UniformSpace.Completion.coe_neg
    (A.toSeparatedDirectedPoint ⟨radius, x⟩)

/-- The canonical typed-sort maps preserve binary addition, including its
exact output radius. -/
@[simp] theorem ballToCompletedDirectedPoint_add
    (A : XBallTheoryModel.{u}) (r s : ℚ≥0)
    (x : A.model.Ball r) (y : A.model.Ball s) :
    A.ballToCompletedDirectedPoint (r + s) (A.model.add r s (x, y)) =
      A.ballToCompletedDirectedPoint r x +
        A.ballToCompletedDirectedPoint s y := by
  unfold ballToCompletedDirectedPoint
  change A.toCompletedDirectedPoint
      (A.toSeparatedDirectedPoint (A.directedAdd ⟨r, x⟩ ⟨s, y⟩)) =
    A.toCompletedDirectedPoint (A.toSeparatedDirectedPoint ⟨r, x⟩) +
      A.toCompletedDirectedPoint (A.toSeparatedDirectedPoint ⟨s, y⟩)
  rw [← A.separatedAdd_toSeparatedDirectedPoint]
  exact UniformSpace.Completion.coe_add
    (A.toSeparatedDirectedPoint ⟨r, x⟩)
    (A.toSeparatedDirectedPoint ⟨s, y⟩)

/-- The canonical typed-sort maps preserve every rational scalar action and
its exact output radius. -/
@[simp] theorem ballToCompletedDirectedPoint_smul
    (A : XBallTheoryModel.{u}) (q : ℚ) (radius : ℚ≥0)
    (x : A.model.Ball radius) :
    A.ballToCompletedDirectedPoint (q.nnabs * radius)
        (A.model.smul q radius x) =
      q • A.ballToCompletedDirectedPoint radius x := by
  unfold ballToCompletedDirectedPoint
  change A.toCompletedDirectedPoint
      (A.toSeparatedDirectedPoint (A.directedSmul q ⟨radius, x⟩)) =
    q • A.toCompletedDirectedPoint
      (A.toSeparatedDirectedPoint ⟨radius, x⟩)
  rw [← A.separatedSmul_toSeparatedDirectedPoint]
  exact UniformSpace.Completion.coe_smul q
    (A.toSeparatedDirectedPoint ⟨radius, x⟩)

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
