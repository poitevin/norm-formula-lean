import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.AdditiveGroup

/-!
# The separated rational module and Hilbert identities

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-- The syntax-transferred auxiliary-Hilbert parallelogram identity on two
separated points represented in one common radius. -/
theorem separatedHilbertValue_parallelogram_sameRadius
    (A : XBallTheoryModel.{u}) (r : ℚ≥0)
    (x y : A.model.Ball r) :
    A.separatedHilbertValue
          (A.toSeparatedDirectedPoint ⟨r, x⟩ +
            A.toSeparatedDirectedPoint ⟨r, y⟩) ^ 2 +
        A.separatedHilbertValue
          (A.toSeparatedDirectedPoint ⟨r, x⟩ -
            A.toSeparatedDirectedPoint ⟨r, y⟩) ^ 2 =
      2 *
        (A.separatedHilbertValue
              (A.toSeparatedDirectedPoint ⟨r, x⟩) ^ 2 +
          A.separatedHilbertValue
              (A.toSeparatedDirectedPoint ⟨r, y⟩) ^ 2) := by
  have hpar := parallelogram_of_sameCompleteTheory
    A.model A.sameCompleteTheory r x y
  change rationalBallMetricBound (r + r) ^ 2 *
      (((A.model.predicate (.hilbert (r + r))
          (A.model.add r r (x, y)) : ℝ) ^ 2) +
        ((A.model.predicate (.hilbert (r + r))
          (A.model.add r r (x, A.model.neg r y)) : ℝ) ^ 2)) =
    2 * rationalBallMetricBound r ^ 2 *
      (((A.model.predicate (.hilbert r) x : ℝ) ^ 2) +
        ((A.model.predicate (.hilbert r) y : ℝ) ^ 2)) at hpar
  change A.separatedHilbertValue
        (A.separatedAdd
          (A.toSeparatedDirectedPoint ⟨r, x⟩)
          (A.toSeparatedDirectedPoint ⟨r, y⟩)) ^ 2 +
      A.separatedHilbertValue
        (A.separatedAdd
          (A.toSeparatedDirectedPoint ⟨r, x⟩)
          (A.separatedNeg
            (A.toSeparatedDirectedPoint ⟨r, y⟩))) ^ 2 =
    2 *
      (A.separatedHilbertValue
            (A.toSeparatedDirectedPoint ⟨r, x⟩) ^ 2 +
        A.separatedHilbertValue
            (A.toSeparatedDirectedPoint ⟨r, y⟩) ^ 2)
  rw [A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedNeg_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  change
    (rationalBallMetricBound (r + r) *
        (A.model.predicate (.hilbert (r + r))
          (A.model.add r r (x, y)) : ℝ)) ^ 2 +
      (rationalBallMetricBound (r + r) *
        (A.model.predicate (.hilbert (r + r))
          (A.model.add r r (x, A.model.neg r y)) : ℝ)) ^ 2 =
    2 *
      ((rationalBallMetricBound r *
          (A.model.predicate (.hilbert r) x : ℝ)) ^ 2 +
        (rationalBallMetricBound r *
          (A.model.predicate (.hilbert r) y : ℝ)) ^ 2)
  nlinarith

/-- The auxiliary-Hilbert parallelogram identity on the entire separated
directed union.  Arbitrary representatives are first included into one
common radius. -/
theorem separatedHilbertValue_parallelogram
    (A : XBallTheoryModel.{u}) (x y : A.SeparatedDirectedPoint) :
    A.separatedHilbertValue (x + y) ^ 2 +
        A.separatedHilbertValue (x - y) ^ 2 =
      2 * (A.separatedHilbertValue x ^ 2 +
        A.separatedHilbertValue y ^ 2) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨s, y⟩
  let target := r + s
  let hx : r ≤ target := le_add_of_nonneg_right (zero_le s)
  let hy : s ≤ target := le_add_of_nonneg_left (zero_le r)
  have hpar := A.separatedHilbertValue_parallelogram_sameRadius target
    (A.model.inclusion hx x) (A.model.inclusion hy y)
  rw [A.toSeparatedDirectedPoint_inclusion hx x,
    A.toSeparatedDirectedPoint_inclusion hy y] at hpar
  exact hpar

/-- Scalar multiplication by one is the identity after metric separation. -/
theorem separatedOne_smul (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedSmul 1 x = x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedSmul 1 (A.toSeparatedDirectedPoint ⟨r, x⟩) =
    A.toSeparatedDirectedPoint ⟨r, x⟩
  change A.toSeparatedDirectedPoint (A.directedSmul 1 ⟨r, x⟩) =
    A.toSeparatedDirectedPoint ⟨r, x⟩
  let target := oneSmulTarget r
  let hleft : (1 : ℚ).nnabs * r ≤ target :=
    le_add_of_nonneg_right (zero_le r)
  let hright : r ≤ target :=
    le_add_of_nonneg_left (zero_le ((1 : ℚ).nnabs * r))
  calc
    A.toSeparatedDirectedPoint (A.directedSmul 1 ⟨r, x⟩) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hleft (A.model.smul 1 r x)⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hleft
        (A.model.smul 1 r x)).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hright x⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_one_smul_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory r x
    _ = A.toSeparatedDirectedPoint ⟨r, x⟩ :=
      A.toSeparatedDirectedPoint_inclusion hright x

noncomputable instance (A : XBallTheoryModel.{u}) :
    SMul ℚ A.SeparatedDirectedPoint where
  smul := A.separatedSmul

@[simp] theorem separatedSmul_toSeparatedDirectedPoint
    (A : XBallTheoryModel.{u}) (q : ℚ) (x : A.DirectedPoint) :
    A.separatedSmul q (A.toSeparatedDirectedPoint x) =
      A.toSeparatedDirectedPoint (A.directedSmul q x) :=
  rfl

/-- The descended auxiliary Hilbert value is exactly homogeneous under the
canonical rational scalar action. -/
theorem separatedHilbertValue_smul
    (A : XBallTheoryModel.{u}) (q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.separatedHilbertValue (q • x) =
      (q.nnabs : ℝ) * A.separatedHilbertValue x := by
  refine Quotient.inductionOn' x ?_
  intro representative
  change A.separatedHilbertValue
      (A.separatedSmul q
        (A.toSeparatedDirectedPoint representative)) =
    (q.nnabs : ℝ) *
      A.separatedHilbertValue
        (A.toSeparatedDirectedPoint representative)
  rw [A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedHilbertValue_toSeparatedDirectedPoint,
    A.separatedHilbertValue_toSeparatedDirectedPoint]
  exact A.directedHilbertValue_smul q representative

/-- The fixed-scalar metric bound for representatives in one source radius. -/
theorem dist_separatedSmul_sameRadius_le (A : XBallTheoryModel.{u})
    (q : ℚ) (r : ℚ≥0) (x y : A.model.Ball r) :
    dist
        (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨r, x⟩))
        (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨r, y⟩)) ≤
      (q.nnabs : ℝ) *
        dist (A.toSeparatedDirectedPoint ⟨r, x⟩)
          (A.toSeparatedDirectedPoint ⟨r, y⟩) := by
  rw [A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.dist_toSeparatedDirectedPoint,
    A.dist_toSeparatedDirectedPoint]
  change A.directedDistance
      ⟨q.nnabs * r, A.model.smul q r x⟩
      ⟨q.nnabs * r, A.model.smul q r y⟩ ≤
    (q.nnabs : ℝ) * A.directedDistance ⟨r, x⟩ ⟨r, y⟩
  rw [A.directedDistance_sameRadius, A.directedDistance_sameRadius]
  exact smul_rescaledDistance_le_of_sameCompleteTheory
    A.model A.sameCompleteTheory q r x y

/-- Every fixed rational scalar map satisfies its sharp metric bound on the
entire separated directed union. -/
theorem dist_separatedSmul_le (A : XBallTheoryModel.{u})
    (q : ℚ) (x y : A.SeparatedDirectedPoint) :
    dist (A.separatedSmul q x) (A.separatedSmul q y) ≤
      (q.nnabs : ℝ) * dist x y := by
  refine Quotient.inductionOn' x ?_
  intro xRepresentative
  refine Quotient.inductionOn' y ?_
  intro yRepresentative
  rcases xRepresentative with ⟨r, x⟩
  rcases yRepresentative with ⟨s, y⟩
  let target := r + s
  let hx : r ≤ target := le_add_of_nonneg_right (zero_le s)
  let hy : s ≤ target := le_add_of_nonneg_left (zero_le r)
  change dist
      (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨r, x⟩))
      (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨s, y⟩)) ≤
    (q.nnabs : ℝ) *
      dist (A.toSeparatedDirectedPoint ⟨r, x⟩)
        (A.toSeparatedDirectedPoint ⟨s, y⟩)
  rw [← A.toSeparatedDirectedPoint_inclusion hx x,
    ← A.toSeparatedDirectedPoint_inclusion hy y]
  exact A.dist_separatedSmul_sameRadius_le q target
    (A.model.inclusion hx x) (A.model.inclusion hy y)

/-- The nonnegative-real Lipschitz constant corresponding to `|q|`. -/
def rationalSmulLipschitzConstant (q : ℚ) : NNReal :=
  ⟨(q.nnabs : ℝ), NNRat.cast_nonneg q.nnabs⟩

@[simp] theorem coe_rationalSmulLipschitzConstant (q : ℚ) :
    (rationalSmulLipschitzConstant q : ℝ) = (q.nnabs : ℝ) :=
  rfl

/-- Multiplication by `q` on the separated union is `|q|`-Lipschitz. -/
theorem separatedSmul_lipschitzWith (A : XBallTheoryModel.{u}) (q : ℚ) :
    LipschitzWith (rationalSmulLipschitzConstant q) (A.separatedSmul q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using A.dist_separatedSmul_le q x y

theorem separatedSmul_uniformContinuous (A : XBallTheoryModel.{u}) (q : ℚ) :
    UniformContinuous (A.separatedSmul q) :=
  (A.separatedSmul_lipschitzWith q).uniformContinuous

/-- Rational scalar multiplication composes multiplicatively after metric
separation. -/
theorem separatedMul_smul (A : XBallTheoryModel.{u})
    (q p : ℚ) (x : A.SeparatedDirectedPoint) :
    A.separatedSmul (q * p) x =
      A.separatedSmul q (A.separatedSmul p x) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedSmul (q * p) (A.toSeparatedDirectedPoint ⟨r, x⟩) =
    A.separatedSmul q
      (A.separatedSmul p (A.toSeparatedDirectedPoint ⟨r, x⟩))
  rw [A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint]
  let target := mulSmulTarget q p r
  let hleft : (q * p).nnabs * r ≤ target :=
    le_add_of_nonneg_right (zero_le (q.nnabs * (p.nnabs * r)))
  let hright : q.nnabs * (p.nnabs * r) ≤ target :=
    le_add_of_nonneg_left (zero_le ((q * p).nnabs * r))
  let leftValue := A.model.smul (q * p) r x
  let rightValue := A.model.smul q (p.nnabs * r) (A.model.smul p r x)
  calc
    A.toSeparatedDirectedPoint (A.directedSmul (q * p) ⟨r, x⟩) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hleft leftValue⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hleft leftValue).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hright rightValue⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_mul_smul_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory q p r x
    _ = A.toSeparatedDirectedPoint
        (A.directedSmul q (A.directedSmul p ⟨r, x⟩)) :=
      A.toSeparatedDirectedPoint_inclusion hright rightValue

/-- Rational scalar multiplication distributes over descended addition after
metric separation. -/
theorem separatedSmul_add (A : XBallTheoryModel.{u})
    (q : ℚ) (x y : A.SeparatedDirectedPoint) :
    A.separatedSmul q (A.separatedAdd x y) =
      A.separatedAdd (A.separatedSmul q x) (A.separatedSmul q y) := by
  refine Quotient.inductionOn' x ?_
  intro xRepresentative
  refine Quotient.inductionOn' y ?_
  intro yRepresentative
  rcases xRepresentative with ⟨r, x⟩
  rcases yRepresentative with ⟨s, y⟩
  change A.separatedSmul q
      (A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
        (A.toSeparatedDirectedPoint ⟨s, y⟩)) =
    A.separatedAdd
      (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨r, x⟩))
      (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨s, y⟩))
  rw [A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  let target := smulAddTarget q r s
  let hleft : q.nnabs * (r + s) ≤ target :=
    le_add_of_nonneg_right (zero_le (q.nnabs * r + q.nnabs * s))
  let hright : q.nnabs * r + q.nnabs * s ≤ target :=
    le_add_of_nonneg_left (zero_le (q.nnabs * (r + s)))
  let leftValue := A.model.smul q (r + s) (A.model.add r s (x, y))
  let rightValue := A.model.add (q.nnabs * r) (q.nnabs * s)
    (A.model.smul q r x, A.model.smul q s y)
  calc
    A.toSeparatedDirectedPoint
        (A.directedSmul q (A.directedAdd ⟨r, x⟩ ⟨s, y⟩)) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hleft leftValue⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hleft leftValue).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hright rightValue⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_smul_add_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory q r s x y
    _ = A.toSeparatedDirectedPoint
        (A.directedAdd (A.directedSmul q ⟨r, x⟩)
          (A.directedSmul q ⟨s, y⟩)) :=
      A.toSeparatedDirectedPoint_inclusion hright rightValue

/-- Addition of rational scalars distributes over the descended scalar action
after metric separation. -/
theorem separatedAdd_smul (A : XBallTheoryModel.{u})
    (q p : ℚ) (x : A.SeparatedDirectedPoint) :
    A.separatedSmul (q + p) x =
      A.separatedAdd (A.separatedSmul q x) (A.separatedSmul p x) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedSmul (q + p) (A.toSeparatedDirectedPoint ⟨r, x⟩) =
    A.separatedAdd
      (A.separatedSmul q (A.toSeparatedDirectedPoint ⟨r, x⟩))
      (A.separatedSmul p (A.toSeparatedDirectedPoint ⟨r, x⟩))
  rw [A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  let target := addSmulTarget q p r
  let hleft : (q + p).nnabs * r ≤ target :=
    le_add_of_nonneg_right (zero_le (q.nnabs * r + p.nnabs * r))
  let hright : q.nnabs * r + p.nnabs * r ≤ target :=
    le_add_of_nonneg_left (zero_le ((q + p).nnabs * r))
  let leftValue := A.model.smul (q + p) r x
  let rightValue := A.model.add (q.nnabs * r) (p.nnabs * r)
    (A.model.smul q r x, A.model.smul p r x)
  calc
    A.toSeparatedDirectedPoint (A.directedSmul (q + p) ⟨r, x⟩) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hleft leftValue⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hleft leftValue).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hright rightValue⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_add_smul_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory q p r x
    _ = A.toSeparatedDirectedPoint
        (A.directedAdd (A.directedSmul q ⟨r, x⟩)
          (A.directedSmul p ⟨r, x⟩)) :=
      A.toSeparatedDirectedPoint_inclusion hright rightValue

/-- The metric-separated directed union is a rational module. Every module
law is obtained from an explicit sentence of the complete X ball theory. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    Module ℚ A.SeparatedDirectedPoint :=
  Module.ofMinimalAxioms
    (fun q x y ↦ A.separatedSmul_add q x y)
    (fun q p x ↦ A.separatedAdd_smul q p x)
    (fun q p x ↦ A.separatedMul_smul q p x)
    (fun x ↦ A.separatedOne_smul x)

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
