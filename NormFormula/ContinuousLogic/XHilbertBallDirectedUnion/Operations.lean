import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.Basic

/-!
# Operations on representatives and separated points

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

/-- A distinguished zero representative, chosen in the radius-zero sort. -/
def directedZero (A : XBallTheoryModel.{u}) : A.DirectedPoint :=
  ⟨0, A.model.zero 0⟩

/-- Every sort's named zero represents the distinguished directed zero. -/
theorem directedDistance_zero_representation (A : XBallTheoryModel.{u})
    (r : ℚ≥0) :
    A.directedDistance A.directedZero ⟨r, A.model.zero r⟩ = 0 := by
  unfold directedDistance rescaledDistanceAt commonRadius directedZero
  simp only [zero_add]
  have hzero := dist_inclusion_zero_eq_zero_of_sameCompleteTheory
    A.model A.sameCompleteTheory (zero_le r)
  have hrefl := dist_inclusion_refl_eq_zero_of_sameCompleteTheory
    A.model A.sameCompleteTheory r (A.model.zero r)
  have hdist :
      dist (A.model.inclusion (zero_le r) (A.model.zero 0))
        (A.model.inclusion (le_refl r) (A.model.zero r)) = 0 := by
    calc
      dist (A.model.inclusion (zero_le r) (A.model.zero 0))
          (A.model.inclusion (le_refl r) (A.model.zero r)) =
        dist (A.model.zero r)
          (A.model.inclusion (le_refl r) (A.model.zero r)) := by
            rw [dist_comm]
            rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hzero]
            rw [dist_comm]
      _ = dist (A.model.zero r) (A.model.zero r) :=
        PseudoMetricSpace.dist_eq_of_dist_zero _ hrefl
      _ = 0 := dist_self _
  apply mul_eq_zero_of_right
  apply (div_eq_zero_iff).2
  left
  convert hdist <;> simp

/-- Negate a radius-tagged point without changing its radius tag. -/
def directedNeg (A : XBallTheoryModel.{u}) :
    A.DirectedPoint → A.DirectedPoint
  | ⟨r, x⟩ => ⟨r, A.model.neg r x⟩

/-- Negation preserves zero directed pseudodistance. This is the precise
representative-independence statement needed to descend negation through
metric separation. -/
theorem directedDistance_neg_eq_zero_of_eq_zero
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedDistance (A.directedNeg x) (A.directedNeg y) = 0 := by
  let target := A.commonRadius x y
  let hx : x.1 ≤ target := A.left_le_commonRadius x y
  let hy : y.1 ≤ target := A.right_le_commonRadius x y
  have hxyTarget :
      dist (A.model.inclusion hx x.2) (A.model.inclusion hy y.2) = 0 := by
    unfold directedDistance rescaledDistanceAt at hxy
    exact (div_eq_zero_iff.mp
      ((mul_eq_zero.mp hxy).resolve_left
        (ne_of_gt (rationalBallMetricBound_pos target)))).resolve_right
          (ne_of_gt (A.model.sortBound_pos target))
  have hnegTarget :
      dist (A.model.neg target (A.model.inclusion hx x.2))
        (A.model.neg target (A.model.inclusion hy y.2)) = 0 := by
    exact Inseparable.dist_eq_zero
      ((Metric.inseparable_iff.mpr hxyTarget).map
        (A.model.neg_uniformContinuous target).continuous)
  have hxNeg :
      dist (A.model.inclusion hx (A.model.neg x.1 x.2))
        (A.model.neg target (A.model.inclusion hx x.2)) = 0 :=
    dist_inclusion_neg_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hx x.2
  have hyNeg :
      dist (A.model.inclusion hy (A.model.neg y.1 y.2))
        (A.model.neg target (A.model.inclusion hy y.2)) = 0 :=
    dist_inclusion_neg_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hy y.2
  unfold directedDistance rescaledDistanceAt directedNeg
  change rationalBallMetricBound target *
      (dist (A.model.inclusion hx (A.model.neg x.1 x.2))
        (A.model.inclusion hy (A.model.neg y.1 y.2)) /
          A.model.sortBound target) = 0
  have hdist :
      dist (A.model.inclusion hx (A.model.neg x.1 x.2))
        (A.model.inclusion hy (A.model.neg y.1 y.2)) = 0 := by
    calc
      dist (A.model.inclusion hx (A.model.neg x.1 x.2))
          (A.model.inclusion hy (A.model.neg y.1 y.2)) =
        dist (A.model.neg target (A.model.inclusion hx x.2))
          (A.model.inclusion hy (A.model.neg y.1 y.2)) := by
            rw [dist_comm]
            rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hxNeg]
            rw [dist_comm]
      _ = dist (A.model.neg target (A.model.inclusion hx x.2))
          (A.model.neg target (A.model.inclusion hy y.2)) :=
        PseudoMetricSpace.dist_eq_of_dist_zero _ hyNeg
      _ = 0 := hnegTarget
  rw [hdist]
  simp

/-- Double raw negation has zero directed distance from the original tagged
point, by transfer of the universal involutive-negation sentence. -/
theorem directedDistance_neg_neg_eq_zero
    (A : XBallTheoryModel.{u}) (x : A.DirectedPoint) :
    A.directedDistance (A.directedNeg (A.directedNeg x)) x = 0 := by
  rcases x with ⟨r, x⟩
  exact A.directedDistance_sameRadius_eq_zero r
    (A.model.neg r (A.model.neg r x)) x
    (dist_neg_neg_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory r x)

/-- Add two radius-tagged points; the output carries the sum radius. -/
def directedAdd (A : XBallTheoryModel.{u}) :
    A.DirectedPoint → A.DirectedPoint → A.DirectedPoint
  | ⟨r, x⟩, ⟨s, y⟩ => ⟨r + s, A.model.add r s (x, y)⟩

/-- Binary addition preserves zero directed pseudodistance in both
arguments. Both pairs are moved to the common radius of the two sums, and
the resulting additions are compared in twice that radius. -/
theorem directedDistance_add_eq_zero_of_eq_zero
    (A : XBallTheoryModel.{u}) (x x' y y' : A.DirectedPoint)
    (hxx' : A.directedDistance x x' = 0)
    (hyy' : A.directedDistance y y' = 0) :
    A.directedDistance (A.directedAdd x y) (A.directedAdd x' y') = 0 := by
  let leftSum := A.directedAdd x y
  let rightSum := A.directedAdd x' y'
  let target := A.commonRadius leftSum rightSum
  have hx : x.1 ≤ target := by
    exact (le_add_of_nonneg_right (zero_le y.1)).trans
      (A.left_le_commonRadius leftSum rightSum)
  have hy : y.1 ≤ target := by
    exact (le_add_of_nonneg_left (zero_le x.1)).trans
      (A.left_le_commonRadius leftSum rightSum)
  have hx' : x'.1 ≤ target := by
    exact (le_add_of_nonneg_right (zero_le y'.1)).trans
      (A.right_le_commonRadius leftSum rightSum)
  have hy' : y'.1 ≤ target := by
    exact (le_add_of_nonneg_left (zero_le x'.1)).trans
      (A.right_le_commonRadius leftSum rightSum)
  have hxxCommon : A.commonRadius x x' ≤ target :=
    add_le_add
      (le_add_of_nonneg_right (zero_le y.1))
      (le_add_of_nonneg_right (zero_le y'.1))
  have hyyCommon : A.commonRadius y y' ≤ target :=
    add_le_add
      (le_add_of_nonneg_left (zero_le x.1))
      (le_add_of_nonneg_left (zero_le x'.1))
  have hxxAt :
      A.rescaledDistanceAt x x' target
          ((A.left_le_commonRadius x x').trans hxxCommon)
          ((A.right_le_commonRadius x x').trans hxxCommon) = 0 := by
    rw [A.rescaledDistanceAt_eq_of_le x x'
      (A.left_le_commonRadius x x') (A.right_le_commonRadius x x') hxxCommon]
    exact hxx'
  have hyyAt :
      A.rescaledDistanceAt y y' target
          ((A.left_le_commonRadius y y').trans hyyCommon)
          ((A.right_le_commonRadius y y').trans hyyCommon) = 0 := by
    rw [A.rescaledDistanceAt_eq_of_le y y'
      (A.left_le_commonRadius y y') (A.right_le_commonRadius y y') hyyCommon]
    exact hyy'
  have hxxDist :
      dist (A.model.inclusion hx x.2) (A.model.inclusion hx' x'.2) = 0 := by
    unfold rescaledDistanceAt at hxxAt
    have := (div_eq_zero_iff.mp
      ((mul_eq_zero.mp hxxAt).resolve_left
        (ne_of_gt (rationalBallMetricBound_pos target)))).resolve_right
          (ne_of_gt (A.model.sortBound_pos target))
    convert this
  have hyyDist :
      dist (A.model.inclusion hy y.2) (A.model.inclusion hy' y'.2) = 0 := by
    unfold rescaledDistanceAt at hyyAt
    have := (div_eq_zero_iff.mp
      ((mul_eq_zero.mp hyyAt).resolve_left
        (ne_of_gt (rationalBallMetricBound_pos target)))).resolve_right
          (ne_of_gt (A.model.sortBound_pos target))
    convert this
  have haddDist :
      dist
          (A.model.add target target
            (A.model.inclusion hx x.2, A.model.inclusion hy y.2))
          (A.model.add target target
            (A.model.inclusion hx' x'.2, A.model.inclusion hy' y'.2)) = 0 := by
    exact Inseparable.dist_eq_zero
      (((Metric.inseparable_iff.mpr hxxDist).prod
        (Metric.inseparable_iff.mpr hyyDist)).map
          (A.model.add_uniformContinuous target target).continuous)
  have hleft :
      dist
          (A.model.inclusion (add_le_add hx hy)
            (A.model.add x.1 y.1 (x.2, y.2)))
          (A.model.add target target
            (A.model.inclusion hx x.2, A.model.inclusion hy y.2)) = 0 :=
    dist_inclusion_add_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hx hy x.2 y.2
  have hright :
      dist
          (A.model.inclusion (add_le_add hx' hy')
            (A.model.add x'.1 y'.1 (x'.2, y'.2)))
          (A.model.add target target
            (A.model.inclusion hx' x'.2, A.model.inclusion hy' y'.2)) = 0 :=
    dist_inclusion_add_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hx' hy' x'.2 y'.2
  have hdist :
      dist
          (A.model.inclusion (add_le_add hx hy)
            (A.model.add x.1 y.1 (x.2, y.2)))
          (A.model.inclusion (add_le_add hx' hy')
            (A.model.add x'.1 y'.1 (x'.2, y'.2))) = 0 := by
    calc
      dist (A.model.inclusion (add_le_add hx hy)
            (A.model.add x.1 y.1 (x.2, y.2)))
          (A.model.inclusion (add_le_add hx' hy')
            (A.model.add x'.1 y'.1 (x'.2, y'.2))) =
        dist (A.model.add target target
            (A.model.inclusion hx x.2, A.model.inclusion hy y.2))
          (A.model.inclusion (add_le_add hx' hy')
            (A.model.add x'.1 y'.1 (x'.2, y'.2))) := by
              rw [dist_comm]
              rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hleft]
              rw [dist_comm]
      _ = dist (A.model.add target target
            (A.model.inclusion hx x.2, A.model.inclusion hy y.2))
          (A.model.add target target
            (A.model.inclusion hx' x'.2, A.model.inclusion hy' y'.2)) :=
        PseudoMetricSpace.dist_eq_of_dist_zero _ hright
      _ = 0 := haddDist
  have htarget : A.commonRadius leftSum rightSum ≤ target + target :=
    le_add_of_nonneg_right (zero_le target)
  change A.directedDistance leftSum rightSum = 0
  unfold directedDistance
  rw [← A.rescaledDistanceAt_eq_of_le leftSum rightSum
    (A.left_le_commonRadius leftSum rightSum)
    (A.right_le_commonRadius leftSum rightSum) htarget]
  unfold rescaledDistanceAt leftSum rightSum directedAdd
  apply mul_eq_zero_of_right
  apply (div_eq_zero_iff).2
  left
  convert hdist

/-- Multiply a radius-tagged point by a rational scalar, recording the exact
output radius. -/
def directedSmul (A : XBallTheoryModel.{u}) (q : ℚ) :
    A.DirectedPoint → A.DirectedPoint
  | ⟨r, x⟩ => ⟨q.nnabs * r, A.model.smul q r x⟩

/-- The unnormalized auxiliary Hilbert value is exactly homogeneous under
rational scalar multiplication on tagged directed points. -/
theorem directedHilbertValue_smul
    (A : XBallTheoryModel.{u}) (q : ℚ) (x : A.DirectedPoint) :
    A.directedHilbertValue (A.directedSmul q x) =
      (q.nnabs : ℝ) * A.directedHilbertValue x := by
  rcases x with ⟨r, x⟩
  simpa [directedHilbertValue, directedSmul, mul_assoc] using
    (smul_preserves_rescaledHilbertNorm_of_sameCompleteTheory
      A.model A.sameCompleteTheory q r x)

/-- Rational scalar multiplication preserves zero directed
pseudodistance and therefore is independent of the chosen representative. -/
theorem directedDistance_smul_eq_zero_of_eq_zero
    (A : XBallTheoryModel.{u}) (q : ℚ) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedDistance (A.directedSmul q x) (A.directedSmul q y) = 0 := by
  let target := A.commonRadius x y
  let hx : x.1 ≤ target := A.left_le_commonRadius x y
  let hy : y.1 ≤ target := A.right_le_commonRadius x y
  have hxyTarget :
      dist (A.model.inclusion hx x.2) (A.model.inclusion hy y.2) = 0 := by
    unfold directedDistance rescaledDistanceAt at hxy
    exact (div_eq_zero_iff.mp
      ((mul_eq_zero.mp hxy).resolve_left
        (ne_of_gt (rationalBallMetricBound_pos target)))).resolve_right
          (ne_of_gt (A.model.sortBound_pos target))
  have hsmulTarget :
      dist (A.model.smul q target (A.model.inclusion hx x.2))
        (A.model.smul q target (A.model.inclusion hy y.2)) = 0 := by
    exact Inseparable.dist_eq_zero
      ((Metric.inseparable_iff.mpr hxyTarget).map
        (A.model.smul_uniformContinuous q target).continuous)
  have hxSmul :
      dist
          (A.model.inclusion (nnabs_mul_mono hx q)
            (A.model.smul q x.1 x.2))
          (A.model.smul q target (A.model.inclusion hx x.2)) = 0 :=
    dist_inclusion_smul_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hx q x.2
  have hySmul :
      dist
          (A.model.inclusion (nnabs_mul_mono hy q)
            (A.model.smul q y.1 y.2))
          (A.model.smul q target (A.model.inclusion hy y.2)) = 0 :=
    dist_inclusion_smul_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory hy q y.2
  have hdist :
      dist
          (A.model.inclusion (nnabs_mul_mono hx q)
            (A.model.smul q x.1 x.2))
          (A.model.inclusion (nnabs_mul_mono hy q)
            (A.model.smul q y.1 y.2)) = 0 := by
    calc
      dist (A.model.inclusion (nnabs_mul_mono hx q)
            (A.model.smul q x.1 x.2))
          (A.model.inclusion (nnabs_mul_mono hy q)
            (A.model.smul q y.1 y.2)) =
        dist (A.model.smul q target (A.model.inclusion hx x.2))
          (A.model.inclusion (nnabs_mul_mono hy q)
            (A.model.smul q y.1 y.2)) := by
              rw [dist_comm]
              rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hxSmul]
              rw [dist_comm]
      _ = dist (A.model.smul q target (A.model.inclusion hx x.2))
          (A.model.smul q target (A.model.inclusion hy y.2)) :=
        PseudoMetricSpace.dist_eq_of_dist_zero _ hySmul
      _ = 0 := hsmulTarget
  have hradius :
      A.commonRadius (A.directedSmul q x) (A.directedSmul q y) =
        q.nnabs * target := by
    rcases x with ⟨r, x⟩
    rcases y with ⟨s, y⟩
    simp [directedSmul, commonRadius, target, mul_add]
  have hscaled :
      A.rescaledDistanceAt (A.directedSmul q x) (A.directedSmul q y)
          (q.nnabs * target) (nnabs_mul_mono hx q) (nnabs_mul_mono hy q) = 0 := by
    unfold rescaledDistanceAt
    apply mul_eq_zero_of_right
    apply (div_eq_zero_iff).2
    left
    convert hdist
  calc
    A.directedDistance (A.directedSmul q x) (A.directedSmul q y) =
        A.rescaledDistanceAt (A.directedSmul q x) (A.directedSmul q y)
          (q.nnabs * target) (nnabs_mul_mono hx q) (nnabs_mul_mono hy q) := by
            unfold directedDistance
            congr 1
    _ = 0 := hscaled

/-- The distinguished zero of the separated directed union. -/
def separatedZero (A : XBallTheoryModel.{u}) : A.SeparatedDirectedPoint :=
  A.toSeparatedDirectedPoint A.directedZero

/-- Negation descended to the metric-separated directed union. -/
def separatedNeg (A : XBallTheoryModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint :=
  Quotient.map' A.directedNeg fun x y hxy =>
    Metric.inseparable_iff.mpr
      (A.directedDistance_neg_eq_zero_of_eq_zero x y
        (Metric.inseparable_iff.mp hxy))

/-- Addition descended to the metric-separated directed union. -/
def separatedAdd (A : XBallTheoryModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint →
      A.SeparatedDirectedPoint :=
  Quotient.map₂ A.directedAdd fun x x' hxx' y y' hyy' =>
    Metric.inseparable_iff.mpr
      (A.directedDistance_add_eq_zero_of_eq_zero x x' y y'
        (Metric.inseparable_iff.mp hxx')
        (Metric.inseparable_iff.mp hyy'))

/-- Rational scalar multiplication descended to the metric-separated
directed union. -/
def separatedSmul (A : XBallTheoryModel.{u}) (q : ℚ) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint :=
  Quotient.map' (A.directedSmul q) fun x y hxy =>
    Metric.inseparable_iff.mpr
      (A.directedDistance_smul_eq_zero_of_eq_zero q x y
        (Metric.inseparable_iff.mp hxy))

@[simp] theorem separatedNeg_toSeparatedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.DirectedPoint) :
    A.separatedNeg (A.toSeparatedDirectedPoint x) =
      A.toSeparatedDirectedPoint (A.directedNeg x) :=
  rfl

/-- Negation is literally involutive after metric separation. -/
@[simp] theorem separatedNeg_neg (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedNeg (A.separatedNeg x) = x := by
  refine Quotient.inductionOn' x ?_
  intro representative
  change A.separatedNeg
      (A.separatedNeg (A.toSeparatedDirectedPoint representative)) =
    A.toSeparatedDirectedPoint representative
  rw [A.separatedNeg_toSeparatedDirectedPoint,
    A.separatedNeg_toSeparatedDirectedPoint]
  rw [A.toSeparatedDirectedPoint_eq_iff]
  exact A.directedDistance_neg_neg_eq_zero representative

/-- The zero named in any radius sort maps to the separated zero. -/
theorem toSeparatedDirectedPoint_zero (A : XBallTheoryModel.{u})
    (r : ℚ≥0) :
    A.toSeparatedDirectedPoint ⟨r, A.model.zero r⟩ = A.separatedZero := by
  unfold separatedZero
  rw [A.toSeparatedDirectedPoint_eq_iff]
  rw [A.directedDistance_comm]
  exact A.directedDistance_zero_representation r

/-- The auxiliary Hilbert value is bounded above by distance from zero on
the metric-separated directed union.  This is the unnormalized form of the
first comparison sentence transferred from the distinguished expansion. -/
theorem separatedHilbertValue_le_dist_zero
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    A.separatedHilbertValue x ≤ dist x A.separatedZero := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  have hcomparison := comparisons_of_sameCompleteTheory
    A.model A.sameCompleteTheory r x
  change
    (A.model.predicate (.hilbert r) x : ℝ) ≤
        dist x (A.model.zero r) / A.model.sortBound r ∧
      dist x (A.model.zero r) / A.model.sortBound r ≤
        Real.sqrt 3 * (A.model.predicate (.hilbert r) x : ℝ)
    at hcomparison
  change rationalBallMetricBound r *
      (A.model.predicate (.hilbert r) x : ℝ) ≤
    dist (A.toSeparatedDirectedPoint ⟨r, x⟩) A.separatedZero
  rw [← A.toSeparatedDirectedPoint_zero r,
    A.dist_toSeparatedDirectedPoint, A.directedDistance_sameRadius]
  exact mul_le_mul_of_nonneg_left hcomparison.1
    (rationalBallMetricBound_pos r).le

/-- Distance from zero is bounded by `sqrt 3` times the auxiliary Hilbert
value on the metric-separated directed union.  This is the unnormalized
form of the second transferred comparison sentence. -/
theorem dist_zero_le_sqrtThree_mul_separatedHilbertValue
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    dist x A.separatedZero ≤
      Real.sqrt 3 * A.separatedHilbertValue x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  have hcomparison := comparisons_of_sameCompleteTheory
    A.model A.sameCompleteTheory r x
  change
    (A.model.predicate (.hilbert r) x : ℝ) ≤
        dist x (A.model.zero r) / A.model.sortBound r ∧
      dist x (A.model.zero r) / A.model.sortBound r ≤
        Real.sqrt 3 * (A.model.predicate (.hilbert r) x : ℝ)
    at hcomparison
  change
    dist (A.toSeparatedDirectedPoint ⟨r, x⟩) A.separatedZero ≤
      Real.sqrt 3 * (rationalBallMetricBound r *
        (A.model.predicate (.hilbert r) x : ℝ))
  rw [← A.toSeparatedDirectedPoint_zero r,
    A.dist_toSeparatedDirectedPoint, A.directedDistance_sameRadius]
  calc
    rationalBallMetricBound r *
          (dist x (A.model.zero r) / A.model.sortBound r) ≤
        rationalBallMetricBound r *
          (Real.sqrt 3 * (A.model.predicate (.hilbert r) x : ℝ)) :=
      mul_le_mul_of_nonneg_left hcomparison.2
        (rationalBallMetricBound_pos r).le
    _ = Real.sqrt 3 * (rationalBallMetricBound r *
          (A.model.predicate (.hilbert r) x : ℝ)) := by ring

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
