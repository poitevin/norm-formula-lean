import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Rat
import NormFormula.ContinuousLogic.XHilbertBallCoherence
import NormFormula.ContinuousLogic.XHilbertBallSentences

/-!
# The directed pseudometric and separation quotient

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

/-- A ball structure bundled with the assertion that it models the complete
typed theory of the distinguished X expansion. -/
structure XBallTheoryModel where
  model : BallStructure.{u} PredicateSymbol predicateRadius
  sameCompleteTheory : BallSameCompleteTheory expansionStructure model

namespace XBallTheoryModel

/-- The raw sigma-type union of all rational-radius sorts. -/
def DirectedPoint (A : XBallTheoryModel.{u}) :=
  Σ radius : ℚ≥0, A.model.Ball radius

/-- The normalization-correct distance between two raw points, measured in
an arbitrary common target radius. -/
def rescaledDistanceAt (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) (target : ℚ≥0)
    (hx : x.1 ≤ target) (hy : y.1 ≤ target) : ℝ :=
  rationalBallMetricBound target *
    (dist (A.model.inclusion hx x.2) (A.model.inclusion hy y.2) /
      A.model.sortBound target)

theorem rescaledDistanceAt_nonneg (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) (target : ℚ≥0)
    (hx : x.1 ≤ target) (hy : y.1 ≤ target) :
    0 ≤ A.rescaledDistanceAt x y target hx hy := by
  exact mul_nonneg (rationalBallMetricBound_pos target).le
    (div_nonneg dist_nonneg (A.model.sortBound_pos target).le)

theorem rescaledDistanceAt_self (A : XBallTheoryModel.{u})
    (x : A.DirectedPoint) (target : ℚ≥0) (hx : x.1 ≤ target) :
    A.rescaledDistanceAt x x target hx hx = 0 := by
  simp [rescaledDistanceAt]

/-- Replacing two composites of inclusions by the corresponding direct
inclusions does not change their target-sort distance. -/
theorem dist_compositeInclusions_eq_direct
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint)
    {target larger : ℚ≥0}
    (hx : x.1 ≤ target) (hy : y.1 ≤ target) (h : target ≤ larger) :
    dist
        (A.model.inclusion h (A.model.inclusion hx x.2))
        (A.model.inclusion h (A.model.inclusion hy y.2)) =
      dist
        (A.model.inclusion (hx.trans h) x.2)
        (A.model.inclusion (hy.trans h) y.2) := by
  have hxzero := dist_inclusion_trans_eq_zero_of_sameCompleteTheory
    A.model A.sameCompleteTheory hx h x.2
  have hyzero := dist_inclusion_trans_eq_zero_of_sameCompleteTheory
    A.model A.sameCompleteTheory hy h y.2
  calc
    dist (A.model.inclusion h (A.model.inclusion hx x.2))
        (A.model.inclusion h (A.model.inclusion hy y.2)) =
      dist (A.model.inclusion (hx.trans h) x.2)
        (A.model.inclusion h (A.model.inclusion hy y.2)) := by
          rw [dist_comm]
          rw [PseudoMetricSpace.dist_eq_of_dist_zero _ hxzero]
          rw [dist_comm]
    _ = dist (A.model.inclusion (hx.trans h) x.2)
        (A.model.inclusion (hy.trans h) y.2) :=
      PseudoMetricSpace.dist_eq_of_dist_zero _ hyzero

/-- The normalization-correct distance is independent of enlarging the
chosen common target radius. -/
theorem rescaledDistanceAt_eq_of_le
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint)
    {target larger : ℚ≥0}
    (hx : x.1 ≤ target) (hy : y.1 ≤ target) (h : target ≤ larger) :
    A.rescaledDistanceAt x y larger (hx.trans h) (hy.trans h) =
      A.rescaledDistanceAt x y target hx hy := by
  have hmetric := inclusion_preserves_rescaledDistance_of_sameCompleteTheory
    A.model A.sameCompleteTheory h
      (A.model.inclusion hx x.2) (A.model.inclusion hy y.2)
  unfold rescaledDistanceAt
  rw [← A.dist_compositeInclusions_eq_direct x y hx hy h]
  exact hmetric

/-- The canonical common radius assigned to two raw directed-union points. -/
def commonRadius (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint) : ℚ≥0 :=
  x.1 + y.1

theorem left_le_commonRadius (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) : x.1 ≤ A.commonRadius x y :=
  le_add_of_nonneg_right (zero_le y.1)

theorem right_le_commonRadius (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) : y.1 ≤ A.commonRadius x y :=
  le_add_of_nonneg_left (zero_le x.1)

/-- The canonical raw directed-union distance, measured in the sum of the
two source radii. -/
def directedDistance (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) : ℝ :=
  A.rescaledDistanceAt x y (A.commonRadius x y)
    (A.left_le_commonRadius x y) (A.right_le_commonRadius x y)

theorem directedDistance_nonneg (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) : 0 ≤ A.directedDistance x y :=
  A.rescaledDistanceAt_nonneg x y _ _ _

theorem directedDistance_self (A : XBallTheoryModel.{u})
    (x : A.DirectedPoint) : A.directedDistance x x = 0 :=
  A.rescaledDistanceAt_self x _ _

theorem directedDistance_comm (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) :
    A.directedDistance x y = A.directedDistance y x := by
  let larger := A.commonRadius x y + A.commonRadius y x
  have hxy : A.rescaledDistanceAt x y larger
        ((A.left_le_commonRadius x y).trans
          (le_add_of_nonneg_right (zero_le (A.commonRadius y x))))
        ((A.right_le_commonRadius x y).trans
          (le_add_of_nonneg_right (zero_le (A.commonRadius y x)))) =
      A.directedDistance x y :=
    A.rescaledDistanceAt_eq_of_le x y
      (A.left_le_commonRadius x y) (A.right_le_commonRadius x y)
      (le_add_of_nonneg_right (zero_le (A.commonRadius y x)))
  have hyx : A.rescaledDistanceAt y x larger
        ((A.left_le_commonRadius y x).trans
          (le_add_of_nonneg_left (zero_le (A.commonRadius x y))))
        ((A.right_le_commonRadius y x).trans
          (le_add_of_nonneg_left (zero_le (A.commonRadius x y)))) =
      A.directedDistance y x :=
    A.rescaledDistanceAt_eq_of_le y x
      (A.left_le_commonRadius y x) (A.right_le_commonRadius y x)
      (le_add_of_nonneg_left (zero_le (A.commonRadius x y)))
  rw [← hxy, ← hyx]
  unfold rescaledDistanceAt
  rw [dist_comm]

/-- The canonical directed-union distance satisfies the triangle inequality.
All three pairwise distances are first moved to one common enlarged radius,
where the ambient sort's pseudometric triangle inequality applies with one
common normalization factor. -/
theorem directedDistance_triangle (A : XBallTheoryModel.{u})
    (x y z : A.DirectedPoint) :
    A.directedDistance x z ≤
      A.directedDistance x y + A.directedDistance y z := by
  let cxy := A.commonRadius x y
  let cxz := A.commonRadius x z
  let cyz := A.commonRadius y z
  let larger := cxy + (cxz + cyz)
  have hxyLarge : cxy ≤ larger := by
    exact le_add_of_nonneg_right (zero_le (cxz + cyz))
  have hxzLarge : cxz ≤ larger := by
    exact (le_add_of_nonneg_right (zero_le cyz)).trans
      (le_add_of_nonneg_left (zero_le cxy))
  have hyzLarge : cyz ≤ larger := by
    exact (le_add_of_nonneg_left (zero_le cxz)).trans
      (le_add_of_nonneg_left (zero_le cxy))
  have hxy : A.rescaledDistanceAt x y larger
        ((A.left_le_commonRadius x y).trans hxyLarge)
        ((A.right_le_commonRadius x y).trans hxyLarge) =
      A.directedDistance x y :=
    A.rescaledDistanceAt_eq_of_le x y
      (A.left_le_commonRadius x y) (A.right_le_commonRadius x y) hxyLarge
  have hxz : A.rescaledDistanceAt x z larger
        ((A.left_le_commonRadius x z).trans hxzLarge)
        ((A.right_le_commonRadius x z).trans hxzLarge) =
      A.directedDistance x z :=
    A.rescaledDistanceAt_eq_of_le x z
      (A.left_le_commonRadius x z) (A.right_le_commonRadius x z) hxzLarge
  have hyz : A.rescaledDistanceAt y z larger
        ((A.left_le_commonRadius y z).trans hyzLarge)
        ((A.right_le_commonRadius y z).trans hyzLarge) =
      A.directedDistance y z :=
    A.rescaledDistanceAt_eq_of_le y z
      (A.left_le_commonRadius y z) (A.right_le_commonRadius y z) hyzLarge
  rw [← hxz, ← hxy, ← hyz]
  unfold rescaledDistanceAt
  let X := A.model.inclusion
    ((A.left_le_commonRadius x y).trans hxyLarge) x.2
  let Y := A.model.inclusion
    ((A.right_le_commonRadius x y).trans hxyLarge) y.2
  let Z := A.model.inclusion
    ((A.right_le_commonRadius x z).trans hxzLarge) z.2
  change rationalBallMetricBound larger * (dist X Z / A.model.sortBound larger) ≤
    rationalBallMetricBound larger * (dist X Y / A.model.sortBound larger) +
      rationalBallMetricBound larger * (dist Y Z / A.model.sortBound larger)
  have htriangle : dist X Z ≤ dist X Y + dist Y Z :=
    dist_triangle X Y Z
  calc
    rationalBallMetricBound larger * (dist X Z / A.model.sortBound larger) ≤
        rationalBallMetricBound larger *
          ((dist X Y + dist Y Z) / A.model.sortBound larger) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right htriangle
          (A.model.sortBound_pos larger).le)
        (rationalBallMetricBound_pos larger).le
    _ = rationalBallMetricBound larger *
          (dist X Y / A.model.sortBound larger) +
        rationalBallMetricBound larger *
          (dist Y Z / A.model.sortBound larger) := by ring

/-- The raw directed union carries the canonical pseudometric assembled from
the normalization-correct distances on its rational-radius sorts. -/
@[reducible] noncomputable def directedPointPseudoMetricSpace (A : XBallTheoryModel.{u}) :
    PseudoMetricSpace A.DirectedPoint where
  dist := A.directedDistance
  dist_self := A.directedDistance_self
  dist_comm := A.directedDistance_comm
  dist_triangle := A.directedDistance_triangle

noncomputable instance (A : XBallTheoryModel.{u}) :
    PseudoMetricSpace A.DirectedPoint :=
  A.directedPointPseudoMetricSpace

/-- The metric separation of the raw rational-radius directed union. -/
abbrev SeparatedDirectedPoint (A : XBallTheoryModel.{u}) :=
  SeparationQuotient A.DirectedPoint

/-- The canonical map from a radius-tagged point to the separated union. -/
def toSeparatedDirectedPoint (A : XBallTheoryModel.{u}) :
    A.DirectedPoint → A.SeparatedDirectedPoint :=
  SeparationQuotient.mk

/-- Metric separation retains exactly the canonical directed-union
pseudodistance. -/
@[simp] theorem dist_toSeparatedDirectedPoint (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) :
    dist (A.toSeparatedDirectedPoint x) (A.toSeparatedDirectedPoint y) =
      A.directedDistance x y :=
  SeparationQuotient.dist_mk x y

/-- Two raw directed-union points have the same image precisely when their
canonical pseudodistance vanishes. -/
theorem toSeparatedDirectedPoint_eq_iff (A : XBallTheoryModel.{u})
    (x y : A.DirectedPoint) :
    A.toSeparatedDirectedPoint x = A.toSeparatedDirectedPoint y ↔
      A.directedDistance x y = 0 := by
  rw [← A.dist_toSeparatedDirectedPoint x y, dist_eq_zero]

/-- Zero distance inside one radius sort implies zero directed distance for
the two corresponding tagged points. -/
theorem directedDistance_sameRadius_eq_zero (A : XBallTheoryModel.{u})
    (r : ℚ≥0) (x y : A.model.Ball r) (hxy : dist x y = 0) :
    A.directedDistance ⟨r, x⟩ ⟨r, y⟩ = 0 := by
  let h : r ≤ r + r := le_add_of_nonneg_right (zero_le r)
  have hincluded :
      dist (A.model.inclusion h x) (A.model.inclusion h y) = 0 := by
    exact Inseparable.dist_eq_zero
      ((Metric.inseparable_iff.mpr hxy).map
        (A.model.inclusion_uniformContinuous h).continuous)
  unfold directedDistance rescaledDistanceAt commonRadius
  apply mul_eq_zero_of_right
  apply (div_eq_zero_iff).2
  left
  convert hincluded

/-- For two representatives in one radius sort, the directed-union distance
is exactly that sort's normalization-corrected distance. -/
theorem directedDistance_sameRadius (A : XBallTheoryModel.{u})
    (r : ℚ≥0) (x y : A.model.Ball r) :
    A.directedDistance ⟨r, x⟩ ⟨r, y⟩ =
      rationalBallMetricBound r * (dist x y / A.model.sortBound r) := by
  let h : r ≤ r + r := le_add_of_nonneg_right (zero_le r)
  calc
    A.directedDistance ⟨r, x⟩ ⟨r, y⟩ =
        A.rescaledDistanceAt ⟨r, x⟩ ⟨r, y⟩ (r + r) h h := by
      rfl
    _ = A.rescaledDistanceAt ⟨r, x⟩ ⟨r, y⟩ r le_rfl le_rfl :=
      A.rescaledDistanceAt_eq_of_le ⟨r, x⟩ ⟨r, y⟩
        le_rfl le_rfl h
    _ = rationalBallMetricBound r *
        (dist x y / A.model.sortBound r) :=
      inclusion_preserves_rescaledDistance_of_sameCompleteTheory
        A.model A.sameCompleteTheory le_rfl x y

/-- A point and its image in any larger radius sort represent the same
element of the directed union. -/
theorem directedDistance_inclusion_representation
    (A : XBallTheoryModel.{u}) {r s : ℚ≥0} (h : r ≤ s)
    (x : A.model.Ball r) :
    A.directedDistance ⟨s, A.model.inclusion h x⟩ ⟨r, x⟩ = 0 := by
  let hs : s ≤ s + r := le_add_of_nonneg_right (zero_le r)
  let hr : r ≤ s + r := le_add_of_nonneg_left (zero_le s)
  have hcomposition :
      dist (A.model.inclusion hs (A.model.inclusion h x))
        (A.model.inclusion (h.trans hs) x) = 0 :=
    dist_inclusion_trans_eq_zero_of_sameCompleteTheory
      A.model A.sameCompleteTheory h hs x
  unfold directedDistance rescaledDistanceAt commonRadius
  apply mul_eq_zero_of_right
  apply (div_eq_zero_iff).2
  left
  convert hcomposition

/-- Radius inclusion is literal equality after metric separation. -/
theorem toSeparatedDirectedPoint_inclusion
    (A : XBallTheoryModel.{u}) {r s : ℚ≥0} (h : r ≤ s)
    (x : A.model.Ball r) :
    A.toSeparatedDirectedPoint ⟨s, A.model.inclusion h x⟩ =
      A.toSeparatedDirectedPoint ⟨r, x⟩ := by
  rw [A.toSeparatedDirectedPoint_eq_iff]
  exact A.directedDistance_inclusion_representation h x

/-! ## The auxiliary Hilbert value on the directed union -/

/-- The unnormalized auxiliary Hilbert value of a radius-tagged point. -/
def directedHilbertValue (A : XBallTheoryModel.{u}) :
    A.DirectedPoint → ℝ
  | ⟨radius, x⟩ => rationalBallMetricBound radius *
      (A.model.predicate (.hilbert radius) x : ℝ)

theorem directedHilbertValue_nonneg
    (A : XBallTheoryModel.{u}) (x : A.DirectedPoint) :
    0 ≤ A.directedHilbertValue x := by
  rcases x with ⟨radius, x⟩
  exact mul_nonneg (rationalBallMetricBound_pos radius).le
    (A.model.predicate (.hilbert radius) x).2.1

/-- Enlarging a radius tag does not change the unnormalized auxiliary
Hilbert value. -/
theorem directedHilbertValue_inclusion
    (A : XBallTheoryModel.{u}) {r s : ℚ≥0} (h : r ≤ s)
    (x : A.model.Ball r) :
    A.directedHilbertValue ⟨s, A.model.inclusion h x⟩ =
      A.directedHilbertValue ⟨r, x⟩ := by
  exact inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
    A.model A.sameCompleteTheory h x

/-- Zero canonical directed pseudodistance forces equality of the auxiliary
Hilbert values. -/
theorem directedHilbertValue_eq_of_directedDistance_eq_zero
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedHilbertValue x = A.directedHilbertValue y := by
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
  have hpredicateTarget :
      A.model.predicate (.hilbert target) (A.model.inclusion hx x.2) =
        A.model.predicate (.hilbert target) (A.model.inclusion hy y.2) := by
    apply dist_eq_zero.mp
    exact Inseparable.dist_eq_zero
      ((Metric.inseparable_iff.mpr hxyTarget).map
        (A.model.predicate_uniformContinuous (.hilbert target)).continuous)
  calc
    A.directedHilbertValue x =
        rationalBallMetricBound target *
          (A.model.predicate (.hilbert target)
            (A.model.inclusion hx x.2) : ℝ) :=
      (inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
        A.model A.sameCompleteTheory hx x.2).symm
    _ = rationalBallMetricBound target *
          (A.model.predicate (.hilbert target)
            (A.model.inclusion hy y.2) : ℝ) := by
      rw [hpredicateTarget]
    _ = A.directedHilbertValue y :=
      inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
        A.model A.sameCompleteTheory hy y.2

/-- The auxiliary Hilbert value descended through metric separation. -/
def separatedHilbertValue (A : XBallTheoryModel.{u}) :
    A.SeparatedDirectedPoint → ℝ :=
  Quotient.lift A.directedHilbertValue fun x y hxy =>
    A.directedHilbertValue_eq_of_directedDistance_eq_zero x y
      (Metric.inseparable_iff.mp hxy)

/-- The descended auxiliary Hilbert value has the expected representative
formula. -/
@[simp] theorem separatedHilbertValue_toSeparatedDirectedPoint
    (A : XBallTheoryModel.{u}) (x : A.DirectedPoint) :
    A.separatedHilbertValue (A.toSeparatedDirectedPoint x) =
      A.directedHilbertValue x :=
  rfl

theorem separatedHilbertValue_nonneg
    (A : XBallTheoryModel.{u}) (x : A.SeparatedDirectedPoint) :
    0 ≤ A.separatedHilbertValue x := by
  refine Quotient.inductionOn' x ?_
  exact A.directedHilbertValue_nonneg

/-- The auxiliary Hilbert value is sharply controlled by the canonical
directed distance. -/
theorem abs_directedHilbertValue_sub_le_directedDistance
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint) :
    |A.directedHilbertValue x - A.directedHilbertValue y| ≤
      A.directedDistance x y := by
  let target := A.commonRadius x y
  let hx : x.1 ≤ target := A.left_le_commonRadius x y
  let hy : y.1 ≤ target := A.right_le_commonRadius x y
  have hxValue :=
    inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
      A.model A.sameCompleteTheory hx x.2
  have hyValue :=
    inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
      A.model A.sameCompleteTheory hy y.2
  have htarget :=
    hilbertNorm_rescaledDistance_le_of_sameCompleteTheory
      A.model A.sameCompleteTheory target
      (A.model.inclusion hx x.2) (A.model.inclusion hy y.2)
  change |rationalBallMetricBound x.1 *
      (A.model.predicate (.hilbert x.1) x.2 : ℝ) -
    rationalBallMetricBound y.1 *
      (A.model.predicate (.hilbert y.1) y.2 : ℝ)| ≤
    A.directedDistance x y
  rw [← hxValue, ← hyValue]
  change _ ≤ A.rescaledDistanceAt x y target hx hy
  exact htarget

/-- The descended auxiliary Hilbert value is `1`-Lipschitz for the separated
directed-union metric. -/
theorem abs_separatedHilbertValue_sub_le_dist
    (A : XBallTheoryModel.{u}) (x y : A.SeparatedDirectedPoint) :
    |A.separatedHilbertValue x - A.separatedHilbertValue y| ≤ dist x y := by
  refine Quotient.inductionOn' x ?_
  intro x
  refine Quotient.inductionOn' y ?_
  intro y
  change |A.directedHilbertValue x - A.directedHilbertValue y| ≤
    dist (A.toSeparatedDirectedPoint x) (A.toSeparatedDirectedPoint y)
  rw [A.dist_toSeparatedDirectedPoint]
  exact A.abs_directedHilbertValue_sub_le_directedDistance x y

theorem separatedHilbertValue_lipschitzWith
    (A : XBallTheoryModel.{u}) :
    LipschitzWith 1 A.separatedHilbertValue := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using
    A.abs_separatedHilbertValue_sub_le_dist x y

theorem separatedHilbertValue_uniformContinuous
    (A : XBallTheoryModel.{u}) :
    UniformContinuous A.separatedHilbertValue :=
  A.separatedHilbertValue_lipschitzWith.uniformContinuous

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
