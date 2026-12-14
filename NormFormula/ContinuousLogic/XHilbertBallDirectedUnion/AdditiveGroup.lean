import NormFormula.ContinuousLogic.XHilbertBallDirectedUnion.Operations

/-!
# The separated additive group

This is a supporting layer of `XHilbertBallDirectedUnion`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

namespace XBallTheoryModel

@[simp] theorem separatedAdd_toSeparatedDirectedPoint
    (A : XBallTheoryModel.{u}) (x y : A.DirectedPoint) :
    A.separatedAdd (A.toSeparatedDirectedPoint x)
        (A.toSeparatedDirectedPoint y) =
      A.toSeparatedDirectedPoint (A.directedAdd x y) :=
  rfl

/-- Right translation preserves distance when the two translated points are
represented in one common source radius. -/
theorem dist_separatedAdd_right_sameRadius (A : XBallTheoryModel.{u})
    (r s : ℚ≥0) (x y : A.model.Ball r) (z : A.model.Ball s) :
    dist
        (A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
          (A.toSeparatedDirectedPoint ⟨s, z⟩))
        (A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, y⟩)
          (A.toSeparatedDirectedPoint ⟨s, z⟩)) =
      dist (A.toSeparatedDirectedPoint ⟨r, x⟩)
        (A.toSeparatedDirectedPoint ⟨r, y⟩) := by
  rw [A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint,
    A.dist_toSeparatedDirectedPoint,
    A.dist_toSeparatedDirectedPoint]
  change A.directedDistance
      ⟨r + s, A.model.add r s (x, z)⟩
      ⟨r + s, A.model.add r s (y, z)⟩ =
    A.directedDistance ⟨r, x⟩ ⟨r, y⟩
  rw [A.directedDistance_sameRadius, A.directedDistance_sameRadius]
  exact addition_preserves_rescaledDistance_right_of_sameCompleteTheory
    A.model A.sameCompleteTheory r s x y z

/-- Right translation is an isometry of the entire separated directed union.
Representatives of the two varying points are first included into one common
radius, where the transferred typed metric law applies. -/
theorem dist_separatedAdd_right (A : XBallTheoryModel.{u})
    (x y z : A.SeparatedDirectedPoint) :
    dist (A.separatedAdd x z) (A.separatedAdd y z) = dist x y := by
  refine Quotient.inductionOn' x ?_
  intro xRepresentative
  refine Quotient.inductionOn' y ?_
  intro yRepresentative
  refine Quotient.inductionOn' z ?_
  intro zRepresentative
  rcases xRepresentative with ⟨r, x⟩
  rcases yRepresentative with ⟨t, y⟩
  rcases zRepresentative with ⟨s, z⟩
  let target := r + t
  let hx : r ≤ target := le_add_of_nonneg_right (zero_le t)
  let hy : t ≤ target := le_add_of_nonneg_left (zero_le r)
  change dist
      (A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
        (A.toSeparatedDirectedPoint ⟨s, z⟩))
      (A.separatedAdd (A.toSeparatedDirectedPoint ⟨t, y⟩)
        (A.toSeparatedDirectedPoint ⟨s, z⟩)) =
    dist (A.toSeparatedDirectedPoint ⟨r, x⟩)
      (A.toSeparatedDirectedPoint ⟨t, y⟩)
  rw [← A.toSeparatedDirectedPoint_inclusion hx x,
    ← A.toSeparatedDirectedPoint_inclusion hy y]
  exact A.dist_separatedAdd_right_sameRadius target s
    (A.model.inclusion hx x) (A.model.inclusion hy y) z

/-- Addition by a fixed element on the right is an isometry. -/
theorem separatedAdd_right_isometry (A : XBallTheoryModel.{u})
    (z : A.SeparatedDirectedPoint) :
    Isometry (fun x ↦ A.separatedAdd x z) :=
  Isometry.of_dist_eq fun x y ↦ A.dist_separatedAdd_right x y z

theorem separatedAdd_right_uniformContinuous (A : XBallTheoryModel.{u})
    (z : A.SeparatedDirectedPoint) :
    UniformContinuous (fun x ↦ A.separatedAdd x z) :=
  (A.separatedAdd_right_isometry z).uniformContinuous

/-- The separated zero is a right identity for descended addition. -/
theorem separatedAdd_zero (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd x A.separatedZero = x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
      A.separatedZero = A.toSeparatedDirectedPoint ⟨r, x⟩
  rw [← A.toSeparatedDirectedPoint_zero r]
  rw [A.separatedAdd_toSeparatedDirectedPoint]
  let h : r ≤ r + r := le_add_of_nonneg_right (zero_le r)
  calc
    A.toSeparatedDirectedPoint
        (A.directedAdd ⟨r, x⟩ ⟨r, A.model.zero r⟩) =
      A.toSeparatedDirectedPoint ⟨r + r, A.model.inclusion h x⟩ := by
        rw [A.toSeparatedDirectedPoint_eq_iff]
        apply A.directedDistance_sameRadius_eq_zero
        exact dist_add_zero_eq_zero_of_sameCompleteTheory
          A.model A.sameCompleteTheory r x
    _ = A.toSeparatedDirectedPoint ⟨r, x⟩ :=
      A.toSeparatedDirectedPoint_inclusion h x

/-- The separated zero is a left identity for descended addition. -/
theorem separatedZero_add (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd A.separatedZero x = x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedAdd A.separatedZero
      (A.toSeparatedDirectedPoint ⟨r, x⟩) =
    A.toSeparatedDirectedPoint ⟨r, x⟩
  rw [← A.toSeparatedDirectedPoint_zero r]
  rw [A.separatedAdd_toSeparatedDirectedPoint]
  let h : r ≤ r + r := le_add_of_nonneg_left (zero_le r)
  calc
    A.toSeparatedDirectedPoint
        (A.directedAdd ⟨r, A.model.zero r⟩ ⟨r, x⟩) =
      A.toSeparatedDirectedPoint ⟨r + r, A.model.inclusion h x⟩ := by
        rw [A.toSeparatedDirectedPoint_eq_iff]
        apply A.directedDistance_sameRadius_eq_zero
        exact dist_zero_add_eq_zero_of_sameCompleteTheory
          A.model A.sameCompleteTheory r x
    _ = A.toSeparatedDirectedPoint ⟨r, x⟩ :=
      A.toSeparatedDirectedPoint_inclusion h x

/-- Every separated element added to its negation is the separated zero. -/
theorem separatedAdd_neg (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd x (A.separatedNeg x) = A.separatedZero := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
      (A.separatedNeg (A.toSeparatedDirectedPoint ⟨r, x⟩)) =
    A.separatedZero
  rw [A.separatedNeg_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  calc
    A.toSeparatedDirectedPoint
        (A.directedAdd ⟨r, x⟩ (A.directedNeg ⟨r, x⟩)) =
      A.toSeparatedDirectedPoint ⟨r + r, A.model.zero (r + r)⟩ := by
        rw [A.toSeparatedDirectedPoint_eq_iff]
        apply A.directedDistance_sameRadius_eq_zero
        exact dist_add_neg_eq_zero_of_sameCompleteTheory
          A.model A.sameCompleteTheory r x
    _ = A.separatedZero := A.toSeparatedDirectedPoint_zero (r + r)

/-- The negation of every separated element added to it is the separated
zero. -/
theorem separatedNeg_add (A : XBallTheoryModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd (A.separatedNeg x) x = A.separatedZero := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨r, x⟩
  change A.separatedAdd
      (A.separatedNeg (A.toSeparatedDirectedPoint ⟨r, x⟩))
      (A.toSeparatedDirectedPoint ⟨r, x⟩) = A.separatedZero
  rw [A.separatedNeg_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  calc
    A.toSeparatedDirectedPoint
        (A.directedAdd (A.directedNeg ⟨r, x⟩) ⟨r, x⟩) =
      A.toSeparatedDirectedPoint ⟨r + r, A.model.zero (r + r)⟩ := by
        rw [A.toSeparatedDirectedPoint_eq_iff]
        apply A.directedDistance_sameRadius_eq_zero
        exact dist_neg_add_eq_zero_of_sameCompleteTheory
          A.model A.sameCompleteTheory r x
    _ = A.separatedZero := A.toSeparatedDirectedPoint_zero (r + r)

/-- Descended addition is commutative after metric separation. -/
theorem separatedAdd_comm (A : XBallTheoryModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedAdd x y = A.separatedAdd y x := by
  refine Quotient.inductionOn' x ?_
  intro xRepresentative
  refine Quotient.inductionOn' y ?_
  intro yRepresentative
  rcases xRepresentative with ⟨r, x⟩
  rcases yRepresentative with ⟨s, y⟩
  change A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
      (A.toSeparatedDirectedPoint ⟨s, y⟩) =
    A.separatedAdd (A.toSeparatedDirectedPoint ⟨s, y⟩)
      (A.toSeparatedDirectedPoint ⟨r, x⟩)
  rw [A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  let target := addCommTarget r s
  let hrs : r + s ≤ target :=
    le_add_of_nonneg_right (zero_le (s + r))
  let hsr : s + r ≤ target :=
    le_add_of_nonneg_left (zero_le (r + s))
  calc
    A.toSeparatedDirectedPoint (A.directedAdd ⟨r, x⟩ ⟨s, y⟩) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hrs (A.model.add r s (x, y))⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hrs
        (A.model.add r s (x, y))).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hsr (A.model.add s r (y, x))⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_add_comm_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory r s x y
    _ = A.toSeparatedDirectedPoint (A.directedAdd ⟨s, y⟩ ⟨r, x⟩) :=
      A.toSeparatedDirectedPoint_inclusion hsr
        (A.model.add s r (y, x))

/-- Left translation also preserves distance, by commutativity and the
right-translation isometry. -/
theorem dist_separatedAdd_left (A : XBallTheoryModel.{u})
    (x y z : A.SeparatedDirectedPoint) :
    dist (A.separatedAdd z x) (A.separatedAdd z y) = dist x y := by
  rw [A.separatedAdd_comm z x, A.separatedAdd_comm z y]
  exact A.dist_separatedAdd_right x y z

/-- Addition satisfies the standard two-variable metric estimate. -/
theorem dist_separatedAdd_le (A : XBallTheoryModel.{u})
    (x₁ x₂ y₁ y₂ : A.SeparatedDirectedPoint) :
    dist (A.separatedAdd x₁ y₁) (A.separatedAdd x₂ y₂) ≤
      dist x₁ x₂ + dist y₁ y₂ := by
  calc
    dist (A.separatedAdd x₁ y₁) (A.separatedAdd x₂ y₂) ≤
        dist (A.separatedAdd x₁ y₁) (A.separatedAdd x₂ y₁) +
          dist (A.separatedAdd x₂ y₁) (A.separatedAdd x₂ y₂) :=
      dist_triangle _ _ _
    _ = dist x₁ x₂ + dist y₁ y₂ := by
      rw [A.dist_separatedAdd_right, A.dist_separatedAdd_left]

/-- Descended addition is `2`-Lipschitz for the maximum product metric. -/
theorem separatedAdd_lipschitzWith (A : XBallTheoryModel.{u}) :
    LipschitzWith 2 (Function.uncurry A.separatedAdd) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  change dist (A.separatedAdd x₁ y₁) (A.separatedAdd x₂ y₂) ≤
    ((2 : NNReal) : ℝ) * dist (x₁, y₁) (x₂, y₂)
  apply le_trans (A.dist_separatedAdd_le x₁ x₂ y₁ y₂)
  rw [Prod.dist_eq]
  have hx : dist x₁ x₂ ≤ max (dist x₁ x₂) (dist y₁ y₂) :=
    le_max_left _ _
  have hy : dist y₁ y₂ ≤ max (dist x₁ x₂) (dist y₁ y₂) :=
    le_max_right _ _
  norm_num
  linarith

/-- Descended addition is jointly uniformly continuous. -/
theorem separatedAdd_uniformContinuous₂ (A : XBallTheoryModel.{u}) :
    UniformContinuous₂ A.separatedAdd :=
  A.separatedAdd_lipschitzWith.uniformContinuous

/-- Descended addition is associative after metric separation. -/
theorem separatedAdd_assoc (A : XBallTheoryModel.{u})
    (x y z : A.SeparatedDirectedPoint) :
    A.separatedAdd (A.separatedAdd x y) z =
      A.separatedAdd x (A.separatedAdd y z) := by
  refine Quotient.inductionOn' x ?_
  intro xRepresentative
  refine Quotient.inductionOn' y ?_
  intro yRepresentative
  refine Quotient.inductionOn' z ?_
  intro zRepresentative
  rcases xRepresentative with ⟨r, x⟩
  rcases yRepresentative with ⟨s, y⟩
  rcases zRepresentative with ⟨t, z⟩
  change A.separatedAdd
      (A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
        (A.toSeparatedDirectedPoint ⟨s, y⟩))
      (A.toSeparatedDirectedPoint ⟨t, z⟩) =
    A.separatedAdd (A.toSeparatedDirectedPoint ⟨r, x⟩)
      (A.separatedAdd (A.toSeparatedDirectedPoint ⟨s, y⟩)
        (A.toSeparatedDirectedPoint ⟨t, z⟩))
  rw [A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint]
  let target := addAssocTarget r s t
  let hleft : (r + s) + t ≤ target :=
    le_add_of_nonneg_right (zero_le (r + (s + t)))
  let hright : r + (s + t) ≤ target :=
    le_add_of_nonneg_left (zero_le ((r + s) + t))
  let leftValue := A.model.add (r + s) t (A.model.add r s (x, y), z)
  let rightValue := A.model.add r (s + t) (x, A.model.add s t (y, z))
  calc
    A.toSeparatedDirectedPoint
        (A.directedAdd (A.directedAdd ⟨r, x⟩ ⟨s, y⟩) ⟨t, z⟩) =
      A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hleft leftValue⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hleft leftValue).symm
    _ = A.toSeparatedDirectedPoint
        ⟨target, A.model.inclusion hright rightValue⟩ := by
      rw [A.toSeparatedDirectedPoint_eq_iff]
      apply A.directedDistance_sameRadius_eq_zero
      exact dist_add_assoc_eq_zero_of_sameCompleteTheory
        A.model A.sameCompleteTheory r s t x y z
    _ = A.toSeparatedDirectedPoint
        (A.directedAdd ⟨r, x⟩ (A.directedAdd ⟨s, y⟩ ⟨t, z⟩)) :=
      A.toSeparatedDirectedPoint_inclusion hright rightValue

noncomputable instance (A : XBallTheoryModel.{u}) :
    Zero A.SeparatedDirectedPoint where
  zero := A.separatedZero

noncomputable instance (A : XBallTheoryModel.{u}) :
    Neg A.SeparatedDirectedPoint where
  neg := A.separatedNeg

noncomputable instance (A : XBallTheoryModel.{u}) :
    Add A.SeparatedDirectedPoint where
  add := A.separatedAdd

/-- The metric-separated directed union is an additive commutative group.
Every group axiom used here was transferred from an explicit typed sentence
of the complete X ball theory. -/
noncomputable instance (A : XBallTheoryModel.{u}) :
    AddCommGroup A.SeparatedDirectedPoint :=
  { AddGroup.ofLeftAxioms
      (fun x y z ↦ A.separatedAdd_assoc x y z)
      (fun x ↦ A.separatedZero_add x)
      (fun x ↦ A.separatedNeg_add x) with
    add_comm := fun x y ↦ A.separatedAdd_comm x y }

end XBallTheoryModel

end

end NormFormula.X.BallLanguage
