import NormFormula.ContinuousLogic.XHilbertBallCoherence.ScalarLaws

/-!
# Metric compatibility of addition and rational scalars

This is a supporting layer of `XHilbertBallCoherence`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic

universe u

/-! ## Metric compatibility of addition -/

/-- Scale converting normalized distance in the radius-`r` sort to
normalized distance after translation into the radius-`r+s` sort. -/
def addRightDistanceScale (r s : ℚ≥0) : ℝ :=
  rationalBallMetricBound r / rationalBallMetricBound (r + s)

theorem addRightDistanceScale_nonneg (r s : ℚ≥0) :
    0 ≤ addRightDistanceScale r s :=
  div_nonneg (rationalBallMetricBound_pos r).le
    (rationalBallMetricBound_pos (r + s)).le

theorem addRightDistanceScale_le_one (r s : ℚ≥0) :
    addRightDistanceScale r s ≤ 1 := by
  apply (div_le_one (rationalBallMetricBound_pos (r + s))).2
  exact rationalBallMetricBound_mono
    (le_add_of_nonneg_right (zero_le s))

/-- Failure of right translation to preserve the normalization-corrected
distance. -/
def addRightDistanceFormula (r s : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, r, s] : BallContext 3) :=
  .connective
    (scaledAbsoluteDifferenceConnective
      (addRightDistanceScale r s)
      (addRightDistanceScale_nonneg r s)
      (addRightDistanceScale_le_one r s))
    ![
      .distance
        (.add (.variable 0) (.variable 2))
        (.add (.variable 1) (.variable 2)),
      .distance (.variable 0) (.variable 1)]

def addRightDistanceSentence (r s : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup s (.iSup r (.iSup r (addRightDistanceFormula r s)))

theorem realize_le_addRightDistanceSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (r s : ℚ≥0) (x y : M.Ball r) (z : M.Ball s) :
    (addRightDistanceFormula r s).realize M
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i)))) ≤
      (addRightDistanceSentence r s).value M := by
  apply le_trans
  · exact le_iSup
      (fun w : M.Ball r ↦
        (addRightDistanceFormula r s).realize M
          (Fin.cons w (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) x
  · apply le_trans
    · exact le_iSup
        (fun w : M.Ball r ↦ ⨆ v : M.Ball r,
          (addRightDistanceFormula r s).realize M
            (Fin.cons v (Fin.cons w (Fin.cons z
              (fun i : Fin 0 ↦ nomatch i))))) y
    · exact le_iSup
        (fun w : M.Ball s ↦ ⨆ v : M.Ball r, ⨆ u : M.Ball r,
          (addRightDistanceFormula r s).realize M
            (Fin.cons u (Fin.cons v (Fin.cons w
              (fun i : Fin 0 ↦ nomatch i))))) z

theorem addRightDistanceFormula_realize (r s : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, r, s] : BallContext 3)) :
    (addRightDistanceFormula r s).realize expansionStructure assignment =
      zeroTruthValue := by
  apply (scaledAbsoluteDifferenceConnective_eq_zero_iff _ _ _ _).2
  change dist ((assignment 0).1 + (assignment 2).1)
        ((assignment 1).1 + (assignment 2).1) /
      rationalBallMetricBound (r + s) =
    addRightDistanceScale r s *
      (dist (assignment 0).1 (assignment 1).1 /
        rationalBallMetricBound r)
  rw [dist_add_right]
  unfold addRightDistanceScale
  field_simp [ne_of_gt (rationalBallMetricBound_pos r),
    ne_of_gt (rationalBallMetricBound_pos (r + s))]

@[simp] theorem addRightDistanceSentence_value (r s : ℚ≥0) :
    (addRightDistanceSentence r s).value expansionStructure =
      zeroTruthValue := by
  change (⨆ z : expansionStructure.Ball s,
      ⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (addRightDistanceFormula r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun z ↦ iSup_le fun y ↦ iSup_le fun x ↦
      (addRightDistanceFormula_realize r s
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i))))).le
  · exact ((⨆ z : expansionStructure.Ball s,
      ⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (addRightDistanceFormula r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) : TruthValue).2.1

/-- In every model of the complete typed X theory, right translation
preserves the reconstruction's normalization-corrected distance. -/
theorem addition_preserves_rescaledDistance_right_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r s : ℚ≥0) (x y : M.Ball r) (z : M.Ball s) :
    rationalBallMetricBound (r + s) *
        (dist (M.add r s (x, z)) (M.add r s (y, z)) /
          M.sortBound (r + s)) =
      rationalBallMetricBound r * (dist x y / M.sortBound r) := by
  have hsentence :
      (addRightDistanceSentence r s).value M = zeroTruthValue := by
    calc
      (addRightDistanceSentence r s).value M =
          (addRightDistanceSentence r s).value expansionStructure :=
        (hTheory (addRightDistanceSentence r s)).symm
      _ = zeroTruthValue := addRightDistanceSentence_value r s
  have hle := realize_le_addRightDistanceSentence M r s x y z
  rw [hsentence] at hle
  have hzero : (addRightDistanceFormula r s).realize M
      (Fin.cons x (Fin.cons y (Fin.cons z
        (fun i : Fin 0 ↦ nomatch i)))) = zeroTruthValue :=
    le_antisymm hle
      ((addRightDistanceFormula r s).realize M
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i))))).2.1
  have hscaled :=
    (scaledAbsoluteDifferenceConnective_eq_zero_iff
      (addRightDistanceScale r s)
      (addRightDistanceScale_nonneg r s)
      (addRightDistanceScale_le_one r s) _).1 hzero
  change dist (M.add r s (x, z)) (M.add r s (y, z)) /
      M.sortBound (r + s) =
    addRightDistanceScale r s * (dist x y / M.sortBound r) at hscaled
  rw [hscaled]
  unfold addRightDistanceScale
  field_simp [ne_of_gt (rationalBallMetricBound_pos (r + s))]

/-! ## Metric compatibility of rational scalar multiplication -/

/-- Coefficient converting normalized input distance into the sharp upper
bound for normalized distance after multiplication by `q`. -/
def smulDistanceScale (q : ℚ) (r : ℚ≥0) : ℝ :=
  (q.nnabs : ℝ) * rationalBallMetricBound r /
    rationalBallMetricBound (q.nnabs * r)

theorem smulDistanceScale_nonneg (q : ℚ) (r : ℚ≥0) :
    0 ≤ smulDistanceScale q r := by
  exact div_nonneg
    (mul_nonneg (NNRat.cast_nonneg q.nnabs)
      (rationalBallMetricBound_pos r).le)
    (rationalBallMetricBound_pos (q.nnabs * r)).le

/-- Failure of multiplication by `q` to satisfy its sharp reconstructed
distance bound. -/
def smulDistanceFormula (q : ℚ) (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, r] : BallContext 2) :=
  .connective
    (scaledOrderViolationConnective
      (smulDistanceScale q r) (smulDistanceScale_nonneg q r))
    ![
      .distance (.smul q (.variable 0)) (.smul q (.variable 1)),
      .distance (.variable 0) (.variable 1)]

def smulDistanceSentence (q : ℚ) (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (.iSup r (smulDistanceFormula q r))

theorem realize_le_smulDistanceSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (q : ℚ) (r : ℚ≥0) (x y : M.Ball r) :
    (smulDistanceFormula q r).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (smulDistanceSentence q r).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (smulDistanceFormula q r).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball r ↦ ⨆ w : M.Ball r,
        (smulDistanceFormula q r).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

theorem smulDistanceFormula_realize (q : ℚ) (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, r] : BallContext 2)) :
    (smulDistanceFormula q r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply (scaledOrderViolationConnective_eq_zero_iff _ _ _).2
  change dist ((q : ℝ) • (assignment 0).1)
        ((q : ℝ) • (assignment 1).1) /
      rationalBallMetricBound (q.nnabs * r) ≤
    smulDistanceScale q r *
      (dist (assignment 0).1 (assignment 1).1 /
        rationalBallMetricBound r)
  rw [dist_smul₀, Real.norm_eq_abs]
  have hq : |(q : ℝ)| = (q.nnabs : ℝ) := by norm_cast
  rw [hq]
  unfold smulDistanceScale
  field_simp [ne_of_gt (rationalBallMetricBound_pos r),
    ne_of_gt (rationalBallMetricBound_pos (q.nnabs * r))]
  exact le_rfl

@[simp] theorem smulDistanceSentence_value (q : ℚ) (r : ℚ≥0) :
    (smulDistanceSentence q r).value expansionStructure =
      zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (smulDistanceFormula q r).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (smulDistanceFormula_realize q r
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (smulDistanceFormula q r).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

/-- Every fixed rational scalar map satisfies its sharp reconstructed
distance bound in every model of the complete typed X theory. -/
theorem smul_rescaledDistance_le_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (q : ℚ) (r : ℚ≥0) (x y : M.Ball r) :
    rationalBallMetricBound (q.nnabs * r) *
        (dist (M.smul q r x) (M.smul q r y) /
          M.sortBound (q.nnabs * r)) ≤
      (q.nnabs : ℝ) *
        (rationalBallMetricBound r * (dist x y / M.sortBound r)) := by
  have hsentence :
      (smulDistanceSentence q r).value M = zeroTruthValue := by
    calc
      (smulDistanceSentence q r).value M =
          (smulDistanceSentence q r).value expansionStructure :=
        (hTheory (smulDistanceSentence q r)).symm
      _ = zeroTruthValue := smulDistanceSentence_value q r
  have hle := realize_le_smulDistanceSentence M q r x y
  rw [hsentence] at hle
  have hzero : (smulDistanceFormula q r).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((smulDistanceFormula q r).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hscaled :=
    (scaledOrderViolationConnective_eq_zero_iff
      (smulDistanceScale q r) (smulDistanceScale_nonneg q r) _).1 hzero
  change dist (M.smul q r x) (M.smul q r y) /
      M.sortBound (q.nnabs * r) ≤
    smulDistanceScale q r * (dist x y / M.sortBound r) at hscaled
  calc
    rationalBallMetricBound (q.nnabs * r) *
        (dist (M.smul q r x) (M.smul q r y) /
          M.sortBound (q.nnabs * r)) ≤
      rationalBallMetricBound (q.nnabs * r) *
        (smulDistanceScale q r * (dist x y / M.sortBound r)) :=
      mul_le_mul_of_nonneg_left hscaled
        (rationalBallMetricBound_pos (q.nnabs * r)).le
    _ = (q.nnabs : ℝ) *
        (rationalBallMetricBound r * (dist x y / M.sortBound r)) := by
      unfold smulDistanceScale
      field_simp [ne_of_gt (rationalBallMetricBound_pos (q.nnabs * r))]

end

end NormFormula.X.BallLanguage
