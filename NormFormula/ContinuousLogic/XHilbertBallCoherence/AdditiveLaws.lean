import NormFormula.ContinuousLogic.XHilbertBallCoherence.Operations

/-!
# Transferred additive group laws

This is a supporting layer of `XHilbertBallCoherence`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic

universe u

/-! ## First transferred algebraic identity -/

/-- Failure of involutive negation in one radius sort. -/
def negNegFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance (.neg (.neg (.variable 0))) (.variable 0)

/-- Universal involutive-negation sentence at radius `r`. -/
def negNegSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (negNegFormula r)

/-- Double negation has zero discrepancy in the distinguished X expansion. -/
theorem negNegFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (negNegFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (-(-((assignment 0).1))) (assignment 0).1 /
      rationalBallMetricBound r = 0
  simp

/-- Involutive negation is a zero-valued sentence of the distinguished X
complete theory. -/
@[simp] theorem negNegSentence_value (r : ℚ≥0) :
    (negNegSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (negNegFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (negNegFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (negNegFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Every model of the complete typed X theory has involutive negation up to
zero pseudodistance. -/
theorem dist_neg_neg_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.neg r (M.neg r x)) x = 0 := by
  have hsentence : (negNegSentence r).value M = zeroTruthValue := by
    calc
      (negNegSentence r).value M =
          (negNegSentence r).value expansionStructure :=
        (hTheory (negNegSentence r)).symm
      _ = zeroTruthValue := negNegSentence_value r
  have hle := realize_le_unarySentence M r (negNegFormula r) x
  change (negNegFormula r).realize M _ ≤
    (negNegSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (negNegFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((negNegFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.neg r (M.neg r x)) x / M.sortBound r = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos r))

/-- Failure of the right zero law, compared in the radius `r+r` sort. -/
def addZeroFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.add (.variable 0) (.zero r))
    (.inclusion (le_add_of_nonneg_right (zero_le r)) (.variable 0))

/-- Failure of the left zero law, compared in the radius `r+r` sort. -/
def zeroAddFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.add (.zero r) (.variable 0))
    (.inclusion (le_add_of_nonneg_left (zero_le r)) (.variable 0))

def addZeroSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (addZeroFormula r)

def zeroAddSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (zeroAddFormula r)

theorem addZeroFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (addZeroFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist ((assignment 0).1 + 0) (assignment 0).1 /
      rationalBallMetricBound (r + r) = 0
  simp

theorem zeroAddFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (zeroAddFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (0 + (assignment 0).1) (assignment 0).1 /
      rationalBallMetricBound (r + r) = 0
  simp

@[simp] theorem addZeroSentence_value (r : ℚ≥0) :
    (addZeroSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (addZeroFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (addZeroFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (addZeroFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

@[simp] theorem zeroAddSentence_value (r : ℚ≥0) :
    (zeroAddSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (zeroAddFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (zeroAddFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (zeroAddFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

theorem dist_add_zero_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.add r r (x, M.zero r))
      (M.inclusion (le_add_of_nonneg_right (zero_le r)) x) = 0 := by
  have hsentence : (addZeroSentence r).value M = zeroTruthValue := by
    calc
      (addZeroSentence r).value M =
          (addZeroSentence r).value expansionStructure :=
        (hTheory (addZeroSentence r)).symm
      _ = zeroTruthValue := addZeroSentence_value r
  have hle := realize_le_unarySentence M r (addZeroFormula r) x
  change (addZeroFormula r).realize M _ ≤
    (addZeroSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (addZeroFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((addZeroFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.add r r (x, M.zero r))
      (M.inclusion (le_add_of_nonneg_right (zero_le r)) x) /
        M.sortBound (r + r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (r + r)))

theorem dist_zero_add_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.add r r (M.zero r, x))
      (M.inclusion (le_add_of_nonneg_left (zero_le r)) x) = 0 := by
  have hsentence : (zeroAddSentence r).value M = zeroTruthValue := by
    calc
      (zeroAddSentence r).value M =
          (zeroAddSentence r).value expansionStructure :=
        (hTheory (zeroAddSentence r)).symm
      _ = zeroTruthValue := zeroAddSentence_value r
  have hle := realize_le_unarySentence M r (zeroAddFormula r) x
  change (zeroAddFormula r).realize M _ ≤
    (zeroAddSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (zeroAddFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((zeroAddFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.add r r (M.zero r, x))
      (M.inclusion (le_add_of_nonneg_left (zero_le r)) x) /
        M.sortBound (r + r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (r + r)))

/-- Failure of right additive cancellation in the radius `r+r` sort. -/
def addNegFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.add (.variable 0) (.neg (.variable 0)))
    (.zero (r + r))

/-- Failure of left additive cancellation in the radius `r+r` sort. -/
def negAddFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.add (.neg (.variable 0)) (.variable 0))
    (.zero (r + r))

def addNegSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (addNegFormula r)

def negAddSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (negAddFormula r)

theorem addNegFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (addNegFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist ((assignment 0).1 + -((assignment 0).1)) 0 /
      rationalBallMetricBound (r + r) = 0
  simp

theorem negAddFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (negAddFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (-((assignment 0).1) + (assignment 0).1) 0 /
      rationalBallMetricBound (r + r) = 0
  simp

@[simp] theorem addNegSentence_value (r : ℚ≥0) :
    (addNegSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (addNegFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (addNegFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (addNegFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

@[simp] theorem negAddSentence_value (r : ℚ≥0) :
    (negAddSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (negAddFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (negAddFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (negAddFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

theorem dist_add_neg_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.add r r (x, M.neg r x)) (M.zero (r + r)) = 0 := by
  have hsentence : (addNegSentence r).value M = zeroTruthValue := by
    calc
      (addNegSentence r).value M =
          (addNegSentence r).value expansionStructure :=
        (hTheory (addNegSentence r)).symm
      _ = zeroTruthValue := addNegSentence_value r
  have hle := realize_le_unarySentence M r (addNegFormula r) x
  change (addNegFormula r).realize M _ ≤
    (addNegSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (addNegFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((addNegFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.add r r (x, M.neg r x)) (M.zero (r + r)) /
      M.sortBound (r + r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (r + r)))

theorem dist_neg_add_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.add r r (M.neg r x, x)) (M.zero (r + r)) = 0 := by
  have hsentence : (negAddSentence r).value M = zeroTruthValue := by
    calc
      (negAddSentence r).value M =
          (negAddSentence r).value expansionStructure :=
        (hTheory (negAddSentence r)).symm
      _ = zeroTruthValue := negAddSentence_value r
  have hle := realize_le_unarySentence M r (negAddFormula r) x
  change (negAddFormula r).realize M _ ≤
    (negAddSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (negAddFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((negAddFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.add r r (M.neg r x, x)) (M.zero (r + r)) /
      M.sortBound (r + r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (r + r)))

/-- Common comparison radius for the two orders of a binary sum. -/
def addCommTarget (r s : ℚ≥0) : ℚ≥0 :=
  (r + s) + (s + r)

/-- Failure of commutativity after both sums are included into a common
radius sort. -/
def addCommFormula (r s : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, s] : BallContext 2) :=
  .distance
    (.inclusion (le_add_of_nonneg_right (zero_le (s + r)))
      (.add (.variable 0) (.variable 1)))
    (.inclusion (le_add_of_nonneg_left (zero_le (r + s)))
      (.add (.variable 1) (.variable 0)))

def addCommSentence (r s : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup s (.iSup r (addCommFormula r s))

theorem realize_le_addCommSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (r s : ℚ≥0) (x : M.Ball r) (y : M.Ball s) :
    (addCommFormula r s).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (addCommSentence r s).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (addCommFormula r s).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball s ↦ ⨆ w : M.Ball r,
        (addCommFormula r s).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

theorem addCommFormula_realize (r s : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, s] : BallContext 2)) :
    (addCommFormula r s).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist ((assignment 0).1 + (assignment 1).1)
      ((assignment 1).1 + (assignment 0).1) /
        rationalBallMetricBound (addCommTarget r s) = 0
  rw [add_comm]
  simp

@[simp] theorem addCommSentence_value (r s : ℚ≥0) :
    (addCommSentence r s).value expansionStructure = zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (addCommFormula r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (addCommFormula_realize r s
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (addCommFormula r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

theorem dist_add_comm_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r s : ℚ≥0) (x : M.Ball r) (y : M.Ball s) :
    dist
        (M.inclusion (le_add_of_nonneg_right (zero_le (s + r)))
          (M.add r s (x, y)))
        (M.inclusion (le_add_of_nonneg_left (zero_le (r + s)))
          (M.add s r (y, x))) = 0 := by
  have hsentence : (addCommSentence r s).value M = zeroTruthValue := by
    calc
      (addCommSentence r s).value M =
          (addCommSentence r s).value expansionStructure :=
        (hTheory (addCommSentence r s)).symm
      _ = zeroTruthValue := addCommSentence_value r s
  have hle := realize_le_addCommSentence M r s x y
  rw [hsentence] at hle
  have hzero : (addCommFormula r s).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((addCommFormula r s).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion (le_add_of_nonneg_right (zero_le (s + r)))
        (M.add r s (x, y)))
      (M.inclusion (le_add_of_nonneg_left (zero_le (r + s)))
        (M.add s r (y, x))) / M.sortBound (addCommTarget r s) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (addCommTarget r s)))

/-- Common comparison radius for the two parenthesizations of a triple sum. -/
def addAssocTarget (r s t : ℚ≥0) : ℚ≥0 :=
  ((r + s) + t) + (r + (s + t))

/-- Failure of associativity after both triple sums are included into one
common radius sort. -/
def addAssocFormula (r s t : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, s, t] : BallContext 3) :=
  .distance
    (.inclusion (le_add_of_nonneg_right (zero_le (r + (s + t))))
      (.add (.add (.variable 0) (.variable 1)) (.variable 2)))
    (.inclusion (le_add_of_nonneg_left (zero_le ((r + s) + t)))
      (.add (.variable 0) (.add (.variable 1) (.variable 2))))

def addAssocSentence (r s t : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup t (.iSup s (.iSup r (addAssocFormula r s t)))

theorem realize_le_addAssocSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (r s t : ℚ≥0) (x : M.Ball r) (y : M.Ball s) (z : M.Ball t) :
    (addAssocFormula r s t).realize M
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i)))) ≤
      (addAssocSentence r s t).value M := by
  apply le_trans
  · exact le_iSup
      (fun w : M.Ball r ↦
        (addAssocFormula r s t).realize M
          (Fin.cons w (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) x
  · apply le_trans
    · exact le_iSup
        (fun w : M.Ball s ↦ ⨆ v : M.Ball r,
          (addAssocFormula r s t).realize M
            (Fin.cons v (Fin.cons w (Fin.cons z
              (fun i : Fin 0 ↦ nomatch i))))) y
    · exact le_iSup
        (fun w : M.Ball t ↦ ⨆ v : M.Ball s, ⨆ u : M.Ball r,
          (addAssocFormula r s t).realize M
            (Fin.cons u (Fin.cons v (Fin.cons w
              (fun i : Fin 0 ↦ nomatch i))))) z

theorem addAssocFormula_realize (r s t : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, s, t] : BallContext 3)) :
    (addAssocFormula r s t).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (((assignment 0).1 + (assignment 1).1) + (assignment 2).1)
      ((assignment 0).1 + ((assignment 1).1 + (assignment 2).1)) /
        rationalBallMetricBound (addAssocTarget r s t) = 0
  rw [add_assoc]
  simp

@[simp] theorem addAssocSentence_value (r s t : ℚ≥0) :
    (addAssocSentence r s t).value expansionStructure = zeroTruthValue := by
  change (⨆ z : expansionStructure.Ball t,
      ⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (addAssocFormula r s t).realize expansionStructure
          (Fin.cons x (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun z ↦ iSup_le fun y ↦ iSup_le fun x ↦
      (addAssocFormula_realize r s t
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i))))).le
  · exact ((⨆ z : expansionStructure.Ball t,
      ⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (addAssocFormula r s t).realize expansionStructure
          (Fin.cons x (Fin.cons y (Fin.cons z
            (fun i : Fin 0 ↦ nomatch i))))) : TruthValue).2.1

theorem dist_add_assoc_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r s t : ℚ≥0) (x : M.Ball r) (y : M.Ball s) (z : M.Ball t) :
    dist
        (M.inclusion (le_add_of_nonneg_right (zero_le (r + (s + t))))
          (M.add (r + s) t (M.add r s (x, y), z)))
        (M.inclusion (le_add_of_nonneg_left (zero_le ((r + s) + t)))
          (M.add r (s + t) (x, M.add s t (y, z)))) = 0 := by
  have hsentence :
      (addAssocSentence r s t).value M = zeroTruthValue := by
    calc
      (addAssocSentence r s t).value M =
          (addAssocSentence r s t).value expansionStructure :=
        (hTheory (addAssocSentence r s t)).symm
      _ = zeroTruthValue := addAssocSentence_value r s t
  have hle := realize_le_addAssocSentence M r s t x y z
  rw [hsentence] at hle
  have hzero : (addAssocFormula r s t).realize M
      (Fin.cons x (Fin.cons y (Fin.cons z
        (fun i : Fin 0 ↦ nomatch i)))) = zeroTruthValue :=
    le_antisymm hle
      ((addAssocFormula r s t).realize M
        (Fin.cons x (Fin.cons y (Fin.cons z
          (fun i : Fin 0 ↦ nomatch i))))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion (le_add_of_nonneg_right (zero_le (r + (s + t))))
        (M.add (r + s) t (M.add r s (x, y), z)))
      (M.inclusion (le_add_of_nonneg_left (zero_le ((r + s) + t)))
        (M.add r (s + t) (x, M.add s t (y, z)))) /
          M.sortBound (addAssocTarget r s t) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (addAssocTarget r s t)))

end

end NormFormula.X.BallLanguage
