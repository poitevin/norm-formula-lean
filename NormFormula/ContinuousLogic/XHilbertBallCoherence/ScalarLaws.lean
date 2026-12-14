import NormFormula.ContinuousLogic.XHilbertBallCoherence.AdditiveLaws

/-!
# Transferred rational scalar laws

This is a supporting layer of `XHilbertBallCoherence`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic

universe u

/-! ## Rational scalar identities -/

/-- Common comparison radius for `1 • x` and `x`. -/
def oneSmulTarget (r : ℚ≥0) : ℚ≥0 :=
  (1 : ℚ).nnabs * r + r

/-- Failure of scalar identity after both terms are included into a common
radius sort. -/
def oneSmulFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion (le_add_of_nonneg_right (zero_le r))
      (.smul 1 (.variable 0)))
    (.inclusion (le_add_of_nonneg_left
      (zero_le ((1 : ℚ).nnabs * r))) (.variable 0))

def oneSmulSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (oneSmulFormula r)

theorem oneSmulFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (oneSmulFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (((1 : ℚ) : ℝ) • (assignment 0).1) (assignment 0).1 /
      rationalBallMetricBound (oneSmulTarget r) = 0
  simp

@[simp] theorem oneSmulSentence_value (r : ℚ≥0) :
    (oneSmulSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (oneSmulFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (oneSmulFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (oneSmulFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

theorem dist_one_smul_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist
        (M.inclusion (le_add_of_nonneg_right (zero_le r))
          (M.smul 1 r x))
        (M.inclusion (le_add_of_nonneg_left
          (zero_le ((1 : ℚ).nnabs * r))) x) = 0 := by
  have hsentence : (oneSmulSentence r).value M = zeroTruthValue := by
    calc
      (oneSmulSentence r).value M =
          (oneSmulSentence r).value expansionStructure :=
        (hTheory (oneSmulSentence r)).symm
      _ = zeroTruthValue := oneSmulSentence_value r
  have hle := realize_le_unarySentence M r (oneSmulFormula r) x
  change (oneSmulFormula r).realize M _ ≤
    (oneSmulSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (oneSmulFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((oneSmulFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion (le_add_of_nonneg_right (zero_le r)) (M.smul 1 r x))
      (M.inclusion (le_add_of_nonneg_left
        (zero_le ((1 : ℚ).nnabs * r))) x) /
          M.sortBound (oneSmulTarget r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (oneSmulTarget r)))

/-- Common comparison radius for `(q*p) • x` and `q • (p • x)`. -/
def mulSmulTarget (q p : ℚ) (r : ℚ≥0) : ℚ≥0 :=
  (q * p).nnabs * r + q.nnabs * (p.nnabs * r)

/-- Failure of scalar composition after both terms are included into a
common radius sort. -/
def mulSmulFormula (q p : ℚ) (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion
      (le_add_of_nonneg_right (zero_le (q.nnabs * (p.nnabs * r))))
      (.smul (q * p) (.variable 0)))
    (.inclusion
      (le_add_of_nonneg_left (zero_le ((q * p).nnabs * r)))
      (.smul q (.smul p (.variable 0))))

def mulSmulSentence (q p : ℚ) (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (mulSmulFormula q p r)

theorem mulSmulFormula_realize (q p : ℚ) (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (mulSmulFormula q p r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist (((q * p : ℚ) : ℝ) • (assignment 0).1)
      ((q : ℝ) • ((p : ℝ) • (assignment 0).1)) /
        rationalBallMetricBound (mulSmulTarget q p r) = 0
  simp [mul_smul]

@[simp] theorem mulSmulSentence_value (q p : ℚ) (r : ℚ≥0) :
    (mulSmulSentence q p r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (mulSmulFormula q p r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (mulSmulFormula_realize q p r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (mulSmulFormula q p r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

theorem dist_mul_smul_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (q p : ℚ) (r : ℚ≥0) (x : M.Ball r) :
    dist
        (M.inclusion
          (le_add_of_nonneg_right (zero_le (q.nnabs * (p.nnabs * r))))
          (M.smul (q * p) r x))
        (M.inclusion
          (le_add_of_nonneg_left (zero_le ((q * p).nnabs * r)))
          (M.smul q (p.nnabs * r) (M.smul p r x))) = 0 := by
  have hsentence :
      (mulSmulSentence q p r).value M = zeroTruthValue := by
    calc
      (mulSmulSentence q p r).value M =
          (mulSmulSentence q p r).value expansionStructure :=
        (hTheory (mulSmulSentence q p r)).symm
      _ = zeroTruthValue := mulSmulSentence_value q p r
  have hle := realize_le_unarySentence M r (mulSmulFormula q p r) x
  change (mulSmulFormula q p r).realize M _ ≤
    (mulSmulSentence q p r).value M at hle
  rw [hsentence] at hle
  have hzero : (mulSmulFormula q p r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((mulSmulFormula q p r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion
        (le_add_of_nonneg_right (zero_le (q.nnabs * (p.nnabs * r))))
        (M.smul (q * p) r x))
      (M.inclusion
        (le_add_of_nonneg_left (zero_le ((q * p).nnabs * r)))
        (M.smul q (p.nnabs * r) (M.smul p r x))) /
          M.sortBound (mulSmulTarget q p r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (mulSmulTarget q p r)))

/-- Common comparison radius for `q • (x + y)` and `q • x + q • y`. -/
def smulAddTarget (q : ℚ) (r s : ℚ≥0) : ℚ≥0 :=
  q.nnabs * (r + s) + (q.nnabs * r + q.nnabs * s)

/-- Failure of scalar multiplication to distribute over vector addition,
after both terms are included into a common radius sort. -/
def smulAddFormula (q : ℚ) (r s : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, s] : BallContext 2) :=
  .distance
    (.inclusion
      (le_add_of_nonneg_right (zero_le (q.nnabs * r + q.nnabs * s)))
      (.smul q (.add (.variable 0) (.variable 1))))
    (.inclusion
      (le_add_of_nonneg_left (zero_le (q.nnabs * (r + s))))
      (.add (.smul q (.variable 0)) (.smul q (.variable 1))))

def smulAddSentence (q : ℚ) (r s : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup s (.iSup r (smulAddFormula q r s))

theorem realize_le_smulAddSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (q : ℚ) (r s : ℚ≥0) (x : M.Ball r) (y : M.Ball s) :
    (smulAddFormula q r s).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (smulAddSentence q r s).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (smulAddFormula q r s).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball s ↦ ⨆ w : M.Ball r,
        (smulAddFormula q r s).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

theorem smulAddFormula_realize (q : ℚ) (r s : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, s] : BallContext 2)) :
    (smulAddFormula q r s).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      ((q : ℝ) • ((assignment 0).1 + (assignment 1).1))
      (((q : ℝ) • (assignment 0).1) +
        ((q : ℝ) • (assignment 1).1)) /
        rationalBallMetricBound (smulAddTarget q r s) = 0
  simp [smul_add]

@[simp] theorem smulAddSentence_value (q : ℚ) (r s : ℚ≥0) :
    (smulAddSentence q r s).value expansionStructure = zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (smulAddFormula q r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (smulAddFormula_realize q r s
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (smulAddFormula q r s).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

theorem dist_smul_add_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (q : ℚ) (r s : ℚ≥0) (x : M.Ball r) (y : M.Ball s) :
    dist
        (M.inclusion
          (le_add_of_nonneg_right (zero_le (q.nnabs * r + q.nnabs * s)))
          (M.smul q (r + s) (M.add r s (x, y))))
        (M.inclusion
          (le_add_of_nonneg_left (zero_le (q.nnabs * (r + s))))
          (M.add (q.nnabs * r) (q.nnabs * s)
            (M.smul q r x, M.smul q s y))) = 0 := by
  have hsentence :
      (smulAddSentence q r s).value M = zeroTruthValue := by
    calc
      (smulAddSentence q r s).value M =
          (smulAddSentence q r s).value expansionStructure :=
        (hTheory (smulAddSentence q r s)).symm
      _ = zeroTruthValue := smulAddSentence_value q r s
  have hle := realize_le_smulAddSentence M q r s x y
  rw [hsentence] at hle
  have hzero : (smulAddFormula q r s).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((smulAddFormula q r s).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion
        (le_add_of_nonneg_right (zero_le (q.nnabs * r + q.nnabs * s)))
        (M.smul q (r + s) (M.add r s (x, y))))
      (M.inclusion
        (le_add_of_nonneg_left (zero_le (q.nnabs * (r + s))))
        (M.add (q.nnabs * r) (q.nnabs * s)
          (M.smul q r x, M.smul q s y))) /
          M.sortBound (smulAddTarget q r s) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (smulAddTarget q r s)))

/-- Common comparison radius for `(q + p) • x` and `q • x + p • x`. -/
def addSmulTarget (q p : ℚ) (r : ℚ≥0) : ℚ≥0 :=
  (q + p).nnabs * r + (q.nnabs * r + p.nnabs * r)

/-- Failure of rational scalar addition to distribute over a vector, after
both terms are included into a common radius sort. -/
def addSmulFormula (q p : ℚ) (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion
      (le_add_of_nonneg_right (zero_le (q.nnabs * r + p.nnabs * r)))
      (.smul (q + p) (.variable 0)))
    (.inclusion
      (le_add_of_nonneg_left (zero_le ((q + p).nnabs * r)))
      (.add (.smul q (.variable 0)) (.smul p (.variable 0))))

def addSmulSentence (q p : ℚ) (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (addSmulFormula q p r)

theorem addSmulFormula_realize (q p : ℚ) (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (addSmulFormula q p r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (((q + p : ℚ) : ℝ) • (assignment 0).1)
      (((q : ℝ) • (assignment 0).1) +
        ((p : ℝ) • (assignment 0).1)) /
        rationalBallMetricBound (addSmulTarget q p r) = 0
  norm_cast
  simp [add_smul]

@[simp] theorem addSmulSentence_value (q p : ℚ) (r : ℚ≥0) :
    (addSmulSentence q p r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (addSmulFormula q p r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (addSmulFormula_realize q p r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (addSmulFormula q p r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

theorem dist_add_smul_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (q p : ℚ) (r : ℚ≥0) (x : M.Ball r) :
    dist
        (M.inclusion
          (le_add_of_nonneg_right (zero_le (q.nnabs * r + p.nnabs * r)))
          (M.smul (q + p) r x))
        (M.inclusion
          (le_add_of_nonneg_left (zero_le ((q + p).nnabs * r)))
          (M.add (q.nnabs * r) (p.nnabs * r)
            (M.smul q r x, M.smul p r x))) = 0 := by
  have hsentence :
      (addSmulSentence q p r).value M = zeroTruthValue := by
    calc
      (addSmulSentence q p r).value M =
          (addSmulSentence q p r).value expansionStructure :=
        (hTheory (addSmulSentence q p r)).symm
      _ = zeroTruthValue := addSmulSentence_value q p r
  have hle := realize_le_unarySentence M r (addSmulFormula q p r) x
  change (addSmulFormula q p r).realize M _ ≤
    (addSmulSentence q p r).value M at hle
  rw [hsentence] at hle
  have hzero : (addSmulFormula q p r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((addSmulFormula q p r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion
        (le_add_of_nonneg_right (zero_le (q.nnabs * r + p.nnabs * r)))
        (M.smul (q + p) r x))
      (M.inclusion
        (le_add_of_nonneg_left (zero_le ((q + p).nnabs * r)))
        (M.add (q.nnabs * r) (p.nnabs * r)
          (M.smul q r x, M.smul p r x))) /
          M.sortBound (addSmulTarget q p r) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (addSmulTarget q p r)))

end

end NormFormula.X.BallLanguage
