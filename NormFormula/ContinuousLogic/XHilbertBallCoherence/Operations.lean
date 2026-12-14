import NormFormula.ContinuousLogic.XHilbertBallCoherence.Inclusions

/-!
# Rational homogeneity and inclusion compatibility

This is a supporting layer of `XHilbertBallCoherence`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic

universe u

/-! ## Rational homogeneity of the auxiliary-Hilbert predicate -/

/-- A positive common denominator used to compare the independently
normalized input and output Hilbert predicates of a rational scalar term. -/
def smulHilbertNormDenominator (q : ℚ) (r : ℚ≥0) : ℝ :=
  rationalBallMetricBound (q.nnabs * r) +
    (q.nnabs : ℝ) * rationalBallMetricBound r

theorem smulHilbertNormDenominator_pos (q : ℚ) (r : ℚ≥0) :
    0 < smulHilbertNormDenominator q r := by
  unfold smulHilbertNormDenominator
  exact add_pos_of_pos_of_nonneg
    (rationalBallMetricBound_pos (q.nnabs * r))
    (mul_nonneg (NNRat.cast_nonneg q.nnabs)
      (rationalBallMetricBound_pos r).le)

/-- Coefficient of the output predicate after division by the common
homogeneity denominator. -/
def smulHilbertNormOutputScale (q : ℚ) (r : ℚ≥0) : ℝ :=
  rationalBallMetricBound (q.nnabs * r) /
    smulHilbertNormDenominator q r

/-- Coefficient of the input predicate after division by the common
homogeneity denominator. -/
def smulHilbertNormInputScale (q : ℚ) (r : ℚ≥0) : ℝ :=
  ((q.nnabs : ℝ) * rationalBallMetricBound r) /
    smulHilbertNormDenominator q r

theorem smulHilbertNormOutputScale_nonneg (q : ℚ) (r : ℚ≥0) :
    0 ≤ smulHilbertNormOutputScale q r := by
  exact div_nonneg (rationalBallMetricBound_pos (q.nnabs * r)).le
    (smulHilbertNormDenominator_pos q r).le

theorem smulHilbertNormOutputScale_le_one (q : ℚ) (r : ℚ≥0) :
    smulHilbertNormOutputScale q r ≤ 1 := by
  apply (div_le_one (smulHilbertNormDenominator_pos q r)).2
  unfold smulHilbertNormDenominator
  exact le_add_of_nonneg_right
    (mul_nonneg (NNRat.cast_nonneg q.nnabs)
      (rationalBallMetricBound_pos r).le)

theorem smulHilbertNormInputScale_nonneg (q : ℚ) (r : ℚ≥0) :
    0 ≤ smulHilbertNormInputScale q r := by
  exact div_nonneg
    (mul_nonneg (NNRat.cast_nonneg q.nnabs)
      (rationalBallMetricBound_pos r).le)
    (smulHilbertNormDenominator_pos q r).le

theorem smulHilbertNormInputScale_le_one (q : ℚ) (r : ℚ≥0) :
    smulHilbertNormInputScale q r ≤ 1 := by
  apply (div_le_one (smulHilbertNormDenominator_pos q r)).2
  unfold smulHilbertNormDenominator
  exact le_add_of_nonneg_left
    (rationalBallMetricBound_pos (q.nnabs * r)).le

/-- The normalized discrepancy expressing exact rational homogeneity of the
auxiliary-Hilbert predicate. -/
def smulHilbertNormFormula (q : ℚ) (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .connective
    (doublyScaledAbsoluteDifferenceConnective
      (smulHilbertNormOutputScale q r)
      (smulHilbertNormInputScale q r)
      (smulHilbertNormOutputScale_nonneg q r)
      (smulHilbertNormOutputScale_le_one q r)
      (smulHilbertNormInputScale_nonneg q r)
      (smulHilbertNormInputScale_le_one q r))
    ![
      hilbertNormFormula (.smul q (.variable 0)),
      hilbertNormFormula (.variable 0)]

/-- Universal rational homogeneity of the auxiliary-Hilbert predicate on
the radius-`r` sort. -/
def smulHilbertNormSentence (q : ℚ) (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (smulHilbertNormFormula q r)

/-- The rational homogeneity formula vanishes pointwise in the concrete X
expansion. -/
theorem smulHilbertNormFormula_realize (q : ℚ) (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (smulHilbertNormFormula q r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply (doublyScaledAbsoluteDifferenceConnective_eq_zero_iff
    (smulHilbertNormOutputScale q r)
    (smulHilbertNormInputScale q r)
    (smulHilbertNormOutputScale_nonneg q r)
    (smulHilbertNormOutputScale_le_one q r)
    (smulHilbertNormInputScale_nonneg q r)
    (smulHilbertNormInputScale_le_one q r) _).2
  change smulHilbertNormOutputScale q r *
      (‖toHilbert ((q : ℝ) • (assignment 0).1)‖ /
        rationalBallMetricBound (q.nnabs * r)) =
    smulHilbertNormInputScale q r *
      (‖toHilbert (assignment 0).1‖ / rationalBallMetricBound r)
  have hmap :
      toHilbert ((q : ℝ) • (assignment 0).1) =
        (q : ℝ) • toHilbert (assignment 0).1 := by
    change linearEquivHilbertSum ((q : ℝ) • (assignment 0).1) =
      (q : ℝ) • linearEquivHilbertSum (assignment 0).1
    rw [map_smul]
  rw [hmap, norm_smul, Real.norm_eq_abs]
  have hq : |(q : ℝ)| = (q.nnabs : ℝ) := by norm_cast
  rw [hq]
  unfold smulHilbertNormOutputScale smulHilbertNormInputScale
  field_simp [ne_of_gt (smulHilbertNormDenominator_pos q r),
    ne_of_gt (rationalBallMetricBound_pos r),
    ne_of_gt (rationalBallMetricBound_pos (q.nnabs * r))]

/-- Rational Hilbert homogeneity is a zero-valued sentence of the
distinguished X theory. -/
@[simp] theorem smulHilbertNormSentence_value (q : ℚ) (r : ℚ≥0) :
    (smulHilbertNormSentence q r).value expansionStructure =
      zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (smulHilbertNormFormula q r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (smulHilbertNormFormula_realize q r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (smulHilbertNormFormula q r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Every model of the complete X ball theory satisfies exact rational
homogeneity of the unnormalized auxiliary-Hilbert value. -/
theorem smul_preserves_rescaledHilbertNorm_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (q : ℚ) (r : ℚ≥0) (x : M.Ball r) :
    rationalBallMetricBound (q.nnabs * r) *
        (M.predicate (.hilbert (q.nnabs * r)) (M.smul q r x) : ℝ) =
      (q.nnabs : ℝ) * rationalBallMetricBound r *
        (M.predicate (.hilbert r) x : ℝ) := by
  have hsentence : (smulHilbertNormSentence q r).value M =
      zeroTruthValue := by
    calc
      (smulHilbertNormSentence q r).value M =
          (smulHilbertNormSentence q r).value expansionStructure :=
        (hTheory (smulHilbertNormSentence q r)).symm
      _ = zeroTruthValue := smulHilbertNormSentence_value q r
  have hle := realize_le_unarySentence M r
    (smulHilbertNormFormula q r) x
  change (smulHilbertNormFormula q r).realize M _ ≤
    (smulHilbertNormSentence q r).value M at hle
  rw [hsentence] at hle
  have hzero : (smulHilbertNormFormula q r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((smulHilbertNormFormula q r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hscaled :=
    (doublyScaledAbsoluteDifferenceConnective_eq_zero_iff
      (smulHilbertNormOutputScale q r)
      (smulHilbertNormInputScale q r)
      (smulHilbertNormOutputScale_nonneg q r)
      (smulHilbertNormOutputScale_le_one q r)
      (smulHilbertNormInputScale_nonneg q r)
      (smulHilbertNormInputScale_le_one q r) _).1 hzero
  change smulHilbertNormOutputScale q r *
      (M.predicate (.hilbert (q.nnabs * r)) (M.smul q r x) : ℝ) =
    smulHilbertNormInputScale q r *
      (M.predicate (.hilbert r) x : ℝ) at hscaled
  unfold smulHilbertNormOutputScale smulHilbertNormInputScale at hscaled
  field_simp [ne_of_gt (smulHilbertNormDenominator_pos q r)] at hscaled
  exact hscaled

/-- The distance-zero sentence asserting that the radius-`r` zero becomes the
radius-`s` zero under inclusion. -/
def inclusionZeroSentence {r s : ℚ≥0} (h : r ≤ s) :
    BallSentence PredicateSymbol predicateRadius :=
  .distance
    (.inclusion h (.zero r))
    (.zero s)

/-- Failure of inclusion to commute with negation on the radius-`r` sort. -/
def inclusionNegFormula {r s : ℚ≥0} (h : r ≤ s) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion h (.neg (.variable 0)))
    (.neg (.inclusion h (.variable 0)))

/-- Universal compatibility of inclusion with negation. -/
def inclusionNegSentence {r s : ℚ≥0} (h : r ≤ s) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (inclusionNegFormula h)

/-- Concrete radius inclusions preserve zero. -/
@[simp]
theorem inclusionZeroSentence_value {r s : ℚ≥0} (h : r ≤ s) :
    (inclusionZeroSentence h).value expansionStructure = zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) h
        (rationalBallZero (E := XSpace) r))
      (rationalBallZero (E := XSpace) s) /
        rationalBallMetricBound s = 0
  change dist (0 : XSpace) 0 / rationalBallMetricBound s = 0
  simp

/-- Concrete radius inclusions commute with negation pointwise. -/
theorem inclusionNegFormula_realize {r s : ℚ≥0} (h : r ≤ s)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (inclusionNegFormula h).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) h
        (rationalBallNeg (E := XSpace) r (assignment 0)))
      (rationalBallNeg (E := XSpace) s
        (rationalBallInclusion (E := XSpace) h (assignment 0))) /
        rationalBallMetricBound s = 0
  change dist (-(assignment 0).1) (-(assignment 0).1) /
    rationalBallMetricBound s = 0
  simp

/-- Inclusion--negation compatibility is a zero-valued sentence of the
distinguished X theory. -/
@[simp]
theorem inclusionNegSentence_value {r s : ℚ≥0} (h : r ≤ s) :
    (inclusionNegSentence h).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (inclusionNegFormula h).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (inclusionNegFormula_realize h
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (inclusionNegFormula h).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Every model of the X ball theory preserves zero across radius
inclusions, up to the ambient pseudometric. -/
theorem dist_inclusion_zero_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s : ℚ≥0} (h : r ≤ s) :
    dist (M.inclusion h (M.zero r)) (M.zero s) = 0 := by
  have hvalue : (inclusionZeroSentence h).value M = zeroTruthValue := by
    calc
      (inclusionZeroSentence h).value M =
          (inclusionZeroSentence h).value expansionStructure :=
        (hTheory (inclusionZeroSentence h)).symm
      _ = zeroTruthValue := inclusionZeroSentence_value h
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hvalue
  change dist (M.inclusion h (M.zero r)) (M.zero s) /
      M.sortBound s = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos s))

/-- Every model of the X ball theory makes radius inclusion commute with
negation up to zero pseudodistance. -/
theorem dist_inclusion_neg_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s : ℚ≥0} (h : r ≤ s) (x : M.Ball r) :
    dist (M.inclusion h (M.neg r x))
      (M.neg s (M.inclusion h x)) = 0 := by
  have hsentence : (inclusionNegSentence h).value M = zeroTruthValue := by
    calc
      (inclusionNegSentence h).value M =
          (inclusionNegSentence h).value expansionStructure :=
        (hTheory (inclusionNegSentence h)).symm
      _ = zeroTruthValue := inclusionNegSentence_value h
  have hle := realize_le_unarySentence M r (inclusionNegFormula h) x
  change (inclusionNegFormula h).realize M _ ≤
    (inclusionNegSentence h).value M at hle
  rw [hsentence] at hle
  have hzero : (inclusionNegFormula h).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((inclusionNegFormula h).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.inclusion h (M.neg r x))
      (M.neg s (M.inclusion h x)) / M.sortBound s = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos s))

/-- Failure of the addition square for radius enlargements `r → r'` and
`s → s'`. -/
def inclusionAddFormula {r r' s s' : ℚ≥0}
    (hr : r ≤ r') (hs : s ≤ s') :
    BallFormula PredicateSymbol predicateRadius
      (![r, s] : BallContext 2) :=
  .distance
    (.inclusion (add_le_add hr hs)
      (.add (.variable 0) (.variable 1)))
    (.add
      (.inclusion hr (.variable 0))
      (.inclusion hs (.variable 1)))

/-- Universal compatibility of inclusion with binary addition. -/
def inclusionAddSentence {r r' s s' : ℚ≥0}
    (hr : r ≤ r') (hs : s ≤ s') :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup s (.iSup r (inclusionAddFormula hr hs))

/-- Every mixed-radius binary instance is bounded by its universal closure. -/
theorem realize_le_inclusionAddSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    {r r' s s' : ℚ≥0} (hr : r ≤ r') (hs : s ≤ s')
    (x : M.Ball r) (y : M.Ball s) :
    (inclusionAddFormula hr hs).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (inclusionAddSentence hr hs).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (inclusionAddFormula hr hs).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball s ↦ ⨆ w : M.Ball r,
        (inclusionAddFormula hr hs).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

/-- Concrete ball inclusions commute with binary addition pointwise. -/
theorem inclusionAddFormula_realize {r r' s s' : ℚ≥0}
    (hr : r ≤ r') (hs : s ≤ s')
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, s] : BallContext 2)) :
    (inclusionAddFormula (r := r) (r' := r') (s := s) (s' := s') hr hs).realize
        expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) (add_le_add hr hs)
        (rationalBallAdd (E := XSpace) r s
          (assignment 0, assignment 1)))
      (rationalBallAdd (E := XSpace) r' s'
        (rationalBallInclusion (E := XSpace) hr (assignment 0),
          rationalBallInclusion (E := XSpace) hs (assignment 1))) /
        rationalBallMetricBound (r' + s') = 0
  rw [rationalBallInclusion_add (E := XSpace) hr hs
    (assignment 0) (assignment 1)]
  simp

/-- Addition coherence is a zero-valued sentence of the distinguished X
theory. -/
@[simp]
theorem inclusionAddSentence_value {r r' s s' : ℚ≥0}
    (hr : r ≤ r') (hs : s ≤ s') :
    (inclusionAddSentence hr hs).value expansionStructure =
      zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (inclusionAddFormula hr hs).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (inclusionAddFormula_realize hr hs
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball s,
      ⨆ x : expansionStructure.Ball r,
        (inclusionAddFormula hr hs).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

/-- Every model of the X ball theory makes radius inclusion commute with
binary addition up to zero pseudodistance. -/
theorem dist_inclusion_add_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r r' s s' : ℚ≥0} (hr : r ≤ r') (hs : s ≤ s')
    (x : M.Ball r) (y : M.Ball s) :
    dist
      (M.inclusion (add_le_add hr hs) (M.add r s (x, y)))
      (M.add r' s' (M.inclusion hr x, M.inclusion hs y)) = 0 := by
  have hsentence : (inclusionAddSentence hr hs).value M =
      zeroTruthValue := by
    calc
      (inclusionAddSentence hr hs).value M =
          (inclusionAddSentence hr hs).value expansionStructure :=
        (hTheory (inclusionAddSentence hr hs)).symm
      _ = zeroTruthValue := inclusionAddSentence_value hr hs
  have hle := realize_le_inclusionAddSentence M hr hs x y
  rw [hsentence] at hle
  have hzero : (inclusionAddFormula hr hs).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((inclusionAddFormula hr hs).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion (add_le_add hr hs) (M.add r s (x, y)))
      (M.add r' s' (M.inclusion hr x, M.inclusion hs y)) /
        M.sortBound (r' + s') = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (r' + s')))

/-- Monotonicity of the exact output radius for rational scalar
multiplication. -/
theorem nnabs_mul_mono {r s : ℚ≥0} (h : r ≤ s) (q : ℚ) :
    q.nnabs * r ≤ q.nnabs * s :=
  mul_le_mul_right h q.nnabs

/-- Failure of the scalar-multiplication square for a radius enlargement. -/
def inclusionSmulFormula {r s : ℚ≥0} (h : r ≤ s) (q : ℚ) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion (nnabs_mul_mono h q)
      (.smul q (.variable 0)))
    (.smul q (.inclusion h (.variable 0)))

/-- Universal compatibility of inclusion with rational scalar
multiplication. -/
def inclusionSmulSentence {r s : ℚ≥0} (h : r ≤ s) (q : ℚ) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (inclusionSmulFormula h q)

/-- Concrete ball inclusions commute with rational scalar multiplication. -/
theorem inclusionSmulFormula_realize {r s : ℚ≥0} (h : r ≤ s) (q : ℚ)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (inclusionSmulFormula h q).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) (nnabs_mul_mono h q)
        (rationalBallSmul (E := XSpace) q r (assignment 0)))
      (rationalBallSmul (E := XSpace) q s
        (rationalBallInclusion (E := XSpace) h (assignment 0))) /
        rationalBallMetricBound (q.nnabs * s) = 0
  rw [rationalBallInclusion_smul (E := XSpace) h q (assignment 0)]
  simp

/-- Scalar-multiplication coherence is a zero-valued sentence of the
distinguished X theory. -/
@[simp]
theorem inclusionSmulSentence_value {r s : ℚ≥0} (h : r ≤ s) (q : ℚ) :
    (inclusionSmulSentence h q).value expansionStructure =
      zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (inclusionSmulFormula h q).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (inclusionSmulFormula_realize h q
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (inclusionSmulFormula h q).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Every model of the X ball theory makes radius inclusion commute with
rational scalar multiplication up to zero pseudodistance. -/
theorem dist_inclusion_smul_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s : ℚ≥0} (h : r ≤ s) (q : ℚ) (x : M.Ball r) :
    dist
      (M.inclusion (nnabs_mul_mono h q) (M.smul q r x))
      (M.smul q s (M.inclusion h x)) = 0 := by
  have hsentence : (inclusionSmulSentence h q).value M =
      zeroTruthValue := by
    calc
      (inclusionSmulSentence h q).value M =
          (inclusionSmulSentence h q).value expansionStructure :=
        (hTheory (inclusionSmulSentence h q)).symm
      _ = zeroTruthValue := inclusionSmulSentence_value h q
  have hle := realize_le_unarySentence M r (inclusionSmulFormula h q) x
  change (inclusionSmulFormula h q).realize M _ ≤
    (inclusionSmulSentence h q).value M at hle
  rw [hsentence] at hle
  have hzero : (inclusionSmulFormula h q).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((inclusionSmulFormula h q).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist
      (M.inclusion (nnabs_mul_mono h q) (M.smul q r x))
      (M.smul q s (M.inclusion h x)) /
        M.sortBound (q.nnabs * s) = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos (q.nnabs * s)))

end

end NormFormula.X.BallLanguage
