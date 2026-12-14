import NormFormula.ContinuousLogic.AbsoluteDifference
import NormFormula.ContinuousLogic.DoublyScaledAbsoluteDifference
import NormFormula.ContinuousLogic.ScaledAbsoluteDifference
import NormFormula.ContinuousLogic.ScaledOrderViolation
import NormFormula.ContinuousLogic.XHilbertBallExpansion

/-!
# Inclusion coherence and the auxiliary Hilbert predicate

This is a supporting layer of `XHilbertBallCoherence`. The original public module
imports the complete development.
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic

universe u

/-- Failure of the identity inclusion law on the radius-`r` sort. -/
def inclusionReflFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion (le_refl r) (.variable 0))
    (.variable 0)

/-- Universal identity-inclusion sentence at radius `r`. -/
def inclusionReflSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (inclusionReflFormula r)

/-- Failure of functoriality for inclusions `r → s → t`. -/
def inclusionTransFormula {r s t : ℚ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .distance
    (.inclusion hst (.inclusion hrs (.variable 0)))
    (.inclusion (hrs.trans hst) (.variable 0))

/-- Universal composition sentence for inclusions `r → s → t`. -/
def inclusionTransSentence {r s t : ℚ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (inclusionTransFormula hrs hst)

/-- The concrete identity-inclusion formula vanishes pointwise. -/
theorem inclusionReflFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (inclusionReflFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) (le_refl r) (assignment 0))
      (assignment 0) / rationalBallMetricBound r = 0
  change dist (assignment 0).1 (assignment 0).1 /
    rationalBallMetricBound r = 0
  simp

/-- The concrete inclusion-composition formula vanishes pointwise. -/
theorem inclusionTransFormula_realize {r s t : ℚ≥0}
    (hrs : r ≤ s) (hst : s ≤ t)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (inclusionTransFormula hrs hst).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change dist
      (rationalBallInclusion (E := XSpace) hst
        (rationalBallInclusion (E := XSpace) hrs (assignment 0)))
      (rationalBallInclusion (E := XSpace) (hrs.trans hst) (assignment 0)) /
        rationalBallMetricBound t = 0
  rw [rationalBallInclusion_trans]
  simp

/-- Identity inclusion is a zero-valued sentence of the distinguished X
theory. -/
@[simp]
theorem inclusionReflSentence_value (r : ℚ≥0) :
    (inclusionReflSentence r).value expansionStructure = zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (inclusionReflFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (inclusionReflFormula_realize r
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (inclusionReflFormula r).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Composition of inclusions is a zero-valued sentence of the distinguished
X theory. -/
@[simp]
theorem inclusionTransSentence_value {r s t : ℚ≥0}
    (hrs : r ≤ s) (hst : s ≤ t) :
    (inclusionTransSentence hrs hst).value expansionStructure =
      zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (inclusionTransFormula hrs hst).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (inclusionTransFormula_realize hrs hst
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (inclusionTransFormula hrs hst).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- In every model of the X ball theory, the identity inclusion has zero
distance from the original point. -/
theorem dist_inclusion_refl_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x : M.Ball r) :
    dist (M.inclusion (le_refl r) x) x = 0 := by
  have hsentence : (inclusionReflSentence r).value M = zeroTruthValue := by
    calc
      (inclusionReflSentence r).value M =
          (inclusionReflSentence r).value expansionStructure :=
        (hTheory (inclusionReflSentence r)).symm
      _ = zeroTruthValue := inclusionReflSentence_value r
  have hle := realize_le_unarySentence M r (inclusionReflFormula r) x
  change (inclusionReflFormula r).realize M _ ≤
    (inclusionReflSentence r).value M at hle
  rw [hsentence] at hle
  have hzero : (inclusionReflFormula r).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((inclusionReflFormula r).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.inclusion (le_refl r) x) x / M.sortBound r = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos r))

/-- In every model of the X ball theory, a composite of radius inclusions has
zero distance from the direct inclusion. -/
theorem dist_inclusion_trans_eq_zero_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s t : ℚ≥0} (hrs : r ≤ s) (hst : s ≤ t) (x : M.Ball r) :
    dist (M.inclusion hst (M.inclusion hrs x))
      (M.inclusion (hrs.trans hst) x) = 0 := by
  have hsentence : (inclusionTransSentence hrs hst).value M =
      zeroTruthValue := by
    calc
      (inclusionTransSentence hrs hst).value M =
          (inclusionTransSentence hrs hst).value expansionStructure :=
        (hTheory (inclusionTransSentence hrs hst)).symm
      _ = zeroTruthValue := inclusionTransSentence_value hrs hst
  have hle := realize_le_unarySentence M r
    (inclusionTransFormula hrs hst) x
  change (inclusionTransFormula hrs hst).realize M _ ≤
    (inclusionTransSentence hrs hst).value M at hle
  rw [hsentence] at hle
  have hzero : (inclusionTransFormula hrs hst).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((inclusionTransFormula hrs hst).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change dist (M.inclusion hst (M.inclusion hrs x))
      (M.inclusion (hrs.trans hst) x) / M.sortBound t = 0 at hcoe
  exact (div_eq_zero_iff.mp hcoe).resolve_right
    (ne_of_gt (M.sortBound_pos t))

/-- The scale converting a normalized distance in radius `r` to the
normalized value of the same ambient distance in a larger radius `s`. -/
def inclusionDistanceScale (r s : ℚ≥0) : ℝ :=
  rationalBallMetricBound r / rationalBallMetricBound s

theorem inclusionDistanceScale_nonneg (r s : ℚ≥0) :
    0 ≤ inclusionDistanceScale r s := by
  exact div_nonneg (rationalBallMetricBound_pos r).le
    (rationalBallMetricBound_pos s).le

theorem inclusionDistanceScale_le_one {r s : ℚ≥0} (h : r ≤ s) :
    inclusionDistanceScale r s ≤ 1 := by
  exact (div_le_one (rationalBallMetricBound_pos s)).2
    (rationalBallMetricBound_mono h)

/-- The discrepancy between distance after inclusion into radius `s` and
the correctly rescaled distance in radius `r`. -/
def inclusionDistanceFormula {r s : ℚ≥0} (h : r ≤ s) :
    BallFormula PredicateSymbol predicateRadius
      (![r, r] : BallContext 2) :=
  .connective
    (scaledAbsoluteDifferenceConnective
      (inclusionDistanceScale r s)
      (inclusionDistanceScale_nonneg r s)
      (inclusionDistanceScale_le_one h))
    ![
      .distance
        (.inclusion h (.variable 0))
        (.inclusion h (.variable 1)),
      .distance (.variable 0) (.variable 1)]

/-- Universal preservation of the normalization-corrected distance by the
inclusion from radius `r` to radius `s`. -/
def inclusionDistanceSentence {r s : ℚ≥0} (h : r ≤ s) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (.iSup r (inclusionDistanceFormula h))

/-- Every binary instance is bounded by its twofold universal closure. -/
theorem realize_le_inclusionDistanceSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    {r s : ℚ≥0} (h : r ≤ s) (x y : M.Ball r) :
    (inclusionDistanceFormula h).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (inclusionDistanceSentence h).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (inclusionDistanceFormula h).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball r ↦ ⨆ w : M.Ball r,
        (inclusionDistanceFormula h).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

/-- In the concrete X expansion, inclusion preserves the actual ambient
distance, hence satisfies the normalization-corrected formula. -/
theorem inclusionDistanceFormula_realize {r s : ℚ≥0} (h : r ≤ s)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, r] : BallContext 2)) :
    (inclusionDistanceFormula h).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change |dist (assignment 0).1 (assignment 1).1 /
      rationalBallMetricBound s -
    inclusionDistanceScale r s *
      (dist (assignment 0).1 (assignment 1).1 /
        rationalBallMetricBound r)| = 0
  have heq : dist (assignment 0).1 (assignment 1).1 /
        rationalBallMetricBound s =
      inclusionDistanceScale r s *
        (dist (assignment 0).1 (assignment 1).1 /
          rationalBallMetricBound r) := by
    unfold inclusionDistanceScale
    field_simp [ne_of_gt (rationalBallMetricBound_pos r),
      ne_of_gt (rationalBallMetricBound_pos s)]
  rw [heq, sub_self, abs_zero]

/-- Distance preservation is a zero-valued sentence of the distinguished X
theory. -/
@[simp]
theorem inclusionDistanceSentence_value {r s : ℚ≥0} (h : r ≤ s) :
    (inclusionDistanceSentence h).value expansionStructure =
      zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (inclusionDistanceFormula h).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (inclusionDistanceFormula_realize h
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (inclusionDistanceFormula h).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

/-- Every model of the X ball theory preserves the canonical rescaled
distance under radius inclusions.  This is the target-independent metric law
needed for the directed-union quotient. -/
theorem inclusion_preserves_rescaledDistance_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s : ℚ≥0} (h : r ≤ s) (x y : M.Ball r) :
    rationalBallMetricBound s *
        (dist (M.inclusion h x) (M.inclusion h y) / M.sortBound s) =
      rationalBallMetricBound r * (dist x y / M.sortBound r) := by
  have hsentence : (inclusionDistanceSentence h).value M =
      zeroTruthValue := by
    calc
      (inclusionDistanceSentence h).value M =
          (inclusionDistanceSentence h).value expansionStructure :=
        (hTheory (inclusionDistanceSentence h)).symm
      _ = zeroTruthValue := inclusionDistanceSentence_value h
  have hle := realize_le_inclusionDistanceSentence M h x y
  rw [hsentence] at hle
  have hzero : (inclusionDistanceFormula h).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((inclusionDistanceFormula h).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change |dist (M.inclusion h x) (M.inclusion h y) / M.sortBound s -
    inclusionDistanceScale r s * (dist x y / M.sortBound r)| = 0 at hcoe
  have hscaled : dist (M.inclusion h x) (M.inclusion h y) / M.sortBound s =
      inclusionDistanceScale r s * (dist x y / M.sortBound r) :=
    sub_eq_zero.mp (abs_eq_zero.mp hcoe)
  rw [hscaled]
  unfold inclusionDistanceScale
  field_simp [ne_of_gt (rationalBallMetricBound_pos s)]

/-! ## Auxiliary-Hilbert predicate coherence -/

/-- The discrepancy between the normalized auxiliary Hilbert predicate after
inclusion into radius `s` and its correctly rescaled value in radius `r`. -/
def inclusionHilbertNormFormula {r s : ℚ≥0} (h : r ≤ s) :
    BallFormula PredicateSymbol predicateRadius
      (![r] : BallContext 1) :=
  .connective
    (scaledAbsoluteDifferenceConnective
      (inclusionDistanceScale r s)
      (inclusionDistanceScale_nonneg r s)
      (inclusionDistanceScale_le_one h))
    ![
      hilbertNormFormula (.inclusion h (.variable 0)),
      hilbertNormFormula (.variable 0)]

/-- Universal coherence of the normalization-corrected auxiliary Hilbert
predicate under inclusion from radius `r` to radius `s`. -/
def inclusionHilbertNormSentence {r s : ℚ≥0} (h : r ≤ s) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (inclusionHilbertNormFormula h)

/-- In the concrete X expansion, radius inclusion preserves the underlying
auxiliary Hilbert vector and hence its normalization-corrected norm. -/
theorem inclusionHilbertNormFormula_realize {r s : ℚ≥0} (h : r ≤ s)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r] : BallContext 1)) :
    (inclusionHilbertNormFormula h).realize expansionStructure assignment =
      zeroTruthValue := by
  apply Subtype.ext
  change |‖toHilbert (assignment 0).1‖ / rationalBallMetricBound s -
    inclusionDistanceScale r s *
      (‖toHilbert (assignment 0).1‖ / rationalBallMetricBound r)| = 0
  have heq : ‖toHilbert (assignment 0).1‖ / rationalBallMetricBound s =
      inclusionDistanceScale r s *
        (‖toHilbert (assignment 0).1‖ / rationalBallMetricBound r) := by
    unfold inclusionDistanceScale
    field_simp [ne_of_gt (rationalBallMetricBound_pos r),
      ne_of_gt (rationalBallMetricBound_pos s)]
  rw [heq, sub_self, abs_zero]

/-- Auxiliary-Hilbert inclusion coherence is a zero-valued sentence of the
distinguished X theory. -/
@[simp]
theorem inclusionHilbertNormSentence_value {r s : ℚ≥0} (h : r ≤ s) :
    (inclusionHilbertNormSentence h).value expansionStructure =
      zeroTruthValue := by
  change (⨆ x : expansionStructure.Ball r,
      (inclusionHilbertNormFormula h).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) = zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun x ↦
      (inclusionHilbertNormFormula_realize h
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).le
  · exact ((⨆ x : expansionStructure.Ball r,
      (inclusionHilbertNormFormula h).realize expansionStructure
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))) : TruthValue).2.1

/-- Every model of the complete X ball theory preserves the unnormalized
auxiliary Hilbert value under radius inclusion. -/
theorem inclusion_preserves_rescaledHilbertNorm_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    {r s : ℚ≥0} (h : r ≤ s) (x : M.Ball r) :
    rationalBallMetricBound s *
        (M.predicate (.hilbert s) (M.inclusion h x) : ℝ) =
      rationalBallMetricBound r *
        (M.predicate (.hilbert r) x : ℝ) := by
  have hsentence : (inclusionHilbertNormSentence h).value M =
      zeroTruthValue := by
    calc
      (inclusionHilbertNormSentence h).value M =
          (inclusionHilbertNormSentence h).value expansionStructure :=
        (hTheory (inclusionHilbertNormSentence h)).symm
      _ = zeroTruthValue := inclusionHilbertNormSentence_value h
  have hle := realize_le_unarySentence M r
    (inclusionHilbertNormFormula h) x
  change (inclusionHilbertNormFormula h).realize M _ ≤
    (inclusionHilbertNormSentence h).value M at hle
  rw [hsentence] at hle
  have hzero : (inclusionHilbertNormFormula h).realize M
      (Fin.cons x (fun i : Fin 0 ↦ nomatch i)) = zeroTruthValue :=
    le_antisymm hle
      ((inclusionHilbertNormFormula h).realize M
        (Fin.cons x (fun i : Fin 0 ↦ nomatch i))).2.1
  have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hzero
  change |(M.predicate (.hilbert s) (M.inclusion h x) : ℝ) -
    inclusionDistanceScale r s *
      (M.predicate (.hilbert r) x : ℝ)| = 0 at hcoe
  have hscaled :
      (M.predicate (.hilbert s) (M.inclusion h x) : ℝ) =
        inclusionDistanceScale r s *
          (M.predicate (.hilbert r) x : ℝ) :=
    sub_eq_zero.mp (abs_eq_zero.mp hcoe)
  rw [hscaled]
  unfold inclusionDistanceScale
  field_simp [ne_of_gt (rationalBallMetricBound_pos s)]

/-- Failure of the sharp reverse-triangle estimate for the normalized
auxiliary Hilbert predicate on one radius sort. -/
def hilbertNormDistanceFormula (r : ℚ≥0) :
    BallFormula PredicateSymbol predicateRadius
      (![r, r] : BallContext 2) :=
  .connective (scaledOrderViolationConnective 1 (by norm_num)) ![
    .connective absoluteDifferenceConnective ![
      hilbertNormFormula (.variable 0),
      hilbertNormFormula (.variable 1)],
    .distance (.variable 0) (.variable 1)]

/-- Universal sharp Lipschitz sentence for the radius-`r` auxiliary Hilbert
predicate. -/
def hilbertNormDistanceSentence (r : ℚ≥0) :
    BallSentence PredicateSymbol predicateRadius :=
  .iSup r (.iSup r (hilbertNormDistanceFormula r))

/-- Every binary instance is bounded by its twofold universal closure. -/
theorem realize_le_hilbertNormDistanceSentence
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (r : ℚ≥0) (x y : M.Ball r) :
    (hilbertNormDistanceFormula r).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) ≤
      (hilbertNormDistanceSentence r).value M := by
  apply le_trans
  · exact le_iSup
      (fun z : M.Ball r ↦
        (hilbertNormDistanceFormula r).realize M
          (Fin.cons z (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) x
  · exact le_iSup
      (fun z : M.Ball r ↦ ⨆ w : M.Ball r,
        (hilbertNormDistanceFormula r).realize M
          (Fin.cons w (Fin.cons z (fun i : Fin 0 ↦ nomatch i)))) y

/-- The normalized auxiliary Hilbert predicate is sharply Lipschitz in the
concrete X expansion. -/
theorem hilbertNormDistanceFormula_realize (r : ℚ≥0)
    (assignment : BallTerm.Assignment
      expansionStructure.toRationalBallSystem
      (![r, r] : BallContext 2)) :
    (hilbertNormDistanceFormula r).realize expansionStructure assignment =
      zeroTruthValue := by
  apply (scaledOrderViolationConnective_eq_zero_iff 1 (by norm_num) _).2
  change |‖toHilbert (assignment 0).1‖ / rationalBallMetricBound r -
      ‖toHilbert (assignment 1).1‖ / rationalBallMetricBound r| ≤
    1 * (dist (assignment 0).1 (assignment 1).1 /
      rationalBallMetricBound r)
  rw [one_mul, ← sub_div]
  have hnorm :
      |‖toHilbert (assignment 0).1‖ - ‖toHilbert (assignment 1).1‖| ≤
        dist (assignment 0).1 (assignment 1).1 := by
    calc
      |‖toHilbert (assignment 0).1‖ - ‖toHilbert (assignment 1).1‖| ≤
          ‖toHilbert (assignment 0).1 - toHilbert (assignment 1).1‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖toHilbert ((assignment 0).1 - (assignment 1).1)‖ := by
        change ‖linearEquivHilbertSum (assignment 0).1 -
            linearEquivHilbertSum (assignment 1).1‖ =
          ‖linearEquivHilbertSum ((assignment 0).1 - (assignment 1).1)‖
        rw [map_sub]
      _ ≤ ‖(assignment 0).1 - (assignment 1).1‖ :=
        norm_toHilbert_le _
      _ = dist (assignment 0).1 (assignment 1).1 := by
        rw [dist_eq_norm]
  rw [abs_div, abs_of_pos (rationalBallMetricBound_pos r)]
  exact div_le_div_of_nonneg_right hnorm
    (rationalBallMetricBound_pos r).le

/-- The sharp Hilbert-predicate Lipschitz law is a zero-valued sentence of
the distinguished X theory. -/
@[simp]
theorem hilbertNormDistanceSentence_value (r : ℚ≥0) :
    (hilbertNormDistanceSentence r).value expansionStructure =
      zeroTruthValue := by
  change (⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (hilbertNormDistanceFormula r).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) =
    zeroTruthValue
  apply le_antisymm
  · exact iSup_le fun y ↦ iSup_le fun x ↦
      (hilbertNormDistanceFormula_realize r
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).le
  · exact ((⨆ y : expansionStructure.Ball r,
      ⨆ x : expansionStructure.Ball r,
        (hilbertNormDistanceFormula r).realize expansionStructure
          (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))) :
      TruthValue).2.1

/-- Every model of the complete X ball theory satisfies the sharp
normalization-corrected Lipschitz estimate for its auxiliary Hilbert
predicate. -/
theorem hilbertNorm_rescaledDistance_le_of_sameCompleteTheory
    (M : BallStructure.{u} PredicateSymbol predicateRadius)
    (hTheory : BallSameCompleteTheory expansionStructure M)
    (r : ℚ≥0) (x y : M.Ball r) :
    |rationalBallMetricBound r *
          (M.predicate (.hilbert r) x : ℝ) -
        rationalBallMetricBound r *
          (M.predicate (.hilbert r) y : ℝ)| ≤
      rationalBallMetricBound r * (dist x y / M.sortBound r) := by
  have hsentence : (hilbertNormDistanceSentence r).value M =
      zeroTruthValue := by
    calc
      (hilbertNormDistanceSentence r).value M =
          (hilbertNormDistanceSentence r).value expansionStructure :=
        (hTheory (hilbertNormDistanceSentence r)).symm
      _ = zeroTruthValue := hilbertNormDistanceSentence_value r
  have hle := realize_le_hilbertNormDistanceSentence M r x y
  rw [hsentence] at hle
  have hzero : (hilbertNormDistanceFormula r).realize M
      (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i))) =
        zeroTruthValue :=
    le_antisymm hle
      ((hilbertNormDistanceFormula r).realize M
        (Fin.cons x (Fin.cons y (fun i : Fin 0 ↦ nomatch i)))).2.1
  have hnormalized :=
    (scaledOrderViolationConnective_eq_zero_iff 1 (by norm_num) _).1 hzero
  change |(M.predicate (.hilbert r) x : ℝ) -
      (M.predicate (.hilbert r) y : ℝ)| ≤
    1 * (dist x y / M.sortBound r) at hnormalized
  rw [one_mul] at hnormalized
  calc
    |rationalBallMetricBound r *
          (M.predicate (.hilbert r) x : ℝ) -
        rationalBallMetricBound r *
          (M.predicate (.hilbert r) y : ℝ)| =
        rationalBallMetricBound r *
          |(M.predicate (.hilbert r) x : ℝ) -
            (M.predicate (.hilbert r) y : ℝ)| := by
      rw [← mul_sub, abs_mul,
        abs_of_pos (rationalBallMetricBound_pos r)]
    _ ≤ rationalBallMetricBound r * (dist x y / M.sortBound r) :=
      mul_le_mul_of_nonneg_left hnormalized
        (rationalBallMetricBound_pos r).le

end

end NormFormula.X.BallLanguage
