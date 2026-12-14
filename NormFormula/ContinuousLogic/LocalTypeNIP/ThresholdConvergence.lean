import NormFormula.ContinuousLogic.LocalTypeNIP.Basic

/-!
# Threshold convergence and diagonal subsequences

This is a supporting layer of `LocalTypeNIP`. The original public module
imports the complete development.
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w

namespace MultiFormula

attribute [local instance] MultiStructure.rowPseudoMetricSpace
  MultiStructure.rowNonempty

/-- Pointwise convergence of a function sequence on a specified subset. -/
def ConvergesPointwiseOn {α : Type*} (values : ℕ → α → ℝ)
    (subset : Set α) : Prop :=
  ∀ point ∈ subset, ∃ limit : ℝ,
    Tendsto (fun n ↦ values n point) atTop (𝓝 limit)

/-- Convergence of the disjoint low/high level-set pairs on a subset: at each
point the sequence eventually avoids the low side or eventually avoids the
high side. -/
def ThresholdPairConvergesOn {α : Type*} (values : ℕ → α → ℝ)
    (low high : ℝ) (subset : Set α) : Prop :=
  ∀ point ∈ subset,
    (∀ᶠ n in atTop, low < values n point) ∨
      (∀ᶠ n in atTop, values n point < high)

/-- Global convergence of the low/high level-set pairs. -/
def ThresholdPairConverges {α : Type*} (values : ℕ → α → ℝ)
    (low high : ℝ) : Prop :=
  ThresholdPairConvergesOn values low high Set.univ

/-- Pointwise scalar convergence forces convergence of every strict-threshold
pair: according to the position of the scalar limit, the sequence eventually
avoids either the low or the high level set. -/
theorem ConvergesPointwiseOn.thresholdPairConvergesOn
    {α : Type*} {values : ℕ → α → ℝ} {subset : Set α}
    {low high : ℝ} (hgap : low < high)
    (hconverges : ConvergesPointwiseOn values subset) :
    ThresholdPairConvergesOn values low high subset := by
  intro point hpoint
  obtain ⟨limit, hlimit⟩ := hconverges point hpoint
  by_cases hlow : low < limit
  · left
    exact hlimit.eventually (Ioi_mem_nhds hlow)
  · right
    have hlimitHigh : limit < high := (le_of_not_gt hlow).trans_lt hgap
    exact hlimit.eventually (Iio_mem_nhds hlimitHigh)

/-- The global specialization of the preceding result. -/
theorem pointwiseConvergence_implies_thresholdPairConvergence
    {α : Type*} {values : ℕ → α → ℝ} {low high : ℝ}
    (hgap : low < high)
    (hconverges : ∀ point : α, ∃ limit : ℝ,
      Tendsto (fun n ↦ values n point) atTop (𝓝 limit)) :
    ThresholdPairConverges values low high := by
  apply ConvergesPointwiseOn.thresholdPairConvergesOn hgap
  intro point _
  exact hconverges point

/-- Threshold-pair convergence is inherited by subsequences. -/
theorem ThresholdPairConvergesOn.comp_strictMono
    {α : Type*} {values : ℕ → α → ℝ} {subset : Set α}
    {low high : ℝ}
    (hconverges : ThresholdPairConvergesOn values low high subset)
    (subsequence : ℕ → ℕ) (hsubsequence : StrictMono subsequence) :
    ThresholdPairConvergesOn
      (fun n point ↦ values (subsequence n) point) low high subset := by
  intro point hpoint
  rcases hconverges point hpoint with hlow | hhigh
  · exact Or.inl (hsubsequence.tendsto_atTop.eventually hlow)
  · exact Or.inr (hsubsequence.tendsto_atTop.eventually hhigh)

/-- An increasing enumeration whose range is contained in the range of
another increasing enumeration factors through it by an increasing map. -/
theorem strictMono_factor_of_range_subset
    {first second : ℕ → ℕ}
    (hfirst : StrictMono first) (hsecond : StrictMono second)
    (hrange : Set.range second ⊆ Set.range first) :
    ∃ factor : ℕ → ℕ, StrictMono factor ∧
      second = first ∘ factor := by
  obtain ⟨factor, hfactor⟩ :=
    Set.range_subset_range_iff_exists_comp.mp hrange
  refine ⟨factor, ?_, hfactor⟩
  intro m n hmn
  apply hfirst.lt_iff_lt.mp
  simpa only [hfactor, Function.comp_apply] using hsecond hmn

/-- The diagonal of a decreasing tower of subsequences is itself a
subsequence, and each of its tails factors through the corresponding tower
level. This is the bookkeeping lemma behind countable diagonal refinement. -/
theorem exists_strictMono_diagonal_of_nested
    (sequences : ℕ → ℕ → ℕ)
    (hstrict : ∀ n, StrictMono (sequences n))
    (hnested : ∀ n,
      Set.range (sequences (n + 1)) ⊆ Set.range (sequences n)) :
    ∃ diagonal : ℕ → ℕ, StrictMono diagonal ∧
      ∀ k, ∃ factor : ℕ → ℕ, StrictMono factor ∧
        (fun n ↦ diagonal (k + n)) = sequences k ∘ factor := by
  let diagonal : ℕ → ℕ := fun n ↦ sequences n n
  have hdiagonal : StrictMono diagonal := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨factor, hfactor, heq⟩ :=
      strictMono_factor_of_range_subset
        (hstrict n) (hstrict (n + 1)) (hnested n)
    calc
      diagonal n < sequences n (n + 1) :=
        hstrict n (Nat.lt_succ_self n)
      _ ≤ sequences n (factor (n + 1)) :=
        (hstrict n).monotone (hfactor.id_le (n + 1))
      _ = diagonal (n + 1) := by
        simp only [diagonal, heq, Function.comp_apply]
  refine ⟨diagonal, hdiagonal, ?_⟩
  have hRange : ∀ k n,
      Set.range (sequences (k + n)) ⊆ Set.range (sequences k) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
        exact (by
          simpa only [Nat.add_assoc, Nat.add_comm 1] using
            (hnested (k + n)).trans ih)
  intro k
  have htail : StrictMono (fun n ↦ diagonal (k + n)) :=
    hdiagonal.comp fun _ _ hmn ↦ Nat.add_lt_add_left hmn k
  apply strictMono_factor_of_range_subset (hstrict k) htail
  rintro _ ⟨n, rfl⟩
  exact hRange k n ⟨k + n, rfl⟩

/-- A convergent threshold pair rules out two subsequential scalar limits
lying strictly on opposite sides of its gap. -/
theorem ThresholdPairConverges.not_two_subsequentialLimits
    {α : Type*} {values : ℕ → α → ℝ} {low high : ℝ}
    (hconverges : ThresholdPairConverges values low high)
    (point : α)
    {firstSubsequence secondSubsequence : ℕ → ℕ}
    (hfirstSubsequence : StrictMono firstSubsequence)
    (hsecondSubsequence : StrictMono secondSubsequence)
    {firstLimit secondLimit : ℝ}
    (hfirstLimit : Tendsto
      (fun n ↦ values (firstSubsequence n) point)
      atTop (𝓝 firstLimit))
    (hsecondLimit : Tendsto
      (fun n ↦ values (secondSubsequence n) point)
      atTop (𝓝 secondLimit))
    (hfirstLow : firstLimit < low) (hhighSecond : high < secondLimit) :
    False := by
  rcases hconverges point (Set.mem_univ point) with hAvoidLow | hAvoidHigh
  · have hEventuallyAboveLow :=
      hfirstSubsequence.tendsto_atTop.eventually hAvoidLow
    have hEventuallyBelowLow :=
      hfirstLimit.eventually (Iio_mem_nhds hfirstLow)
    exact (hEventuallyAboveLow.and hEventuallyBelowLow).exists.elim
      fun _ h ↦ (not_lt_of_ge h.1.le h.2)
  · have hEventuallyBelowHigh :=
      hsecondSubsequence.tendsto_atTop.eventually hAvoidHigh
    have hEventuallyAboveHigh :=
      hsecondLimit.eventually (Ioi_mem_nhds hhighSecond)
    exact (hEventuallyBelowHigh.and hEventuallyAboveHigh).exists.elim
      fun _ h ↦ (not_lt_of_ge h.2.le h.1)

/-- If every rational threshold pair converges, all subsequential limits at a
fixed point agree. Rational density places a strict pair between any two
distinct candidate limits, contradicting the preceding separation lemma. -/
theorem subsequentialLimits_eq_of_rational_thresholdPairConvergence
    {α : Type*} {values : ℕ → α → ℝ}
    (hconverges : ∀ q r : ℚ, q < r →
      ThresholdPairConverges values (q : ℝ) (r : ℝ))
    (point : α)
    {firstSubsequence secondSubsequence : ℕ → ℕ}
    (hfirstSubsequence : StrictMono firstSubsequence)
    (hsecondSubsequence : StrictMono secondSubsequence)
    {firstLimit secondLimit : ℝ}
    (hfirstLimit : Tendsto
      (fun n ↦ values (firstSubsequence n) point)
      atTop (𝓝 firstLimit))
    (hsecondLimit : Tendsto
      (fun n ↦ values (secondSubsequence n) point)
      atTop (𝓝 secondLimit)) :
    firstLimit = secondLimit := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hfirstQ, hqSecond⟩ := exists_rat_btwn hlt
    obtain ⟨r, hqR, hrSecond⟩ := exists_rat_btwn hqSecond
    have hqr : q < r := by exact_mod_cast hqR
    exact (hconverges q r hqr).not_two_subsequentialLimits point
      hfirstSubsequence hsecondSubsequence hfirstLimit hsecondLimit
      hfirstQ hrSecond
  · obtain ⟨q, hsecondQ, hqFirst⟩ := exists_rat_btwn hgt
    obtain ⟨r, hqR, hrFirst⟩ := exists_rat_btwn hqFirst
    have hqr : q < r := by exact_mod_cast hqR
    exact (hconverges q r hqr).not_two_subsequentialLimits point
      hsecondSubsequence hfirstSubsequence hsecondLimit hfirstLimit
      hsecondQ hrFirst

/-- For a uniformly `[0,1]`-valued sequence, convergence of every rational
threshold pair implies pointwise scalar convergence. Compactness first gives
one subsequential limit at each point. If the full scalar sequence failed to
converge to it, a subsequence uniformly separated from that limit would have a
second convergent subsequence; rational threshold-pair convergence forces the
two limits to agree, while closedness of the separation inequality forces
them apart. -/
theorem pointwiseConvergence_of_rational_thresholdPairConvergence
    {α : Type*} {values : ℕ → α → ℝ}
    (hbounded : ∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1)
    (hconverges : ∀ q r : ℚ, q < r →
      ThresholdPairConverges values (q : ℝ) (r : ℝ)) :
    ∀ point : α, ∃ limit : ℝ,
      Tendsto (fun n ↦ values n point) atTop (𝓝 limit) := by
  intro point
  let scalarProfiles : ℕ → TruthValue :=
    fun n ↦ ⟨values n point, hbounded n point⟩
  obtain ⟨firstProfile, firstSubsequence, hfirstSubsequence,
      hfirstProfile⟩ :=
    SeqCompactSpace.tendsto_subseq scalarProfiles
  have hfirstLimit : Tendsto
      (fun n ↦ values (firstSubsequence n) point)
      atTop (𝓝 (firstProfile : ℝ)) := by
    simpa [scalarProfiles, Function.comp_def] using
      continuous_subtype_val.continuousAt.tendsto.comp hfirstProfile
  refine ⟨firstProfile, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfrequent : ∃ᶠ n in atTop,
      ε ≤ dist (values n point) (firstProfile : ℝ) := by
    rw [frequently_atTop]
    exact hnot
  obtain ⟨badSubsequence, hbadSubsequence, hbad⟩ :=
    extraction_of_frequently_atTop hfrequent
  let badProfiles : ℕ → TruthValue :=
    fun n ↦ scalarProfiles (badSubsequence n)
  obtain ⟨secondProfile, furtherSubsequence, hfurtherSubsequence,
      hsecondProfile⟩ :=
    SeqCompactSpace.tendsto_subseq badProfiles
  let secondSubsequence : ℕ → ℕ := badSubsequence ∘ furtherSubsequence
  have hsecondSubsequence : StrictMono secondSubsequence :=
    hbadSubsequence.comp hfurtherSubsequence
  have hsecondLimit : Tendsto
      (fun n ↦ values (secondSubsequence n) point)
      atTop (𝓝 (secondProfile : ℝ)) := by
    simpa [secondSubsequence, badProfiles, scalarProfiles,
      Function.comp_def] using
      continuous_subtype_val.continuousAt.tendsto.comp hsecondProfile
  have hlimitsEqual : (firstProfile : ℝ) = (secondProfile : ℝ) :=
    subsequentialLimits_eq_of_rational_thresholdPairConvergence
      hconverges point hfirstSubsequence hsecondSubsequence
      hfirstLimit hsecondLimit
  have hdistLimit : Tendsto
      (fun n ↦ dist (values (secondSubsequence n) point)
        (firstProfile : ℝ))
      atTop (𝓝 (dist (secondProfile : ℝ) (firstProfile : ℝ))) :=
    hsecondLimit.dist tendsto_const_nhds
  have hseparated : ε ≤ dist (secondProfile : ℝ) (firstProfile : ℝ) :=
    ge_of_tendsto hdistLimit <| Eventually.of_forall fun n ↦
      hbad (furtherSubsequence n)
  rw [← hlimitsEqual, dist_self] at hseparated
  exact (not_le_of_gt hε) hseparated

/-- The pure set-theoretic level-pair dichotomy that forms the combinatorial
core of Rosenthal/BFT: at fixed disjoint thresholds, some subsequence has
convergent level-set pairs or independent level-set pairs. -/
def ThresholdPairSubsequenceDichotomy : Prop :=
  ∀ (α : Type u) (values : ℕ → α → ℝ) (low high : ℝ), low < high →
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      (ThresholdPairConverges
          (fun n point ↦ values (subsequence n) point) low high ∨
        ThresholdPairIndependent
          (fun n point ↦ values (subsequence n) point) low high)

/-- If one finite binary word is forbidden on every increasing tuple, then
the threshold pairs converge. Otherwise a point visiting both the low and
high sides frequently would realize that word by finite extraction. -/
theorem thresholdPairConverges_of_forbidden_finiteBinaryPattern
    {α : Type*} {values : ℕ → α → ℝ} {low high : ℝ}
    {k : ℕ} {word : Fin k → Bool}
    (hforbidden : ∀ indices : Fin k → ℕ, StrictMono indices →
      ¬ FiniteBinaryPatternRealized values low high word indices) :
    ThresholdPairConverges values low high := by
  intro point _
  by_contra hneither
  push Not at hneither
  have hlow : ∃ᶠ n in atTop, values n point ≤ low := hneither.1
  have hhigh : ∃ᶠ n in atTop, high ≤ values n point := hneither.2
  let predicate : Bool → ℕ → Prop := fun bit n ↦
    if bit = true then high ≤ values n point else values n point ≤ low
  have hfrequent : ∀ bit, ∃ᶠ n in atTop, predicate bit n := by
    intro bit
    cases bit <;> simp only [predicate, Bool.false_eq_true, ↓reduceIte,
      hlow, hhigh]
  obtain ⟨indices, hindices, hpattern⟩ :=
    exists_strictMono_fin_satisfying_of_frequently hfrequent word
  apply hforbidden indices hindices
  exact ⟨point, hpattern⟩

/-- Realization of the alternating low/high word along one finite prefix of
an infinite index sequence. -/
def AlternatingPrefixRealized {α : Type*} (values : ℕ → α → ℝ)
    (low high : ℝ) (indices : ℕ → ℕ) (length : ℕ) : Prop :=
  ∃ point : α, ∀ i : Fin length,
    if Even (i : ℕ) then values (indices i) point ≤ low
    else high ≤ values (indices i) point

/-- Every finite alternating prefix of an infinite index sequence is
realized, possibly by a different point at each length. -/
def AllAlternatingPrefixesRealized {α : Type*}
    (values : ℕ → α → ℝ) (low high : ℝ)
    (indices : ℕ → ℕ) : Prop :=
  ∀ length, AlternatingPrefixRealized values low high indices length

/-- The set of index sequences whose every finite alternating prefix is
realized is closed in Baire space. Failure is witnessed by one finite prefix,
and the cylinder fixing that prefix is an open neighborhood of failure. -/
theorem isClosed_allAlternatingPrefixesRealized
    {α : Type*} (values : ℕ → α → ℝ) (low high : ℝ) :
    IsClosed {indices : ℕ → ℕ |
      AllAlternatingPrefixesRealized values low high indices} := by
  classical
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro indices hindices
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hindices ⊢
  obtain ⟨length, hlength⟩ :=
    not_forall.mp (show ¬ ∀ length,
      AlternatingPrefixRealized values low high indices length from hindices)
  let cylinder : Set (ℕ → ℕ) :=
    ⋂ i : Fin length, {other | other i = indices i}
  have hcylinderOpen : IsOpen cylinder := by
    apply isOpen_iInter_of_finite
    intro i
    change IsOpen ((fun other : ℕ → ℕ ↦ other i) ⁻¹' {indices i})
    have hcontinuous : Continuous
        (fun other : ℕ → ℕ ↦ other (i : ℕ)) :=
      continuous_apply (i : ℕ)
    exact (isOpen_discrete ({indices i} : Set ℕ)).preimage hcontinuous
  have hindicesCylinder : indices ∈ cylinder := by
    simp [cylinder]
  apply Filter.mem_of_superset
    (hcylinderOpen.mem_nhds hindicesCylinder)
  intro other hother
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
  intro hotherAlternating
  apply hlength
  obtain ⟨point, hpoint⟩ := hotherAlternating length
  refine ⟨point, ?_⟩
  intro i
  have heq : other i = indices i :=
    Set.mem_iInter.mp hother i
  simpa only [heq] using hpoint i

end MultiFormula

end

end NormFormula.ContinuousLogic
