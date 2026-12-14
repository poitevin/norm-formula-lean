import NormFormula.ContinuousLogic.LocalTypeNIP.Fusion

/-!
# The threshold dichotomy and pointwise BFT theorem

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

/-- The closed-set Galvin--Prikry theorem yields Rosenthal's fixed-threshold
pair dichotomy. In the negative homogeneous branch, a point visiting both
sides frequently would select an alternating subsequence in the closed set.
In the positive branch, a four-place block selector puts any prescribed
finite low/high pattern into even/odd positions of one subsequence. -/
theorem thresholdPairSubsequenceDichotomy_of_galvinPrikry
    (hGalvinPrikry : GalvinPrikryClosedSubsequenceRamsey) :
    ThresholdPairSubsequenceDichotomy.{u} := by
  classical
  intro α values low high _hgap
  let closedSet : Set (ℕ → ℕ) :=
    {indices | AllAlternatingPrefixesRealized values low high indices}
  obtain ⟨base, hbase, hAll | hNone⟩ :=
    hGalvinPrikry closedSet
      (isClosed_allAlternatingPrefixesRealized values low high)
  · let selected : ℕ → ℕ := fun n ↦ base (4 * n + 2)
    have hselected : StrictMono selected := by
      exact hbase.comp <| strictMono_nat_of_lt_succ fun n ↦ by
        omega
    refine ⟨selected, hselected, Or.inr ?_⟩
    intro E F hdisjoint
    let blockSelector : ℕ → ℕ := fun m ↦
      if Even m then
        if m / 2 ∈ F then 4 * (m / 2) + 1 else 4 * (m / 2) + 2
      else
        if m / 2 ∈ F then 4 * (m / 2) + 2 else 4 * (m / 2) + 3
    have hblockSelector : StrictMono blockSelector := by
      apply strictMono_nat_of_lt_succ
      intro m
      obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
      · have hdivEven : (2 * n) / 2 = n := by omega
        have hdivOdd : (2 * n + 1) / 2 = n := by omega
        simp only [blockSelector, even_two_mul, if_true,
          Nat.not_even_two_mul_add_one, if_false, hdivEven, hdivOdd]
        split_ifs <;> omega
      · have hsucc : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
        rw [hsucc]
        have hdivOdd : (2 * n + 1) / 2 = n := by omega
        have hdivEven : (2 * (n + 1)) / 2 = n + 1 := by omega
        simp only [blockSelector, Nat.not_even_two_mul_add_one,
          if_false, even_two_mul, if_true, hdivOdd, hdivEven]
        split_ifs <;> omega
    have hblockEven (n : ℕ) (hn : n ∉ F) :
        blockSelector (2 * n) = 4 * n + 2 := by
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [blockSelector, even_two_mul, if_true, hdiv, hn, if_false]
    have hblockOdd (n : ℕ) (hn : n ∈ F) :
        blockSelector (2 * n + 1) = 4 * n + 2 := by
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [blockSelector, Nat.not_even_two_mul_add_one,
        if_false, hdiv, hn, if_true]
    have hAlternating := hAll blockSelector hblockSelector
    change AllAlternatingPrefixesRealized values low high
      (base ∘ blockSelector) at hAlternating
    let support : Finset ℕ := E ∪ F
    let bound : ℕ := support.sup id + 1
    obtain ⟨point, hpoint⟩ := hAlternating (2 * bound)
    refine ⟨point, ?_, ?_⟩
    · intro i hiE
      have hiNotF : i ∉ F :=
        Finset.disjoint_left.mp hdisjoint hiE
      have hiSupport : i ∈ support := Finset.mem_union_left F hiE
      have hiLe : i ≤ support.sup id :=
        Finset.le_sup (f := id) hiSupport
      let position : Fin (2 * bound) := ⟨2 * i, by
        dsimp only [bound]
        omega⟩
      have hp := hpoint position
      have hpositionEven : Even (position : ℕ) := by
        exact ⟨i, by simp only [position, two_mul]⟩
      simp only [hpositionEven, if_pos, Function.comp_apply] at hp
      simpa only [selected, position, hblockEven i hiNotF] using hp
    · intro i hiF
      have hiSupport : i ∈ support := Finset.mem_union_right E hiF
      have hiLe : i ≤ support.sup id :=
        Finset.le_sup (f := id) hiSupport
      let position : Fin (2 * bound) := ⟨2 * i + 1, by
        dsimp only [bound]
        omega⟩
      have hp := hpoint position
      have hpositionNotEven : ¬ Even (position : ℕ) := by
        change ¬ Even (2 * i + 1)
        exact Nat.not_even_two_mul_add_one i
      simp only [hpositionNotEven, if_false, Function.comp_apply] at hp
      simpa only [selected, position, hblockOdd i hiF] using hp
  · refine ⟨base, hbase, Or.inl ?_⟩
    intro point _
    by_contra hneither
    push Not at hneither
    have hlow : ∃ᶠ n in atTop,
        values (base n) point ≤ low := hneither.1
    have hhigh : ∃ᶠ n in atTop,
        high ≤ values (base n) point := hneither.2
    let predicate : ℕ → ℕ → Prop := fun position n ↦
      if Even position then values (base n) point ≤ low
      else high ≤ values (base n) point
    have hfrequent : ∀ position,
        ∃ᶠ n in atTop, predicate position n := by
      intro position
      by_cases hposition : Even position
      · simpa only [predicate, hposition, if_pos] using hlow
      · simpa only [predicate, hposition, if_false] using hhigh
    obtain ⟨subsequence, hsubsequence, hpattern⟩ :=
      exists_strictMono_satisfying_of_positionwise_frequently hfrequent
    apply hNone subsequence hsubsequence
    change AllAlternatingPrefixesRealized values low high
      (base ∘ subsequence)
    intro length
    exact ⟨point, fun i ↦ hpattern i⟩

/-- If the function sequence contains no independent subsequence, the
combinatorial level-pair dichotomy selects a subsequence whose low/high pairs
converge. -/
theorem exists_thresholdPairConvergentSubsequence_of_dichotomy
    {α : Type u} {values : ℕ → α → ℝ} {low high : ℝ}
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u})
    (hgap : low < high)
    (hNoIndependent : ¬ HasIndependentSubsequence values) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ThresholdPairConverges
        (fun n point ↦ values (subsequence n) point) low high := by
  obtain ⟨subsequence, hsubsequence, hconverges | hindependent⟩ :=
    hDichotomy α values low high hgap
  · exact ⟨subsequence, hsubsequence, hconverges⟩
  · exfalso
    apply hNoIndependent
    exact ⟨subsequence, hsubsequence,
      low, high, hgap, hindependent⟩

/-- Failure to contain an independent subsequence is inherited by every
subsequence. -/
theorem not_hasIndependentSubsequence_comp
    {α : Type*} {values : ℕ → α → ℝ}
    (hNoIndependent : ¬ HasIndependentSubsequence values)
    (subsequence : ℕ → ℕ) (hsubsequence : StrictMono subsequence) :
    ¬ HasIndependentSubsequence
      (fun n point ↦ values (subsequence n) point) := by
  rintro ⟨further, hfurther, hindependent⟩
  apply hNoIndependent
  refine ⟨subsequence ∘ further, hsubsequence.comp hfurther, ?_⟩
  simpa [Function.comp_def] using hindependent

/-- Choose and bundle the threshold-pair-convergent subsequence supplied by
the fixed-pair dichotomy when independence is excluded. -/
noncomputable def convergentThresholdSubsequence
    {α : Type u} {values : ℕ → α → ℝ} {low high : ℝ}
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u})
    (hgap : low < high)
    (hNoIndependent : ¬ HasIndependentSubsequence values) :
    NatSubsequence :=
  ⟨Classical.choose
      (exists_thresholdPairConvergentSubsequence_of_dichotomy
        hDichotomy hgap hNoIndependent),
    (Classical.choose_spec
      (exists_thresholdPairConvergentSubsequence_of_dichotomy
        hDichotomy hgap hNoIndependent)).1⟩

/-- The bundled choice above has the promised threshold-pair convergence. -/
theorem convergentThresholdSubsequence_spec
    {α : Type u} {values : ℕ → α → ℝ} {low high : ℝ}
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u})
    (hgap : low < high)
    (hNoIndependent : ¬ HasIndependentSubsequence values) :
    ThresholdPairConverges
      (fun n point ↦
        values (convergentThresholdSubsequence
          hDichotomy hgap hNoIndependent n) point)
      low high :=
  (Classical.choose_spec
    (exists_thresholdPairConvergentSubsequence_of_dichotomy
      hDichotomy hgap hNoIndependent)).2

/-- Threshold-pair convergence of a tail implies convergence of the whole
sequence, since either eventual avoidance property is insensitive to a finite
prefix. -/
theorem ThresholdPairConvergesOn.of_add_left
    {α : Type*} {values : ℕ → α → ℝ} {subset : Set α}
    {low high : ℝ} (k : ℕ)
    (hconverges : ThresholdPairConvergesOn
      (fun n point ↦ values (k + n) point) low high subset) :
    ThresholdPairConvergesOn values low high subset := by
  intro point hpoint
  rcases hconverges point hpoint with hlow | hhigh
  · left
    rw [eventually_atTop] at hlow ⊢
    obtain ⟨N, hN⟩ := hlow
    refine ⟨k + N, ?_⟩
    intro n hn
    have hk : k ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hN m (by omega)
  · right
    rw [eventually_atTop] at hhigh ⊢
    obtain ⟨N, hN⟩ := hhigh
    refine ⟨k + N, ?_⟩
    intro n hn
    have hk : k ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hN m (by omega)

/-- Under the fixed-pair combinatorial dichotomy, a sequence containing no
independent subsequence has one subsequence on which every strict rational
threshold pair converges. The proof recursively refines along an enumeration
of rational pairs and then takes the nested diagonal. -/
theorem exists_subsequence_rational_thresholdPairsConverge_of_dichotomy
    {α : Type u} {values : ℕ → α → ℝ}
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u})
    (hNoIndependent : ¬ HasIndependentSubsequence values) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ∀ q r : ℚ, q < r →
        ThresholdPairConverges
          (fun n point ↦ values (subsequence n) point)
          (q : ℝ) (r : ℝ) := by
  classical
  let pairs : ℕ → ℚ × ℚ :=
    Classical.choose (exists_surjective_nat (ℚ × ℚ))
  have hpairs : Function.Surjective pairs :=
    Classical.choose_spec (exists_surjective_nat (ℚ × ℚ))
  let refineAt : ℕ → NatSubsequence → NatSubsequence :=
    fun n current ↦
      if hgap : (pairs n).1 < (pairs n).2 then
        current.comp <|
          convergentThresholdSubsequence hDichotomy
            (show ((pairs n).1 : ℝ) < ((pairs n).2 : ℝ) by
              exact_mod_cast hgap)
            (not_hasIndependentSubsequence_comp hNoIndependent
              current current.strictMono_indices)
      else current
  let tower : ℕ → NatSubsequence :=
    fun n ↦ Nat.rec NatSubsequence.id
      (fun k current ↦ refineAt k current) n
  have htowerSucc (n : ℕ) : tower (n + 1) = refineAt n (tower n) := by
    simp only [tower]
  have hnested (n : ℕ) :
      Set.range (tower (n + 1) : ℕ → ℕ) ⊆
        Set.range (tower n : ℕ → ℕ) := by
    rw [htowerSucc]
    simp only [refineAt]
    split_ifs
    · change Set.range
          ((tower n).indices ∘
            (convergentThresholdSubsequence _ _ _).indices) ⊆
          Set.range (tower n).indices
      exact Set.range_comp_subset_range _ _
    · exact Set.Subset.rfl
  have htowerConverges (n : ℕ)
      (hgap : (pairs n).1 < (pairs n).2) :
      ThresholdPairConverges
        (fun m point ↦ values (tower (n + 1) m) point)
        ((pairs n).1 : ℝ) ((pairs n).2 : ℝ) := by
    rw [htowerSucc]
    simp only [refineAt, dif_pos hgap, NatSubsequence.comp_apply]
    exact convergentThresholdSubsequence_spec hDichotomy
      (by exact_mod_cast hgap)
      (not_hasIndependentSubsequence_comp hNoIndependent
        (tower n) (tower n).strictMono_indices)
  obtain ⟨diagonal, hdiagonal, htailFactors⟩ :=
    exists_strictMono_diagonal_of_nested
      (fun n ↦ tower n) (fun n ↦ (tower n).strictMono_indices) hnested
  refine ⟨diagonal, hdiagonal, ?_⟩
  intro q r hqr
  obtain ⟨n, hn⟩ := hpairs (q, r)
  have hgap : (pairs n).1 < (pairs n).2 := by
    simpa only [hn] using hqr
  obtain ⟨factor, hfactor, htail⟩ := htailFactors (n + 1)
  have htailConverges : ThresholdPairConverges
      (fun m point ↦ values (diagonal (n + 1 + m)) point)
      (q : ℝ) (r : ℝ) := by
    have hselected :=
      (htowerConverges n hgap).comp_strictMono factor hfactor
    have hvalueTail :
        (fun m point ↦ values (diagonal (n + 1 + m)) point) =
          (fun m point ↦ values (tower (n + 1) (factor m)) point) := by
      funext m point
      rw [congrFun htail m]
      rfl
    rw [hvalueTail]
    simpa only [hn] using hselected
  exact htailConverges.of_add_left (n + 1)

/-- The fixed-threshold pair dichotomy implies the full pointwise BFT
dichotomy. For a sequence without an independent subsequence, diagonalize all
rational gaps and reconstruct scalar pointwise convergence from them. -/
theorem bftPointwiseDichotomy_of_thresholdPairSubsequenceDichotomy
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u})
    (α : Type u) [TopologicalSpace α] :
    BFTPointwiseDichotomy α := by
  intro values _hcontinuous hbounded
  by_cases hIndependent : HasIndependentSubsequence values
  · exact Or.inr hIndependent
  · left
    obtain ⟨subsequence, hsubsequence, hconverges⟩ :=
      exists_subsequence_rational_thresholdPairsConverge_of_dichotomy
        hDichotomy hIndependent
    refine ⟨subsequence, hsubsequence, ?_⟩
    exact pointwiseConvergence_of_rational_thresholdPairConvergence
      (fun n point ↦ hbounded (subsequence n) point) hconverges

/-- The compact-metrizable BFT theorem follows from the fixed-threshold pair
dichotomy, which is discharged by the Ramsey theorem below. -/
theorem compactMetrizableBFT_of_thresholdPairSubsequenceDichotomy
    (hDichotomy : ThresholdPairSubsequenceDichotomy.{u}) :
    CompactMetrizableBFT.{u} := by
  intro α _ _ _
  exact bftPointwiseDichotomy_of_thresholdPairSubsequenceDichotomy
    hDichotomy α

/-- The closed-set Galvin--Prikry theorem, now discharged from Galvin's proved
open-prefix lemma. -/
theorem galvinPrikryClosedSubsequenceRamsey :
    GalvinPrikryClosedSubsequenceRamsey :=
  galvinPrikryClosedSubsequenceRamsey_of_openPrefixRamsey
    galvinOpenPrefixRamsey

/-- Rosenthal's fixed-threshold pair dichotomy, with no remaining abstract
Ramsey premise. -/
theorem thresholdPairSubsequenceDichotomy :
    ThresholdPairSubsequenceDichotomy.{u} :=
  thresholdPairSubsequenceDichotomy_of_galvinPrikry
    galvinPrikryClosedSubsequenceRamsey

/-- The full pointwise BFT dichotomy on an arbitrary topological space,
specialized from the unconditional threshold-pair theorem. -/
theorem bftPointwiseDichotomy
    (α : Type u) [TopologicalSpace α] :
    BFTPointwiseDichotomy α :=
  bftPointwiseDichotomy_of_thresholdPairSubsequenceDichotomy
    thresholdPairSubsequenceDichotomy α

/-- The compact-metrizable BFT theorem, with the Galvin--Prikry foundation
fully internalized. -/
theorem compactMetrizableBFT : CompactMetrizableBFT.{u} :=
  compactMetrizableBFT_of_thresholdPairSubsequenceDichotomy
    thresholdPairSubsequenceDichotomy

/-- Every bounded sequence admits a subsequence converging pointwise on any
prescribed countable subset. -/
theorem exists_subsequence_convergesPointwiseOn_of_countable
    {α : Type*} {values : ℕ → α → ℝ} {subset : Set α}
    (hsubset : subset.Countable)
    (hbounded : ∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ConvergesPointwiseOn
        (fun n point ↦ values (subsequence n) point) subset := by
  letI : Countable subset := hsubset.to_subtype
  have hrestricted := hasPointwiseConvergentSubsequence_of_countable
    (values := fun (n : ℕ) (point : subset) ↦ values n point.1)
    (fun n point ↦ hbounded n point.1)
  obtain ⟨subsequence, hsubsequence, hconverges⟩ := hrestricted
  refine ⟨subsequence, hsubsequence, ?_⟩
  intro point hpoint
  exact hconverges ⟨point, hpoint⟩

/-- On a separable space the preceding diagonal argument may be carried out
on one countable dense subset. -/
theorem exists_countable_dense_subsequence_convergesPointwiseOn
    {α : Type*} [TopologicalSpace α] [SeparableSpace α]
    {values : ℕ → α → ℝ}
    (hbounded : ∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1) :
    ∃ subset : Set α, subset.Countable ∧ Dense subset ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
        ConvergesPointwiseOn
          (fun n point ↦ values (subsequence n) point) subset := by
  obtain ⟨subset, hcountable, hdense⟩ := exists_countable_dense α
  obtain ⟨subsequence, hsubsequence, hconverges⟩ :=
    exists_subsequence_convergesPointwiseOn_of_countable
      hcountable hbounded
  exact ⟨subset, hcountable, hdense, subsequence, hsubsequence, hconverges⟩

/-- The irreducible dense-extension core of the BFT theorem. After a bounded
continuous sequence with no independent subsequence has been made pointwise
convergent on a dense set, it has a further pointwise convergent subsequence
on the whole space. -/
def BFTDenseExtension (α : Type*) [TopologicalSpace α] : Prop :=
  ∀ values : ℕ → α → ℝ,
    (∀ n, Continuous (values n)) →
    (∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1) →
    (¬ HasIndependentSubsequence values) →
    ∀ subset : Set α, Dense subset → ConvergesPointwiseOn values subset →
      HasPointwiseConvergentSubsequence values

/-- On a separable space, the dense-extension principle implies the full BFT
pointwise dichotomy: first diagonalize on a countable dense set, then apply
the principle to the selected subsequence. -/
theorem bftPointwiseDichotomy_of_denseExtension
    (α : Type*) [TopologicalSpace α] [SeparableSpace α]
    (hDenseExtension : BFTDenseExtension α) :
    BFTPointwiseDichotomy α := by
  intro values hcontinuous hbounded
  by_cases hIndependent : HasIndependentSubsequence values
  · exact Or.inr hIndependent
  · left
    obtain ⟨subset, _hcountable, hdense,
        subsequence, hsubsequence, hconvergesDense⟩ :=
      exists_countable_dense_subsequence_convergesPointwiseOn hbounded
    let selected : ℕ → α → ℝ :=
      fun n point ↦ values (subsequence n) point
    have hselectedContinuous : ∀ n, Continuous (selected n) :=
      fun n ↦ hcontinuous (subsequence n)
    have hselectedBounded : ∀ n point,
        selected n point ∈ Set.Icc (0 : ℝ) 1 :=
      fun n point ↦ hbounded (subsequence n) point
    have hselectedNoIndependent : ¬ HasIndependentSubsequence selected :=
      not_hasIndependentSubsequence_comp
        hIndependent subsequence hsubsequence
    obtain ⟨further, hfurther, hconverges⟩ :=
      hDenseExtension selected hselectedContinuous hselectedBounded
        hselectedNoIndependent subset hdense hconvergesDense
    refine ⟨subsequence ∘ further, hsubsequence.comp hfurther, ?_⟩
    simpa [selected, Function.comp_def] using hconverges

/-- An alternative interface for BFT uses the dense-extension principle on
compact metrizable spaces. The unconditional proof above does not require
this interface as an additional premise. -/
def CompactMetrizableBFTDenseExtension.{κ} : Prop :=
  ∀ (α : Type κ) [TopologicalSpace α] [CompactSpace α]
    [MetrizableSpace α], BFTDenseExtension α

/-- The compact-metrizable dense-extension theorem implies the previously
isolated compact-metrizable BFT dichotomy. -/
theorem compactMetrizableBFT_of_denseExtension
    (hDenseExtension : CompactMetrizableBFTDenseExtension.{u}) :
    CompactMetrizableBFT.{u} := by
  intro α _ _ _
  letI : SeparableSpace α :=
    isSeparable_univ_iff.mp isCompact_univ.isSeparable
  exact bftPointwiseDichotomy_of_denseExtension α (hDenseExtension α)

end MultiFormula

end

end NormFormula.ContinuousLogic
