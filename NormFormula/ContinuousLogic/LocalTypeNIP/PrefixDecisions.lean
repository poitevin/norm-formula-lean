import NormFormula.ContinuousLogic.LocalTypeNIP.ThresholdConvergence

/-!
# Prefix cylinders, decisions, and deciding diagonals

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

/-- The closed-set Galvin--Prikry theorem in the exact subsequence form used
by Rosenthal's pair lemma. This is the correct remaining Ramsey input: every
closed set of Baire-space sequences is homogeneous on all subsequences of
some increasing base sequence. -/
def GalvinPrikryClosedSubsequenceRamsey : Prop :=
  ∀ closedSet : Set (ℕ → ℕ), IsClosed closedSet →
    ∃ base : ℕ → ℕ, StrictMono base ∧
      ((∀ subsequence : ℕ → ℕ, StrictMono subsequence →
          base ∘ subsequence ∈ closedSet) ∨
        (∀ subsequence : ℕ → ℕ, StrictMono subsequence →
          base ∘ subsequence ∉ closedSet))

/-- The basic Baire-space cylinder determined by a finite initial prefix. -/
def FinitePrefixCylinder {length : ℕ} (stem : Fin length → ℕ) :
    Set (ℕ → ℕ) :=
  {sequence | ∀ i : Fin length, sequence (i : ℕ) = stem i}

/-- Finite-prefix cylinders are open in Baire space. -/
theorem isOpen_finitePrefixCylinder {length : ℕ}
    (stem : Fin length → ℕ) :
    IsOpen (FinitePrefixCylinder stem) := by
  rw [show FinitePrefixCylinder stem = ⋂ i : Fin length,
      {sequence : ℕ → ℕ | sequence (i : ℕ) = stem i} by
    ext sequence
    simp [FinitePrefixCylinder]]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun sequence : ℕ → ℕ ↦ sequence (i : ℕ)) ⁻¹' {stem i})
  exact (isOpen_discrete ({stem i} : Set ℕ)).preimage
    (continuous_apply (i : ℕ))

/-- Every point of an open subset of Baire space has a neighborhood obtained
by fixing one finite initial segment. -/
theorem exists_finitePrefixCylinder_subset_of_isOpen
    {openSet : Set (ℕ → ℕ)} (hopen : IsOpen openSet)
    {sequence : ℕ → ℕ} (hsequence : sequence ∈ openSet) :
    ∃ length : ℕ,
      FinitePrefixCylinder (fun i : Fin length ↦ sequence i) ⊆ openSet := by
  classical
  obtain ⟨coordinates, neighborhoods, hneighborhoods, hsubset⟩ :=
    isOpen_pi_iff.mp hopen sequence hsequence
  let length : ℕ := coordinates.sup id + 1
  refine ⟨length, ?_⟩
  intro other hother
  apply hsubset
  intro coordinate hcoordinate
  have hle : coordinate ≤ coordinates.sup id :=
    Finset.le_sup (f := id) hcoordinate
  have hlt : coordinate < length := by
    dsimp only [length]
    omega
  have heq := hother ⟨coordinate, hlt⟩
  rw [heq]
  exact (hneighborhoods coordinate hcoordinate).2

/-- Galvin's open-prefix lemma in the exact combinatorial form needed for the
closed-set theorem. For every family of finite prefixes, some increasing base
sequence has the property that every subsequence has a prefix in the family,
or no subsequence has such a prefix. -/
def GalvinOpenPrefixRamsey : Prop :=
  ∀ barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop,
    ∃ base : ℕ → ℕ, StrictMono base ∧
      ((∀ subsequence : ℕ → ℕ, StrictMono subsequence →
          ∃ length : ℕ,
            barrier length (fun i ↦ base (subsequence i))) ∨
        (∀ subsequence : ℕ → ℕ, StrictMono subsequence →
          ∀ length : ℕ,
            ¬ barrier length (fun i ↦ base (subsequence i))))

/-- Galvin's open-prefix lemma implies the closed-set Galvin--Prikry theorem.
Apply the prefix lemma to cylinders contained in the open complement. In the
positive branch every subsequence lies in that complement; in the negative
branch openness would produce a forbidden witnessing cylinder. -/
theorem galvinPrikryClosedSubsequenceRamsey_of_openPrefixRamsey
    (hOpenPrefix : GalvinOpenPrefixRamsey) :
    GalvinPrikryClosedSubsequenceRamsey := by
  intro closedSet hclosed
  let barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop :=
    fun _ stem ↦ FinitePrefixCylinder stem ⊆ closedSetᶜ
  obtain ⟨base, hbase, hHit | hAvoid⟩ := hOpenPrefix barrier
  · refine ⟨base, hbase, Or.inr ?_⟩
    intro subsequence hsubsequence hmem
    obtain ⟨length, hbarrier⟩ := hHit subsequence hsubsequence
    have hcomposition : base ∘ subsequence ∈
        FinitePrefixCylinder
          (fun i : Fin length ↦ base (subsequence i)) := by
      exact fun _ ↦ rfl
    exact hbarrier hcomposition hmem
  · refine ⟨base, hbase, Or.inl ?_⟩
    intro subsequence hsubsequence
    by_contra hnotMem
    have hmemComplement : base ∘ subsequence ∈ closedSetᶜ := hnotMem
    obtain ⟨length, hcylinder⟩ :=
      exists_finitePrefixCylinder_subset_of_isOpen
        hclosed.isOpen_compl hmemComplement
    exact hAvoid subsequence hsubsequence length hcylinder

/-- An infinite tail accepts a finite stem when every further subsequence has
a finite initial extension that belongs to the prescribed prefix family. -/
def PrefixAccepts
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    {stemLength : ℕ} (stem : Fin stemLength → ℕ)
    (tail : ℕ → ℕ) : Prop :=
  ∀ subsequence : ℕ → ℕ, StrictMono subsequence →
    ∃ extensionLength : ℕ,
      barrier (stemLength + extensionLength)
        (Fin.append stem
          (fun i : Fin extensionLength ↦ tail (subsequence i)))

/-- An infinite tail rejects a finite stem when no further subsequence of the
tail accepts that stem. This hereditary form is what supports fusion. -/
def PrefixRejects
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    {stemLength : ℕ} (stem : Fin stemLength → ℕ)
    (tail : ℕ → ℕ) : Prop :=
  ∀ subsequence : ℕ → ℕ, StrictMono subsequence →
    ¬ PrefixAccepts barrier stem (tail ∘ subsequence)

/-- A stem already belonging to the barrier is accepted on every tail, using
a zero-length extension. -/
theorem prefixAccepts_of_barrier
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    (hbarrier : barrier stemLength stem) (tail : ℕ → ℕ) :
    PrefixAccepts barrier stem tail := by
  intro subsequence _hsubsequence
  refine ⟨0, ?_⟩
  have hempty : (fun i : Fin 0 ↦ tail (subsequence i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hempty, Fin.append_elim0]
  simpa only [Function.comp_apply] using hbarrier

/-- Rejection is invariant under heterogeneous equality of finite stems. -/
theorem PrefixRejects.congr_heq
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {firstLength secondLength : ℕ}
    {firstStem : Fin firstLength → ℕ}
    {secondStem : Fin secondLength → ℕ}
    {tail : ℕ → ℕ}
    (hrejects : PrefixRejects barrier firstStem tail)
    (hlength : firstLength = secondLength)
    (hstems : HEq firstStem secondStem) :
    PrefixRejects barrier secondStem tail := by
  subst secondLength
  rw [eq_of_heq hstems] at hrejects
  exact hrejects

/-- Acceptance is inherited by passing to a further subsequence of the
tail. -/
theorem PrefixAccepts.subsequence
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    {tail subsequence : ℕ → ℕ}
    (haccepts : PrefixAccepts barrier stem tail)
    (hsubsequence : StrictMono subsequence) :
    PrefixAccepts barrier stem (tail ∘ subsequence) := by
  intro further hfurther
  simpa only [Function.comp_apply] using
    haccepts (subsequence ∘ further) (hsubsequence.comp hfurther)

/-- Rejection is inherited by passing to a further subsequence of the tail. -/
theorem PrefixRejects.subsequence
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    {tail subsequence : ℕ → ℕ}
    (hrejects : PrefixRejects barrier stem tail)
    (hsubsequence : StrictMono subsequence) :
    PrefixRejects barrier stem (tail ∘ subsequence) := by
  intro further hfurther haccepts
  apply hrejects (subsequence ∘ further) (hsubsequence.comp hfurther)
  simpa only [Function.comp_apply] using haccepts

/-- Every finite stem can be decided after thinning an infinite tail: either
the thinned tail accepts it, or no further thinning can accept it. -/
theorem exists_subsequence_prefixAccepts_or_prefixRejects
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    {stemLength : ℕ} (stem : Fin stemLength → ℕ)
    (tail : ℕ → ℕ) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      (PrefixAccepts barrier stem (tail ∘ subsequence) ∨
        PrefixRejects barrier stem (tail ∘ subsequence)) := by
  classical
  by_cases haccepts : ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
        PrefixAccepts barrier stem (tail ∘ subsequence)
  · obtain ⟨subsequence, hsubsequence, haccepts⟩ := haccepts
    exact ⟨subsequence, hsubsequence, Or.inl haccepts⟩
  · refine ⟨id, strictMono_id, Or.inr ?_⟩
    intro further hfurther hfurtherAccepts
    apply haccepts
    refine ⟨further, hfurther, ?_⟩
    simpa only [Function.comp_apply, id_eq] using hfurtherAccepts

/-- After one common thinning, every stem in a finite indexed family is
decided. Earlier decisions survive the successive thinnings by heredity. -/
theorem exists_subsequence_decides_finite_prefixes
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (count : ℕ) (stemLength : Fin count → ℕ)
    (stem : ∀ i : Fin count, Fin (stemLength i) → ℕ)
    (tail : ℕ → ℕ) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ∀ i : Fin count,
        PrefixAccepts barrier (stem i) (tail ∘ subsequence) ∨
          PrefixRejects barrier (stem i) (tail ∘ subsequence) := by
  classical
  induction count with
  | zero =>
      exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ count ih =>
      let earlierLength : Fin count → ℕ :=
        fun i ↦ stemLength i.castSucc
      let earlierStem : ∀ i : Fin count, Fin (earlierLength i) → ℕ :=
        fun i ↦ stem i.castSucc
      obtain ⟨subsequence, hsubsequence, hdecidesEarlier⟩ :=
        ih earlierLength earlierStem
      obtain ⟨further, hfurther, hdecidesLast⟩ :=
        exists_subsequence_prefixAccepts_or_prefixRejects barrier
          (stem (Fin.last count)) (tail ∘ subsequence)
      refine ⟨subsequence ∘ further, hsubsequence.comp hfurther, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Function.comp_apply] using hdecidesLast
      · obtain haccepts | hrejects := hdecidesEarlier j
        · exact Or.inl <| by
            simpa only [Function.comp_apply] using
              haccepts.subsequence hfurther
        · exact Or.inr <| by
            simpa only [Function.comp_apply] using
              hrejects.subsequence hfurther

/-- The countable type of all finite natural-number stems. Enumerating this
type lets the fusion decide every possible stem without carrying a dependent
finite-stage state. -/
abbrev FiniteNatStem := Σ length : ℕ, Fin length → ℕ

noncomputable instance : Encodable FiniteNatStem :=
  Encodable.ofCountable FiniteNatStem

/-- A total enumeration of finite stems; undecodable codes default to the
empty stem. -/
noncomputable def enumeratedFiniteNatStem (code : ℕ) : FiniteNatStem :=
  (Encodable.decode code).getD ⟨0, Fin.elim0⟩

/-- Every finite stem occurs in the enumeration. -/
theorem enumeratedFiniteNatStem_surjective :
    Function.Surjective enumeratedFiniteNatStem := by
  intro stem
  refine ⟨Encodable.encode stem, ?_⟩
  simp [enumeratedFiniteNatStem, Encodable.encodek]

/-- A bundled thinning that decides one enumerated stem. -/
noncomputable def prefixDecisionSubsequence
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (stem : FiniteNatStem) (tail : ℕ → ℕ) : NatSubsequence :=
  ⟨Classical.choose
      (exists_subsequence_prefixAccepts_or_prefixRejects
        barrier stem.2 tail),
    (Classical.choose_spec
      (exists_subsequence_prefixAccepts_or_prefixRejects
        barrier stem.2 tail)).1⟩

/-- The bundled decision thinning has the promised accept-or-reject result. -/
theorem prefixDecisionSubsequence_spec
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (stem : FiniteNatStem) (tail : ℕ → ℕ) :
    PrefixAccepts barrier stem.2
        (tail ∘ prefixDecisionSubsequence barrier stem tail) ∨
      PrefixRejects barrier stem.2
        (tail ∘ prefixDecisionSubsequence barrier stem tail) :=
  (Classical.choose_spec
    (exists_subsequence_prefixAccepts_or_prefixRejects
      barrier stem.2 tail)).2

/-- The decreasing decision tower: at stage `n + 1`, refine stage `n` just
enough to decide the `n`th enumerated finite stem. -/
noncomputable def prefixDecisionTower
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) :
    ℕ → NatSubsequence
  | 0 => NatSubsequence.id
  | n + 1 =>
      (prefixDecisionTower barrier n).comp
        (prefixDecisionSubsequence barrier
          (enumeratedFiniteNatStem n) (prefixDecisionTower barrier n))

/-- Consecutive levels of the decision tower are nested subsequences. -/
theorem prefixDecisionTower_succ
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) (n : ℕ) :
    prefixDecisionTower barrier (n + 1) =
      (prefixDecisionTower barrier n).comp
        (prefixDecisionSubsequence barrier
          (enumeratedFiniteNatStem n) (prefixDecisionTower barrier n)) := by
  rfl

/-- The stem scheduled at stage `n` is decided at tower level `n + 1`. -/
theorem prefixDecisionTower_decides
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) (n : ℕ) :
    PrefixAccepts barrier (enumeratedFiniteNatStem n).2
        (prefixDecisionTower barrier (n + 1)) ∨
      PrefixRejects barrier (enumeratedFiniteNatStem n).2
        (prefixDecisionTower barrier (n + 1)) := by
  simpa only [prefixDecisionTower_succ, NatSubsequence.comp_apply,
    Function.comp_apply] using
      prefixDecisionSubsequence_spec barrier
        (enumeratedFiniteNatStem n) (prefixDecisionTower barrier n)

/-- Every level of the decision tower is strictly increasing. -/
theorem prefixDecisionTower_strictMono
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) (n : ℕ) :
    StrictMono (prefixDecisionTower barrier n) :=
  (prefixDecisionTower barrier n).strictMono_indices

/-- The range of each successor tower level is contained in the preceding
one, as required by countable diagonal refinement. -/
theorem prefixDecisionTower_range_succ_subset
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) (n : ℕ) :
    Set.range (prefixDecisionTower barrier (n + 1)) ⊆
      Set.range (prefixDecisionTower barrier n) := by
  rintro _ ⟨index, rfl⟩
  refine ⟨prefixDecisionSubsequence barrier
    (enumeratedFiniteNatStem n) (prefixDecisionTower barrier n) index, ?_⟩
  rfl

/-- A single increasing diagonal through the decision tower; every diagonal
tail factors increasingly through the corresponding tower level. -/
theorem exists_prefixDecisionDiagonal
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) :
    ∃ diagonal : ℕ → ℕ, StrictMono diagonal ∧
      ∀ k, ∃ factor : ℕ → ℕ, StrictMono factor ∧
        (fun n ↦ diagonal (k + n)) =
          prefixDecisionTower barrier k ∘ factor := by
  exact exists_strictMono_diagonal_of_nested
    (fun n ↦ prefixDecisionTower barrier n)
    (prefixDecisionTower_strictMono barrier)
    (prefixDecisionTower_range_succ_subset barrier)

/-- Every finite stem is decided on a suitable tail of one common increasing
diagonal sequence. This is the global fusion invariant extracted from the
countable decision tower. -/
theorem exists_strictMono_every_finite_prefix_decided_on_tail
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop) :
    ∃ diagonal : ℕ → ℕ, StrictMono diagonal ∧
      ∀ {length : ℕ} (stem : Fin length → ℕ),
        ∃ k : ℕ,
          PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
            PrefixRejects barrier stem (fun n ↦ diagonal (k + n)) := by
  obtain ⟨diagonal, hdiagonal, htailFactors⟩ :=
    exists_prefixDecisionDiagonal barrier
  refine ⟨diagonal, hdiagonal, ?_⟩
  intro length stem
  obtain ⟨code, hcode⟩ :=
    enumeratedFiniteNatStem_surjective ⟨length, stem⟩
  have hdecides := prefixDecisionTower_decides barrier code
  rw [hcode] at hdecides
  change PrefixAccepts barrier stem (prefixDecisionTower barrier (code + 1)) ∨
    PrefixRejects barrier stem (prefixDecisionTower barrier (code + 1))
      at hdecides
  obtain ⟨factor, hfactor, htail⟩ := htailFactors (code + 1)
  refine ⟨code + 1, ?_⟩
  obtain haccepts | hrejects := hdecides
  · exact Or.inl <| by
      rw [htail]
      exact haccepts.subsequence hfactor
  · exact Or.inr <| by
      rw [htail]
      exact hrejects.subsequence hfactor

end MultiFormula

end

end NormFormula.ContinuousLogic
