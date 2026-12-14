import NormFormula.ContinuousLogic.LocalTypeNIP.PrefixDecisions

/-!
# Rejected extensions and common tail cutoffs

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

/-- Starting at `start`, recursively choose indices that move strictly
forward and escape beyond the prescribed bound at every step. -/
def escapingSequence (bound : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | n + 1 => max (escapingSequence bound start n + 1)
      (bound (escapingSequence bound start n))

@[simp]
theorem escapingSequence_zero (bound : ℕ → ℕ) (start : ℕ) :
    escapingSequence bound start 0 = start :=
  rfl

@[simp]
theorem escapingSequence_succ (bound : ℕ → ℕ) (start n : ℕ) :
    escapingSequence bound start (n + 1) =
      max (escapingSequence bound start n + 1)
        (bound (escapingSequence bound start n)) :=
  rfl

/-- The escaping sequence is strictly increasing. -/
theorem escapingSequence_strictMono (bound : ℕ → ℕ) (start : ℕ) :
    StrictMono (escapingSequence bound start) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [escapingSequence_succ]
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

/-- Every escaping index stays beyond its starting index. -/
theorem escapingSequence_start_le (bound : ℕ → ℕ) (start n : ℕ) :
    start ≤ escapingSequence bound start n := by
  simpa only [escapingSequence_zero] using
    (escapingSequence_strictMono bound start).monotone (Nat.zero_le n)

/-- The next escaping index lies beyond the bound prescribed at the current
index. -/
theorem escapingSequence_bound_le_succ
    (bound : ℕ → ℕ) (start n : ℕ) :
    bound (escapingSequence bound start n) ≤
      escapingSequence bound start (n + 1) := by
  rw [escapingSequence_succ]
  exact le_max_right _ _

/-- Subtracting the fixed starting index turns the escaping sequence into a
strictly increasing subsequence of the ordinary tail enumeration. -/
theorem escapingSequence_sub_start_strictMono
    (bound : ℕ → ℕ) (start : ℕ) :
    StrictMono (fun n ↦ escapingSequence bound start n - start) := by
  intro m n hmn
  have hlt := escapingSequence_strictMono bound start hmn
  have hm := escapingSequence_start_le bound start m
  exact Nat.sub_lt_sub_right hm hlt

/-- The escaping sequence factors through the tail beginning at `start`. -/
theorem escapingSequence_factors_through_tail
    (bound : ℕ → ℕ) (start : ℕ) :
    escapingSequence bound start =
      (fun n ↦ start + n) ∘
        (fun n ↦ escapingSequence bound start n - start) := by
  funext n
  simp only [Function.comp_apply]
  have hn := escapingSequence_start_le bound start n
  omega

/-- From a cofinal supply of position/cutoff pairs, recursively choose a
strictly increasing sequence whose next position lies beyond the preceding
cutoff. This is the selection skeleton for the strengthened negative Galvin
fusion invariant. -/
theorem exists_strictMono_with_cutoffs_of_cofinal_pairs
    {property : ℕ → ℕ → Prop}
    (hcofinal : ∀ bound : ℕ, ∃ position cutoff : ℕ,
      bound ≤ position ∧ position < cutoff ∧ property position cutoff)
    (start : ℕ) :
    ∃ positions cutoffs : ℕ → ℕ,
      StrictMono positions ∧
        (∀ n, positions n < cutoffs n) ∧
        (∀ n, cutoffs n ≤ positions (n + 1)) ∧
        ∀ n, property (positions n) (cutoffs n) := by
  classical
  choose position cutoff hspec using hcofinal
  let bounds : ℕ → ℕ :=
    fun n ↦ Nat.rec start (fun _ previous ↦ cutoff previous) n
  let positions : ℕ → ℕ := fun n ↦ position (bounds n)
  let cutoffs : ℕ → ℕ := fun n ↦ cutoff (bounds n)
  refine ⟨positions, cutoffs, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    exact ((hspec (bounds n)).2.1).trans_le <| by
      change cutoff (bounds n) ≤ position (bounds (n + 1))
      simp only [bounds]
      exact (hspec (cutoff (bounds n))).1
  · intro n
    exact (hspec (bounds n)).2.1
  · intro n
    change cutoff (bounds n) ≤ position (bounds (n + 1))
    simp only [bounds]
    exact (hspec (cutoff (bounds n))).1
  · intro n
    exact (hspec (bounds n)).2.2

/-- Moving the cutoff forward gives a strictly increasing factor between two
ordinary tails of the same sequence. -/
theorem strictMono_tailShift {first second : ℕ} (_h : first ≤ second) :
    StrictMono (fun n ↦ second - first + n) := by
  exact strictMono_nat_of_lt_succ fun n ↦ by omega

/-- A later ordinary tail factors through an earlier one. -/
theorem sequenceTail_comp_tailShift
    (sequence : ℕ → ℕ) {first second : ℕ} (h : first ≤ second) :
    (fun n ↦ sequence (first + n)) ∘
        (fun n ↦ second - first + n) =
      (fun n ↦ sequence (second + n)) := by
  funext n
  simp only [Function.comp_apply]
  congr 1
  omega

/-- Acceptance persists when the cutoff of an ordinary sequence tail is
moved forward. -/
theorem PrefixAccepts.later_tail
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    {sequence : ℕ → ℕ} {first second : ℕ}
    (haccepts : PrefixAccepts barrier stem
      (fun n ↦ sequence (first + n)))
    (h : first ≤ second) :
    PrefixAccepts barrier stem (fun n ↦ sequence (second + n)) := by
  rw [← sequenceTail_comp_tailShift sequence h]
  exact haccepts.subsequence (strictMono_tailShift h)

/-- Hereditary rejection persists when the cutoff of an ordinary sequence
tail is moved forward. -/
theorem PrefixRejects.later_tail
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    {sequence : ℕ → ℕ} {first second : ℕ}
    (hrejects : PrefixRejects barrier stem
      (fun n ↦ sequence (first + n)))
    (h : first ≤ second) :
    PrefixRejects barrier stem (fun n ↦ sequence (second + n)) := by
  rw [← sequenceTail_comp_tailShift sequence h]
  exact hrejects.subsequence (strictMono_tailShift h)

/-- If a one-point extension of a stem is accepted on a tail that contains
the rest of a chosen subsequence, concatenate the accepted extension to
obtain one barrier prefix of that chosen subsequence. -/
theorem exists_barrier_extension_of_prefixAccepts_singleton
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {stemLength : ℕ} {stem : Fin stemLength → ℕ}
    {first : ℕ} {remaining sequence subsequence factor : ℕ → ℕ}
    (haccepts : PrefixAccepts barrier
      (Fin.append stem (fun _ : Fin 1 ↦ first)) remaining)
    (hfactor : StrictMono factor)
    (hfirst : sequence (subsequence 0) = first)
    (hremainder : ∀ i, remaining (factor i) =
      sequence (subsequence (i + 1))) :
    ∃ extensionLength : ℕ,
      barrier (stemLength + extensionLength)
        (Fin.append stem
          (fun i : Fin extensionLength ↦ sequence (subsequence i))) := by
  obtain ⟨length, hbarrier⟩ := haccepts factor hfactor
  refine ⟨1 + length, ?_⟩
  have hextension :
      (fun i : Fin (1 + length) ↦ sequence (subsequence i)) =
        Fin.append (fun _ : Fin 1 ↦ first)
          (fun i : Fin length ↦ remaining (factor i)) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [Fin.append_left] using hfirst
    · simpa only [Fin.append_right, Fin.val_natAdd, Nat.add_comm] using
        (hremainder j).symm
  rw [Fin.append_assoc, ← hextension] at hbarrier
  convert hbarrier using 1
  · omega
  · have hlength : stemLength + (1 + length) =
        (stemLength + 1) + length := by omega
    rw [Fin.heq_fun_iff hlength]
    intro i
    rfl

/-- If a stem is hereditarily rejected on one tail of a globally deciding
sequence, some later one-point extension is again hereditarily rejected.
Otherwise choose accepting cutoffs for every extension, escape beyond them,
and obtain an accepted subsequence of the allegedly rejecting tail. -/
theorem exists_rejected_singleton_extension
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    {stemLength : ℕ} (stem : Fin stemLength → ℕ)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (otherStem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier otherStem
            (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier otherStem
            (fun n ↦ diagonal (k + n)))
    {start : ℕ}
    (hrejects : PrefixRejects barrier stem
      (fun n ↦ diagonal (start + n))) :
    ∃ position cutoff : ℕ,
      start ≤ position ∧ position < cutoff ∧
        PrefixRejects barrier
          (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
          (fun n ↦ diagonal (cutoff + n)) := by
  classical
  by_contra hnone
  have hnoReject : ∀ position cutoff : ℕ,
      start ≤ position → position < cutoff →
      ¬ PrefixRejects barrier
        (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
        (fun n ↦ diagonal (cutoff + n)) := by
    intro position cutoff hposition hcutoff hreject
    apply hnone
    exact ⟨position, cutoff, hposition, hcutoff, hreject⟩
  have haccepted : ∀ position : ℕ, start ≤ position →
      ∃ cutoff : ℕ, position < cutoff ∧
        PrefixAccepts barrier
          (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
          (fun n ↦ diagonal (cutoff + n)) := by
    intro position hposition
    obtain ⟨decisionCutoff, haccepts | hrejects⟩ :=
      hdecides (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
    · let cutoff := max decisionCutoff (position + 1)
      refine ⟨cutoff, ?_, haccepts.later_tail (le_max_left _ _)⟩
      exact (Nat.lt_succ_self position).trans_le (le_max_right _ _)
    · let cutoff := max decisionCutoff (position + 1)
      have hpositionCutoff : position < cutoff :=
        (Nat.lt_succ_self position).trans_le (le_max_right _ _)
      exfalso
      exact hnoReject position cutoff hposition hpositionCutoff
        (hrejects.later_tail (le_max_left _ _))
  let cutoff : ℕ → ℕ := fun position ↦
    if hposition : start ≤ position then
      Classical.choose (haccepted position hposition)
    else 0
  have hcutoff_accepts : ∀ position, start ≤ position →
      PrefixAccepts barrier
        (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
        (fun n ↦ diagonal (cutoff position + n)) := by
    intro position hposition
    simp only [cutoff, hposition, dite_true]
    exact (Classical.choose_spec (haccepted position hposition)).2
  let positions : ℕ → ℕ := escapingSequence cutoff start
  let selected : ℕ → ℕ := fun n ↦ diagonal (positions n)
  have hpositions : StrictMono positions :=
    escapingSequence_strictMono cutoff start
  have hpositionsStart : ∀ n, start ≤ positions n :=
    escapingSequence_start_le cutoff start
  have hselectedAccepts : PrefixAccepts barrier stem selected := by
    intro subsequence hsubsequence
    let firstPosition : ℕ := positions (subsequence 0)
    have hfirstPosition : start ≤ firstPosition :=
      hpositionsStart (subsequence 0)
    have haccepts := hcutoff_accepts firstPosition hfirstPosition
    let factor : ℕ → ℕ := fun i ↦
      positions (subsequence (i + 1)) - cutoff firstPosition
    have hcutoff_le : ∀ i, cutoff firstPosition ≤
        positions (subsequence (i + 1)) := by
      intro i
      have hbound : cutoff firstPosition ≤
          positions (subsequence 0 + 1) := by
        exact escapingSequence_bound_le_succ cutoff start (subsequence 0)
      have hindices : subsequence 0 + 1 ≤ subsequence (i + 1) := by
        exact Nat.succ_le_of_lt <| by
          simpa only [Nat.succ_eq_add_one] using
            hsubsequence (Nat.zero_lt_succ i)
      exact hbound.trans (hpositions.monotone hindices)
    have hfactor : StrictMono factor := by
      intro i j hij
      apply Nat.sub_lt_sub_right (hcutoff_le i)
      apply hpositions
      apply hsubsequence
      omega
    apply exists_barrier_extension_of_prefixAccepts_singleton
      haccepts hfactor
    · rfl
    · intro i
      dsimp only [factor, firstPosition, selected]
      congr 1
      exact Nat.add_sub_of_le (hcutoff_le i)
  let tailFactor : ℕ → ℕ := fun n ↦ positions n - start
  have htailFactor : StrictMono tailFactor :=
    escapingSequence_sub_start_strictMono cutoff start
  apply hrejects tailFactor htailFactor
  have hfactorization := escapingSequence_factors_through_tail cutoff start
  change PrefixAccepts barrier stem
    ((fun n ↦ diagonal (start + n)) ∘ tailFactor)
  rw [show (fun n ↦ diagonal (start + n)) ∘ tailFactor = selected by
    funext n
    simp only [Function.comp_apply, tailFactor, selected]
    congr 1
    exact (congrFun hfactorization n).symm]
  exact hselectedAccepts

/-- Strengthened rejected-extension theorem: beyond one boundary, every
candidate position has a singleton extension rejected on some later tail.
If failures were cofinal, choose accepted position/cutoff pairs recursively;
their sparse diagonal subsequence would accept the original rejected stem. -/
theorem exists_boundary_rejected_singleton_extensions
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    {stemLength : ℕ} (stem : Fin stemLength → ℕ)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (otherStem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier otherStem
            (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier otherStem
            (fun n ↦ diagonal (k + n)))
    {start : ℕ}
    (hrejects : PrefixRejects barrier stem
      (fun n ↦ diagonal (start + n))) :
    ∃ boundary : ℕ, start ≤ boundary ∧
      ∀ position : ℕ, boundary ≤ position →
        ∃ cutoff : ℕ, position < cutoff ∧
          PrefixRejects barrier
            (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
            (fun n ↦ diagonal (cutoff + n)) := by
  classical
  by_contra hnone
  have hcofinal : ∀ bound : ℕ, ∃ position cutoff : ℕ,
      bound ≤ position ∧ position < cutoff ∧
        (start ≤ position ∧ PrefixAccepts barrier
          (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
          (fun n ↦ diagonal (cutoff + n))) := by
    intro bound
    let boundary := max start bound
    have hbad : ∃ position : ℕ, boundary ≤ position ∧
        ∀ cutoff : ℕ, position < cutoff →
          ¬ PrefixRejects barrier
            (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
            (fun n ↦ diagonal (cutoff + n)) := by
      by_contra hbad
      apply hnone
      refine ⟨boundary, le_max_left _ _, ?_⟩
      intro position hposition
      by_contra hnoCutoff
      apply hbad
      refine ⟨position, hposition, ?_⟩
      intro cutoff hpositionCutoff hreject
      apply hnoCutoff
      exact ⟨cutoff, hpositionCutoff, hreject⟩
    obtain ⟨position, hposition, hnoReject⟩ := hbad
    obtain ⟨decisionCutoff, haccepts | hrejects⟩ :=
      hdecides (Fin.append stem (fun _ : Fin 1 ↦ diagonal position))
    · let cutoff := max decisionCutoff (position + 1)
      refine ⟨position, cutoff, le_trans (le_max_right _ _) hposition,
        (Nat.lt_succ_self position).trans_le (le_max_right _ _),
        le_trans (le_max_left _ _) hposition,
        haccepts.later_tail (le_max_left _ _)⟩
    · let cutoff := max decisionCutoff (position + 1)
      have hpositionCutoff : position < cutoff :=
        (Nat.lt_succ_self position).trans_le (le_max_right _ _)
      exfalso
      exact hnoReject cutoff hpositionCutoff
        (hrejects.later_tail (le_max_left _ _))
  obtain ⟨positions, cutoffs, hpositions, _hpositionCutoff,
      hcutoffNext, haccepts⟩ :=
    exists_strictMono_with_cutoffs_of_cofinal_pairs hcofinal start
  let selected : ℕ → ℕ := fun n ↦ diagonal (positions n)
  have hselectedAccepts : PrefixAccepts barrier stem selected := by
    intro subsequence hsubsequence
    let firstIndex : ℕ := subsequence 0
    have haccepts := (haccepts firstIndex).2
    let factor : ℕ → ℕ := fun i ↦
      positions (subsequence (i + 1)) - cutoffs firstIndex
    have hcutoff_le : ∀ i, cutoffs firstIndex ≤
        positions (subsequence (i + 1)) := by
      intro i
      have hindices : firstIndex + 1 ≤ subsequence (i + 1) := by
        exact Nat.succ_le_of_lt <| by
          simpa only [firstIndex, Nat.succ_eq_add_one] using
            hsubsequence (Nat.zero_lt_succ i)
      exact (hcutoffNext firstIndex).trans (hpositions.monotone hindices)
    have hfactor : StrictMono factor := by
      intro i j hij
      apply Nat.sub_lt_sub_right (hcutoff_le i)
      apply hpositions
      apply hsubsequence
      omega
    apply exists_barrier_extension_of_prefixAccepts_singleton
      haccepts hfactor
    · rfl
    · intro i
      dsimp only [factor, firstIndex, selected]
      congr 1
      exact Nat.add_sub_of_le (hcutoff_le i)
  let tailFactor : ℕ → ℕ := fun n ↦ positions n - start
  have htailFactor : StrictMono tailFactor := by
    intro i j hij
    apply Nat.sub_lt_sub_right (haccepts i).1
    exact hpositions hij
  apply hrejects tailFactor htailFactor
  rw [show (fun n ↦ diagonal (start + n)) ∘ tailFactor = selected by
    funext n
    simp only [Function.comp_apply, tailFactor, selected]
    congr 1
    exact Nat.add_sub_of_le (haccepts n).1]
  exact hselectedAccepts

/-- Finitely many stems rejected on one common tail admit a simultaneous
one-point rejected extension. Choose a position beyond the maximum of their
eventual-rejection boundaries, then move the finitely many resulting
rejecting tails to one common later cutoff. -/
theorem exists_common_rejected_singleton_extensions
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (otherStem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier otherStem
            (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier otherStem
            (fun n ↦ diagonal (k + n)))
    (count : ℕ) (stemLength : Fin count → ℕ)
    (stem : ∀ i : Fin count, Fin (stemLength i) → ℕ)
    {start : ℕ}
    (hrejects : ∀ i : Fin count, PrefixRejects barrier (stem i)
      (fun n ↦ diagonal (start + n))) :
    ∃ position cutoff : ℕ,
      start ≤ position ∧ position < cutoff ∧
        ∀ i : Fin count,
          PrefixRejects barrier
            (Fin.append (stem i) (fun _ : Fin 1 ↦ diagonal position))
            (fun n ↦ diagonal (cutoff + n)) := by
  classical
  have heventual : ∀ i : Fin count, ∃ boundary : ℕ,
      start ≤ boundary ∧
        ∀ position : ℕ, boundary ≤ position →
          ∃ cutoff : ℕ, position < cutoff ∧
            PrefixRejects barrier
              (Fin.append (stem i)
                (fun _ : Fin 1 ↦ diagonal position))
              (fun n ↦ diagonal (cutoff + n)) := by
    intro i
    exact exists_boundary_rejected_singleton_extensions barrier
      (stem i) diagonal hdecides (hrejects i)
  let boundaryOf : Fin count → ℕ :=
    fun i ↦ Classical.choose (heventual i)
  have hboundaryOf : ∀ i : Fin count,
      start ≤ boundaryOf i ∧
        ∀ position : ℕ, boundaryOf i ≤ position →
          ∃ cutoff : ℕ, position < cutoff ∧
            PrefixRejects barrier
              (Fin.append (stem i)
                (fun _ : Fin 1 ↦ diagonal position))
              (fun n ↦ diagonal (cutoff + n)) := by
    intro i
    exact Classical.choose_spec (heventual i)
  let position : ℕ := max start (Finset.univ.sup boundaryOf)
  have hpositionStart : start ≤ position := le_max_left _ _
  have hpositionBoundary : ∀ i : Fin count, boundaryOf i ≤ position := by
    intro i
    exact (Finset.le_sup (f := boundaryOf) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  have hcutoffExists : ∀ i : Fin count, ∃ cutoff : ℕ,
      position < cutoff ∧
        PrefixRejects barrier
          (Fin.append (stem i) (fun _ : Fin 1 ↦ diagonal position))
          (fun n ↦ diagonal (cutoff + n)) := by
    intro i
    exact (hboundaryOf i).2 position (hpositionBoundary i)
  let cutoffOf : Fin count → ℕ :=
    fun i ↦ Classical.choose (hcutoffExists i)
  have hcutoffOf : ∀ i : Fin count,
      position < cutoffOf i ∧
        PrefixRejects barrier
          (Fin.append (stem i) (fun _ : Fin 1 ↦ diagonal position))
          (fun n ↦ diagonal (cutoffOf i + n)) := by
    intro i
    exact Classical.choose_spec (hcutoffExists i)
  let cutoff : ℕ := max (position + 1) (Finset.univ.sup cutoffOf)
  refine ⟨position, cutoff, hpositionStart, ?_, ?_⟩
  · exact (Nat.lt_succ_self position).trans_le (le_max_left _ _)
  · intro i
    exact (hcutoffOf i).2.later_tail <|
      (Finset.le_sup (f := cutoffOf) (Finset.mem_univ i)).trans
        (le_max_right _ _)

end MultiFormula

end

end NormFormula.ContinuousLogic
