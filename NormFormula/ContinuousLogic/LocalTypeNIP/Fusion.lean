import NormFormula.ContinuousLogic.LocalTypeNIP.FiniteSubstems

/-!
# Rejected-state fusion and the open-prefix Ramsey theorem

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

/-- The dependent invariant for the recursively constructed negative Galvin
branch: a strictly increasing finite position stem lies before `cutoff`, and
its image under the globally deciding diagonal is rejected on that tail. -/
structure RejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ) (length : ℕ) where
  positions : Fin length → ℕ
  cutoff : ℕ
  strictMono_positions : StrictMono positions
  positions_lt_cutoff : ∀ i, positions i < cutoff
  rejects : PrefixRejects barrier
    (fun i ↦ diagonal (positions i))
    (fun n ↦ diagonal (cutoff + n))

/-- A rejected empty stem supplies the initial negative-branch fusion
state. -/
def initialRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ) (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    RejectedFusionState barrier diagonal 0 where
  positions := Fin.elim0
  cutoff := start
  strictMono_positions := fun i ↦ Fin.elim0 i
  positions_lt_cutoff := fun i ↦ Fin.elim0 i
  rejects := hrejects

/-- Coherence relation between successive negative-branch fusion states. The
old position stem is preserved exactly, and the new last position lies beyond
the old cutoff. -/
def RejectedFusionState.Extends
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {diagonal : ℕ → ℕ} {length : ℕ}
    (current : RejectedFusionState barrier diagonal length)
    (next : RejectedFusionState barrier diagonal (length + 1)) : Prop :=
  (∀ i : Fin length, next.positions i.castSucc = current.positions i) ∧
    current.cutoff ≤ next.positions (Fin.last length)

/-- The rejected-singleton-extension lemma advances any fusion state by one
coherent selected position. -/
theorem exists_nextRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : RejectedFusionState barrier diagonal length) :
    ∃ next : RejectedFusionState barrier diagonal (length + 1),
      current.Extends next := by
  classical
  obtain ⟨position, nextCutoff, hposition, hpositionCutoff, hrejects⟩ :=
    exists_rejected_singleton_extension barrier
      (fun i ↦ diagonal (current.positions i)) diagonal hdecides
      current.rejects
  let nextPositions : Fin (length + 1) → ℕ :=
    Fin.append current.positions (fun _ : Fin 1 ↦ position)
  have hnextStrict : StrictMono nextPositions :=
    strictMono_fin_append_singleton current.strictMono_positions
      current.positions_lt_cutoff hposition
  have hnextBefore : ∀ i, nextPositions i < nextCutoff := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [nextPositions, Fin.append_left]
      exact ((current.positions_lt_cutoff j).trans_le hposition).trans
        hpositionCutoff
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [nextPositions, Fin.append_right] using hpositionCutoff
  have hstem : (fun i ↦ diagonal (nextPositions i)) =
      Fin.append (fun i ↦ diagonal (current.positions i))
        (fun _ : Fin 1 ↦ diagonal position) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [nextPositions, Fin.append_left]
    · simp only [nextPositions, Fin.append_right]
  let next : RejectedFusionState barrier diagonal (length + 1) :=
    { positions := nextPositions
      cutoff := nextCutoff
      strictMono_positions := hnextStrict
      positions_lt_cutoff := hnextBefore
      rejects := by
        rw [hstem]
        exact hrejects }
  refine ⟨next, ?_, ?_⟩
  · intro i
    change Fin.append current.positions (fun _ : Fin 1 ↦ position)
      i.castSucc = current.positions i
    have hi : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
    rw [hi, Fin.append_left]
  · simp only [next, nextPositions]
    have hlast : Fin.last length =
        Fin.natAdd length (0 : Fin 1) := Fin.ext <| by
      simp only [Fin.val_last, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    rw [hlast, Fin.append_right]
    exact hposition

/-- Choose the canonical next fusion state supplied by the transition
theorem. -/
noncomputable def nextRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : RejectedFusionState barrier diagonal length) :
    RejectedFusionState barrier diagonal (length + 1) :=
  Classical.choose
    (exists_nextRejectedFusionState barrier diagonal hdecides current)

/-- The chosen successor state coherently extends its predecessor. -/
theorem nextRejectedFusionState_extends
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : RejectedFusionState barrier diagonal length) :
    current.Extends
      (nextRejectedFusionState barrier diagonal hdecides current) :=
  Classical.choose_spec
    (exists_nextRejectedFusionState barrier diagonal hdecides current)

/-- The corrected dependent invariant for the negative Galvin branch. Every
order-preserving sub-stem of the selected positions, not merely the full
prefix, is rejected on one common tail. -/
structure AllSubstemsRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ) (length : ℕ) where
  positions : Fin length → ℕ
  cutoff : ℕ
  strictMono_positions : StrictMono positions
  positions_lt_cutoff : ∀ i, positions i < cutoff
  rejects_substems : ∀ subset : Finset (Fin length),
    PrefixRejects barrier
      (fun i ↦ diagonal (selectedSubstem positions subset i))
      (fun n ↦ diagonal (cutoff + n))

/-- A rejected empty stem supplies the initial corrected fusion state. Its
only finite sub-stem is again the empty stem. -/
def initialAllSubstemsRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ) (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    AllSubstemsRejectedFusionState barrier diagonal 0 where
  positions := Fin.elim0
  cutoff := start
  strictMono_positions := fun i ↦ Fin.elim0 i
  positions_lt_cutoff := fun i ↦ Fin.elim0 i
  rejects_substems := by
    intro subset
    have hsubset : subset = ∅ := by
      ext i
      exact Fin.elim0 i
    subst subset
    convert hrejects using 1
    funext i
    exact Fin.elim0 i

/-- Coherence relation for corrected fusion states: all old positions are
preserved and the new last position lies beyond the old cutoff. -/
def AllSubstemsRejectedFusionState.Extends
    {barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop}
    {diagonal : ℕ → ℕ} {length : ℕ}
    (current : AllSubstemsRejectedFusionState barrier diagonal length)
    (next : AllSubstemsRejectedFusionState barrier diagonal (length + 1)) :
    Prop :=
  (∀ i : Fin length, next.positions i.castSucc = current.positions i) ∧
    current.cutoff ≤ next.positions (Fin.last length)

/-- The simultaneous rejected-extension theorem advances the corrected
fusion invariant by one coherent selected position. New sub-stems omitting
the point inherit old rejection on the later tail; those containing it use
the simultaneous singleton-extension rejection. -/
theorem exists_nextAllSubstemsRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : AllSubstemsRejectedFusionState barrier diagonal length) :
    ∃ next : AllSubstemsRejectedFusionState barrier diagonal (length + 1),
      current.Extends next := by
  classical
  obtain ⟨position, nextCutoff, hposition, hpositionCutoff, hrejects⟩ :=
    exists_common_rejected_singleton_extensions_of_selectedSubstems
      barrier diagonal hdecides current.positions current.rejects_substems
  let nextPositions : Fin (length + 1) → ℕ :=
    Fin.append current.positions (fun _ : Fin 1 ↦ position)
  have hnextStrict : StrictMono nextPositions :=
    strictMono_fin_append_singleton current.strictMono_positions
      current.positions_lt_cutoff hposition
  have hnextBefore : ∀ i, nextPositions i < nextCutoff := by
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [nextPositions, Fin.append_left]
      exact ((current.positions_lt_cutoff j).trans_le hposition).trans
        hpositionCutoff
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [nextPositions, Fin.append_right] using hpositionCutoff
  let next : AllSubstemsRejectedFusionState barrier diagonal (length + 1) :=
    { positions := nextPositions
      cutoff := nextCutoff
      strictMono_positions := hnextStrict
      positions_lt_cutoff := hnextBefore
      rejects_substems := by
        intro subset
        obtain ⟨oldSubset, homit | hinclude⟩ :=
          exists_finset_castSucc_decomposition subset
        · subst subset
          have hold := (current.rejects_substems oldSubset).later_tail
            (hposition.trans hpositionCutoff.le)
          have hselected := selectedSubstem_map_castSucc_heq
            current.positions position oldSubset
          change PrefixRejects barrier
            (fun i ↦ diagonal
              (selectedSubstem nextPositions
                (oldSubset.map Fin.castSuccEmb) i))
            (fun n ↦ diagonal (nextCutoff + n))
          dsimp only [nextPositions]
          have hcard : oldSubset.card =
              (oldSubset.map Fin.castSuccEmb).card := by
            simp only [Finset.card_map]
          have hmapped : HEq
              (fun i ↦ diagonal
                (selectedSubstem current.positions oldSubset i))
              (fun i ↦ diagonal
                (selectedSubstem
                  (Fin.append current.positions
                    (fun _ : Fin 1 ↦ position))
                  (oldSubset.map Fin.castSuccEmb) i)) := by
            apply (Fin.heq_fun_iff hcard).2
            intro i
            exact congrArg diagonal <|
              (Fin.heq_fun_iff hcard).1 hselected.symm i
          exact hold.congr_heq hcard hmapped
        · subst subset
          have hselected :=
            selectedSubstem_insert_last_map_castSucc_heq
              current.positions position oldSubset
          change PrefixRejects barrier
            (fun i ↦ diagonal
              (selectedSubstem nextPositions
                (insert (Fin.last length)
                  (oldSubset.map Fin.castSuccEmb)) i))
            (fun n ↦ diagonal (nextCutoff + n))
          dsimp only [nextPositions]
          have hlastNotMem : Fin.last length ∉
              oldSubset.map Fin.castSuccEmb := by
            simp only [Finset.mem_map]
            rintro ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi
          have hcard : oldSubset.card + 1 =
              (insert (Fin.last length)
                (oldSubset.map Fin.castSuccEmb)).card := by
            simp only [Finset.card_insert_of_notMem hlastNotMem,
              Finset.card_map]
          have hmapped : HEq
              (fun i ↦ diagonal
                (Fin.append (selectedSubstem current.positions oldSubset)
                  (fun _ : Fin 1 ↦ position) i))
              (fun i ↦ diagonal
                (selectedSubstem
                  (Fin.append current.positions
                    (fun _ : Fin 1 ↦ position))
                  (insert (Fin.last length)
                    (oldSubset.map Fin.castSuccEmb)) i)) := by
            apply (Fin.heq_fun_iff hcard).2
            intro i
            exact congrArg diagonal <|
              (Fin.heq_fun_iff hcard).1 hselected.symm i
          have happend :
              (fun i ↦ diagonal
                (Fin.append (selectedSubstem current.positions oldSubset)
                  (fun _ : Fin 1 ↦ position) i)) =
                Fin.append
                  (fun i ↦ diagonal
                    (selectedSubstem current.positions oldSubset i))
                  (fun _ : Fin 1 ↦ diagonal position) := by
            funext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
            · simp only [Fin.append_left]
            · simp only [Fin.append_right]
          exact (hrejects oldSubset).congr_heq hcard <|
            (heq_of_eq happend.symm).trans hmapped }
  refine ⟨next, ?_, ?_⟩
  · intro i
    change Fin.append current.positions (fun _ : Fin 1 ↦ position)
      i.castSucc = current.positions i
    have hi : i.castSucc = Fin.castAdd 1 i := Fin.ext rfl
    rw [hi, Fin.append_left]
  · simp only [next, nextPositions]
    have hlast : Fin.last length =
        Fin.natAdd length (0 : Fin 1) := Fin.ext <| by
      simp only [Fin.val_last, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    rw [hlast, Fin.append_right]
    exact hposition

/-- Choose the canonical corrected successor supplied by the existence
theorem. -/
noncomputable def nextAllSubstemsRejectedFusionState
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : AllSubstemsRejectedFusionState barrier diagonal length) :
    AllSubstemsRejectedFusionState barrier diagonal (length + 1) :=
  Classical.choose
    (exists_nextAllSubstemsRejectedFusionState
      barrier diagonal hdecides current)

/-- The chosen corrected successor coherently extends its predecessor. -/
theorem nextAllSubstemsRejectedFusionState_extends
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {length : ℕ}
    (current : AllSubstemsRejectedFusionState barrier diagonal length) :
    current.Extends
      (nextAllSubstemsRejectedFusionState
        barrier diagonal hdecides current) :=
  Classical.choose_spec
    (exists_nextAllSubstemsRejectedFusionState
      barrier diagonal hdecides current)

/-- Iterate corrected fusion from a rejected empty stem. Stage `length`
contains exactly `length` selected positions. -/
noncomputable def allSubstemsRejectedFusionStates
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    ∀ length : ℕ,
      AllSubstemsRejectedFusionState barrier diagonal length
  | 0 => initialAllSubstemsRejectedFusionState
      barrier diagonal start hrejects
  | length + 1 => nextAllSubstemsRejectedFusionState
      barrier diagonal hdecides
      (allSubstemsRejectedFusionStates
        barrier diagonal hdecides start hrejects length)

/-- Consecutive stages of the corrected fusion sequence satisfy the
coherence relation. -/
theorem allSubstemsRejectedFusionStates_succ_extends
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) (length : ℕ) :
    (allSubstemsRejectedFusionStates
      barrier diagonal hdecides start hrejects length).Extends
      (allSubstemsRejectedFusionStates
        barrier diagonal hdecides start hrejects (length + 1)) := by
  exact nextAllSubstemsRejectedFusionState_extends barrier diagonal hdecides
    (allSubstemsRejectedFusionStates
      barrier diagonal hdecides start hrejects length)

/-- The infinite candidate extracted from corrected fusion: its `n`th entry
is the new last position at stage `n + 1`. -/
noncomputable def allSubstemsRejectedFusionPositions
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) (n : ℕ) : ℕ :=
  (allSubstemsRejectedFusionStates
    barrier diagonal hdecides start hrejects (n + 1)).positions (Fin.last n)

/-- The positions extracted from corrected fusion are strictly increasing. -/
theorem allSubstemsRejectedFusionPositions_strictMono
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    StrictMono (allSubstemsRejectedFusionPositions
      barrier diagonal hdecides start hrejects) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let current := allSubstemsRejectedFusionStates
    barrier diagonal hdecides start hrejects (n + 1)
  have hextends := allSubstemsRejectedFusionStates_succ_extends
    barrier diagonal hdecides start hrejects (n + 1)
  change current.positions (Fin.last n) <
    (allSubstemsRejectedFusionStates
      barrier diagonal hdecides start hrejects (n + 1 + 1)).positions
        (Fin.last (n + 1))
  exact (current.positions_lt_cutoff (Fin.last n)).trans_le hextends.2

/-- The first `length` entries of the extracted infinite position sequence
are exactly the positions stored at fusion stage `length`. -/
theorem allSubstemsRejectedFusionPositions_eq_state_positions
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    ∀ (length : ℕ) (i : Fin length),
      allSubstemsRejectedFusionPositions
          barrier diagonal hdecides start hrejects i =
        (allSubstemsRejectedFusionStates
          barrier diagonal hdecides start hrejects length).positions i := by
  intro length
  induction length with
  | zero =>
      exact fun i ↦ Fin.elim0 i
  | succ length ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rfl
      · change allSubstemsRejectedFusionPositions
          barrier diagonal hdecides start hrejects j =
          (allSubstemsRejectedFusionStates
            barrier diagonal hdecides start hrejects (length + 1)).positions
              j.castSucc
        rw [ih j]
        exact (allSubstemsRejectedFusionStates_succ_extends
          barrier diagonal hdecides start hrejects length).1 j |>.symm

/-- Every finite increasing selection from the extracted infinite sequence is
represented by a subset-selected sub-stem of one sufficiently late fusion
state. The heterogeneous equality records the finset cardinality proof. -/
theorem exists_state_selectedSubstem_heq_finite_selection
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    (start : ℕ)
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n)))
    (count : ℕ) (indices : Fin count → ℕ)
    (hindices : StrictMono indices) :
    ∃ (stage : ℕ) (subset : Finset (Fin stage)),
      subset.card = count ∧
        HEq
          (selectedSubstem
            (allSubstemsRejectedFusionStates
              barrier diagonal hdecides start hrejects stage).positions subset)
          (fun i ↦ allSubstemsRejectedFusionPositions
            barrier diagonal hdecides start hrejects (indices i)) := by
  classical
  let stage : ℕ := Finset.univ.sup indices + 1
  have hbounded : ∀ i : Fin count, indices i < stage := by
    intro i
    exact Nat.lt_succ_of_le <|
      Finset.le_sup (f := indices) (Finset.mem_univ i)
  let boundedIndices : Fin count ↪o Fin stage :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨indices i, hbounded i⟩) <| by
      intro i j hij
      exact hindices hij
  let subset : Finset (Fin stage) :=
    Finset.univ.map boundedIndices.toEmbedding
  have hcard : subset.card = count := by
    simp only [subset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hemb : (fun i : Fin count ↦ boundedIndices i) =
      subset.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      simp only [subset, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    · exact boundedIndices.strictMono
  refine ⟨stage, subset, hcard, ?_⟩
  rw [Fin.heq_fun_iff hcard]
  intro i
  let j : Fin count := Fin.cast hcard i
  change
    (allSubstemsRejectedFusionStates
      barrier diagonal hdecides start hrejects stage).positions
        (subset.orderEmbOfFin rfl i) =
      allSubstemsRejectedFusionPositions
        barrier diagonal hdecides start hrejects (indices j)
  have hi := congrFun hemb j
  have hij : subset.orderEmbOfFin rfl i = boundedIndices j := by
    simpa only [j] using hi.symm
  rw [hij]
  exact (allSubstemsRejectedFusionPositions_eq_state_positions
    barrier diagonal hdecides start hrejects stage (boundedIndices j)).symm

/-- A rejected empty stem on the globally deciding diagonal yields the
negative homogeneous branch of Galvin's open-prefix lemma. Any alleged
barrier prefix of a subsequence is represented by a rejected state sub-stem,
but a barrier stem is accepted on every tail. -/
theorem exists_strictMono_avoids_barrier_of_empty_prefixRejects
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ) (hdiagonal : StrictMono diagonal)
    (hdecides : ∀ {length : ℕ} (stem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier stem (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier stem (fun n ↦ diagonal (k + n)))
    {start : ℕ}
    (hrejects : PrefixRejects barrier (Fin.elim0 : Fin 0 → ℕ)
      (fun n ↦ diagonal (start + n))) :
    ∃ base : ℕ → ℕ, StrictMono base ∧
      ∀ subsequence : ℕ → ℕ, StrictMono subsequence →
        ∀ length : ℕ,
          ¬ barrier length (fun i ↦ base (subsequence i)) := by
  classical
  let positions := allSubstemsRejectedFusionPositions
    barrier diagonal hdecides start hrejects
  let base : ℕ → ℕ := fun n ↦ diagonal (positions n)
  have hpositions : StrictMono positions :=
    allSubstemsRejectedFusionPositions_strictMono
      barrier diagonal hdecides start hrejects
  refine ⟨base, hdiagonal.comp hpositions, ?_⟩
  intro subsequence hsubsequence length hbarrier
  let indices : Fin length → ℕ := fun i ↦ subsequence i
  have hindices : StrictMono indices := by
    intro i j hij
    exact hsubsequence hij
  obtain ⟨stage, subset, hcard, hselected⟩ :=
    exists_state_selectedSubstem_heq_finite_selection
      barrier diagonal hdecides start hrejects length indices hindices
  let state := allSubstemsRejectedFusionStates
    barrier diagonal hdecides start hrejects stage
  have hmapped : HEq
      (fun i ↦ diagonal (selectedSubstem state.positions subset i))
      (fun i ↦ diagonal (positions (indices i))) := by
    apply (Fin.heq_fun_iff hcard).2
    intro i
    exact congrArg diagonal <|
      (Fin.heq_fun_iff hcard).1 hselected i
  have htargetRejects : PrefixRejects barrier
      (fun i ↦ diagonal (positions (indices i)))
      (fun n ↦ diagonal (state.cutoff + n)) :=
    (state.rejects_substems subset).congr_heq hcard hmapped
  apply htargetRejects id strictMono_id
  apply prefixAccepts_of_barrier
  simpa only [base, positions, indices] using hbarrier

/-- Galvin's open-prefix lemma. First fuse once to decide every finite stem
on tails of one increasing diagonal, then inspect the empty stem. Acceptance
gives the hitting branch directly; rejection feeds the corrected all-sub-stem
fusion and gives the avoiding branch. -/
theorem galvinOpenPrefixRamsey : GalvinOpenPrefixRamsey := by
  intro barrier
  obtain ⟨diagonal, hdiagonal, hdecides⟩ :=
    exists_strictMono_every_finite_prefix_decided_on_tail barrier
  obtain ⟨start, haccepts | hrejects⟩ :=
    hdecides (Fin.elim0 : Fin 0 → ℕ)
  · let base : ℕ → ℕ := fun n ↦ diagonal (start + n)
    have hbase : StrictMono base := hdiagonal.comp <|
      strictMono_nat_of_lt_succ fun n ↦ by omega
    refine ⟨base, hbase, Or.inl ?_⟩
    intro subsequence hsubsequence
    obtain ⟨length, hbarrier⟩ := haccepts subsequence hsubsequence
    refine ⟨length, ?_⟩
    convert hbarrier using 1
    · omega
    · rw [Fin.heq_fun_iff (by omega)]
      intro i
      change diagonal (start + subsequence i) =
        Fin.append Fin.elim0
          (fun i ↦ diagonal (start + subsequence i)) ⟨i, by omega⟩
      have hi : (⟨i, by omega⟩ : Fin (0 + length)) =
          Fin.natAdd 0 i := Fin.ext <| by
        simp only [Fin.val_natAdd]
        omega
      rw [hi, Fin.append_right]
  · obtain ⟨base, hbase, havoids⟩ :=
      exists_strictMono_avoids_barrier_of_empty_prefixRejects
        barrier diagonal hdiagonal hdecides hrejects
    exact ⟨base, hbase, Or.inr havoids⟩

end MultiFormula

end

end NormFormula.ContinuousLogic
