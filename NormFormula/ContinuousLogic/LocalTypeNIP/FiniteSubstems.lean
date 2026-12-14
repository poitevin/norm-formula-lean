import NormFormula.ContinuousLogic.LocalTypeNIP.RejectedExtensions

/-!
# Finite substems and extension bookkeeping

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

/-- The finite number of order-preserving sub-stems of a position stem. A
sub-stem is represented by the finite subset of positions that it retains. -/
def finiteSubstemCount (length : ℕ) : ℕ :=
  Fintype.card (Finset (Fin length))

/-- A finite enumeration of all subsets of `Fin length`, hence of all
order-preserving sub-stems of a length-`length` position stem. -/
noncomputable def enumeratedFiniteSubstem (length : ℕ) :
    Fin (finiteSubstemCount length) → Finset (Fin length) :=
  (Fintype.equivFin (Finset (Fin length))).symm

/-- Every finite subset, and therefore every order-preserving sub-stem,
occurs in `enumeratedFiniteSubstem`. -/
theorem enumeratedFiniteSubstem_surjective (length : ℕ) :
    Function.Surjective (enumeratedFiniteSubstem length) := by
  exact (Fintype.equivFin (Finset (Fin length))).symm.surjective

/-- Restrict a finite position stem to a finite subset, listed in increasing
order. -/
def selectedSubstem {length : ℕ} (positions : Fin length → ℕ)
    (subset : Finset (Fin length)) : Fin subset.card → ℕ :=
  fun i ↦ positions (subset.orderEmbOfFin rfl i)

/-- An increasing selected position stem has increasing order-preserving
sub-stems. -/
theorem selectedSubstem_strictMono
    {length : ℕ} {positions : Fin length → ℕ}
    (hpositions : StrictMono positions) (subset : Finset (Fin length)) :
    StrictMono (selectedSubstem positions subset) :=
  hpositions.comp (subset.orderEmbOfFin rfl).strictMono

/-- Every subset of `Fin (length + 1)` is uniquely of one of the two forms
needed by fusion: a lifted old subset, or a lifted old subset together with
the new last position. Only existence is needed downstream. -/
theorem exists_finset_castSucc_decomposition
    {length : ℕ} (subset : Finset (Fin (length + 1))) :
    ∃ oldSubset : Finset (Fin length),
      subset = oldSubset.map Fin.castSuccEmb ∨
        subset = insert (Fin.last length)
          (oldSubset.map Fin.castSuccEmb) := by
  classical
  let oldSubset : Finset (Fin length) :=
    subset.preimage Fin.castSucc (Fin.castSucc_injective length).injOn
  have hmem : ∀ i : Fin (length + 1),
      i ∈ oldSubset.map Fin.castSuccEmb ↔
        i ∈ subset ∧ i ≠ Fin.last length := by
    intro i
    constructor
    · intro hi
      simp only [Finset.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      exact ⟨Finset.mem_preimage.mp hj, Fin.castSucc_ne_last j⟩
    · rintro ⟨hi, hiLast⟩
      have hiLt : (i : ℕ) < length := by
        by_contra hnot
        have hiVal : (i : ℕ) = length := by omega
        apply hiLast
        exact Fin.ext hiVal
      let j : Fin length := ⟨i, hiLt⟩
      have hj : j.castSucc = i := Fin.ext rfl
      refine Finset.mem_map.mpr ⟨j, ?_, hj⟩
      exact Finset.mem_preimage.mpr <| by simpa only [hj] using hi
  refine ⟨oldSubset, ?_⟩
  by_cases hlast : Fin.last length ∈ subset
  · apply Or.inr
    ext i
    rw [Finset.mem_insert, hmem]
    constructor
    · intro hi
      by_cases hiLast : i = Fin.last length
      · exact Or.inl hiLast
      · exact Or.inr ⟨hi, hiLast⟩
    · rintro (rfl | ⟨hi, _⟩)
      · exact hlast
      · exact hi
  · apply Or.inl
    ext i
    rw [hmem]
    constructor
    · intro hi
      exact ⟨hi, fun hiLast ↦ hlast (hiLast ▸ hi)⟩
    · exact fun hi ↦ hi.1

/-- Lifting an old subset through `Fin.castSucc` does not change its selected
sub-stem when the ambient position stem is extended at the end. The result is
heterogeneous only because `Finset.card_map` is propositional. -/
theorem selectedSubstem_map_castSucc_heq
    {length : ℕ} (positions : Fin length → ℕ) (last : ℕ)
    (subset : Finset (Fin length)) :
    HEq
      (selectedSubstem
        (Fin.append positions (fun _ : Fin 1 ↦ last))
        (subset.map Fin.castSuccEmb))
      (selectedSubstem positions subset) := by
  classical
  let lifted : Finset (Fin (length + 1)) :=
    subset.map Fin.castSuccEmb
  have hcard : lifted.card = subset.card := by
    simp only [lifted, Finset.card_map]
  have hemb :
      (fun i : Fin subset.card ↦
        (subset.orderEmbOfFin rfl i).castSucc) =
        lifted.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      simp only [lifted, Finset.mem_map]
      exact ⟨subset.orderEmbOfFin rfl i,
        subset.orderEmbOfFin_mem rfl i, rfl⟩
    · exact Fin.strictMono_castSucc.comp
        (subset.orderEmbOfFin rfl).strictMono
  rw [Fin.heq_fun_iff hcard]
  intro i
  let j : Fin subset.card := Fin.cast hcard i
  change Fin.append positions (fun _ : Fin 1 ↦ last)
      (lifted.orderEmbOfFin rfl i) =
    positions (subset.orderEmbOfFin rfl j)
  have hi := congrFun hemb j
  have hij : lifted.orderEmbOfFin rfl i =
      (subset.orderEmbOfFin rfl j).castSucc := by
    simpa only [j] using hi.symm
  rw [hij]
  have hcast : (subset.orderEmbOfFin rfl j).castSucc =
      Fin.castAdd 1 (subset.orderEmbOfFin rfl j) := Fin.ext rfl
  rw [hcast, Fin.append_left]

/-- Inserting the new last index after lifting an old subset selects exactly
the old sub-stem followed by the newly appended position. -/
theorem selectedSubstem_insert_last_map_castSucc_heq
    {length : ℕ} (positions : Fin length → ℕ) (last : ℕ)
    (subset : Finset (Fin length)) :
    HEq
      (selectedSubstem
        (Fin.append positions (fun _ : Fin 1 ↦ last))
        (insert (Fin.last length) (subset.map Fin.castSuccEmb)))
      (Fin.append (selectedSubstem positions subset)
        (fun _ : Fin 1 ↦ last)) := by
  classical
  let lifted : Finset (Fin (length + 1)) :=
    subset.map Fin.castSuccEmb
  let withLast : Finset (Fin (length + 1)) :=
    insert (Fin.last length) lifted
  have hlastNotMem : Fin.last length ∉ lifted := by
    simp only [lifted, Finset.mem_map]
    rintro ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  have hcard : withLast.card = subset.card + 1 := by
    simp only [withLast, Finset.card_insert_of_notMem hlastNotMem,
      lifted, Finset.card_map]
  let candidate : Fin (subset.card + 1) → Fin (length + 1) :=
    Fin.append
      (fun i ↦ (subset.orderEmbOfFin rfl i).castSucc)
      (fun _ : Fin 1 ↦ Fin.last length)
  have hcandidateStrict : StrictMono candidate := by
    intro i j hij
    by_cases hj : (j : ℕ) < subset.card
    · let i' : Fin subset.card := ⟨i, lt_trans hij hj⟩
      let j' : Fin subset.card := ⟨j, hj⟩
      have hi : i = Fin.castAdd 1 i' := Fin.ext rfl
      have hj' : j = Fin.castAdd 1 j' := Fin.ext rfl
      rw [hi, hj']
      simp only [candidate, Fin.append_left]
      exact Fin.strictMono_castSucc
        ((subset.orderEmbOfFin rfl).strictMono hij)
    · have hjval : (j : ℕ) = subset.card := by omega
      let i' : Fin subset.card := ⟨i, by omega⟩
      have hi : i = Fin.castAdd 1 i' := Fin.ext rfl
      have hj' : j = Fin.natAdd subset.card (0 : Fin 1) := Fin.ext <| by
        simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        exact hjval
      rw [hi, hj']
      simp only [candidate, Fin.append_left, Fin.append_right]
      exact Fin.castSucc_lt_last _
  have hemb : candidate = withLast.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [candidate, Fin.append_left, withLast,
          Finset.mem_insert]
        exact Or.inr <| by
          simp only [lifted, Finset.mem_map]
          exact ⟨subset.orderEmbOfFin rfl j,
            subset.orderEmbOfFin_mem rfl j, rfl⟩
      · simp only [candidate, Fin.append_right, withLast,
          Finset.mem_insert, true_or]
    · exact hcandidateStrict
  rw [Fin.heq_fun_iff hcard]
  intro i
  let j : Fin (subset.card + 1) := Fin.cast hcard i
  change Fin.append positions (fun _ : Fin 1 ↦ last)
      (withLast.orderEmbOfFin rfl i) =
    Fin.append (selectedSubstem positions subset)
      (fun _ : Fin 1 ↦ last) j
  have hi := congrFun hemb j
  have hij : withLast.orderEmbOfFin rfl i = candidate j := by
    simpa only [j] using hi.symm
  rw [hij]
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp only [candidate, Fin.append_left, selectedSubstem]
    have hcast : (subset.orderEmbOfFin rfl k).castSucc =
        Fin.castAdd 1 (subset.orderEmbOfFin rfl k) := Fin.ext rfl
    rw [hcast, Fin.append_left]
  · simp only [candidate, Fin.append_right]
    have hlast : Fin.last length =
        Fin.natAdd length (0 : Fin 1) := Fin.ext <| by
      simp only [Fin.val_last, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    rw [hlast, Fin.append_right]

/-- If every sub-stem of a finite selected position set is rejected on one
tail, one new position and one later cutoff reject the singleton extension
of every such sub-stem simultaneously. This is the finite family needed by
the corrected negative Galvin fusion. -/
theorem exists_common_rejected_singleton_extensions_of_selectedSubstems
    (barrier : ∀ length : ℕ, (Fin length → ℕ) → Prop)
    (diagonal : ℕ → ℕ)
    (hdecides : ∀ {length : ℕ} (otherStem : Fin length → ℕ),
      ∃ k : ℕ,
        PrefixAccepts barrier otherStem
            (fun n ↦ diagonal (k + n)) ∨
          PrefixRejects barrier otherStem
            (fun n ↦ diagonal (k + n)))
    {length : ℕ} (positions : Fin length → ℕ) {start : ℕ}
    (hrejects : ∀ subset : Finset (Fin length),
      PrefixRejects barrier
        (fun i ↦ diagonal (selectedSubstem positions subset i))
        (fun n ↦ diagonal (start + n))) :
    ∃ position cutoff : ℕ,
      start ≤ position ∧ position < cutoff ∧
        ∀ subset : Finset (Fin length),
          PrefixRejects barrier
            (Fin.append
              (fun i ↦ diagonal (selectedSubstem positions subset i))
              (fun _ : Fin 1 ↦ diagonal position))
            (fun n ↦ diagonal (cutoff + n)) := by
  classical
  obtain ⟨position, cutoff, hposition, hpositionCutoff, hcommon⟩ :=
    exists_common_rejected_singleton_extensions barrier diagonal hdecides
      (finiteSubstemCount length)
      (fun code ↦ (enumeratedFiniteSubstem length code).card)
      (fun code i ↦ diagonal
        (selectedSubstem positions (enumeratedFiniteSubstem length code) i))
      (fun code ↦ hrejects (enumeratedFiniteSubstem length code))
  refine ⟨position, cutoff, hposition, hpositionCutoff, ?_⟩
  intro subset
  obtain ⟨code, rfl⟩ := enumeratedFiniteSubstem_surjective length subset
  exact hcommon code

/-- Appending one value beyond a common cutoff preserves strict increase of a
finite natural-number stem. -/
theorem strictMono_fin_append_singleton
    {length cutoff last : ℕ} {values : Fin length → ℕ}
    (hvalues : StrictMono values)
    (hbefore : ∀ i, values i < cutoff)
    (hcutoff : cutoff ≤ last) :
    StrictMono (Fin.append values (fun _ : Fin 1 ↦ last)) := by
  intro i j hij
  by_cases hj : (j : ℕ) < length
  · let i' : Fin length := ⟨i, lt_trans hij hj⟩
    let j' : Fin length := ⟨j, hj⟩
    have hi : i = Fin.castAdd 1 i' := Fin.ext rfl
    have hj' : j = Fin.castAdd 1 j' := Fin.ext rfl
    rw [hi, hj', Fin.append_left, Fin.append_left]
    exact hvalues hij
  · have hjval : (j : ℕ) = length := by omega
    let i' : Fin length := ⟨i, by omega⟩
    have hi : i = Fin.castAdd 1 i' := Fin.ext rfl
    have hj' : j = Fin.natAdd length (0 : Fin 1) := Fin.ext <| by
      simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
      exact hjval
    rw [hi, hj', Fin.append_left, Fin.append_right]
    exact (hbefore i').trans_le hcutoff

end MultiFormula

end

end NormFormula.ContinuousLogic
