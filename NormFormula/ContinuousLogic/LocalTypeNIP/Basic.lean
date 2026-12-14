import Mathlib.Topology.Sequences
import NormFormula.ContinuousLogic.LocalTypeSpace
import NormFormula.ContinuousLogic.MultiTheoryIP

/-!
# Independence and pointwise subsequences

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

/-- A binary formula has IP on the distinguished structure itself when it has
one infinite fixed-gap witness there. -/
def HasIPOnStructure {Symbol : Type w}
    (M : MultiStructure.{u, v, w} Symbol)
    (φ : MultiFormula Symbol 1 1) : Prop :=
  ∃ low high : ℝ, low < high ∧ HasInfiniteIPWitness M φ low high

/-- NIP on the distinguished structure. -/
def IsNIPOnStructure {Symbol : Type w}
    (M : MultiStructure.{u, v, w} Symbol)
    (φ : MultiFormula Symbol 1 1) : Prop :=
  ¬ HasIPOnStructure M φ

/-- Independence of the low/high level-set pairs at fixed thresholds. -/
def ThresholdPairIndependent {α : Type*} (values : ℕ → α → ℝ)
    (low high : ℝ) : Prop :=
  ∀ E F : Finset ℕ, Disjoint E F →
    ∃ point : α,
      (∀ i ∈ E, values i point ≤ low) ∧
      (∀ i ∈ F, high ≤ values i point)

/-- Realization of one finite ordered binary low/high pattern. A `false` bit
asks for the low inequality and a `true` bit for the high inequality. -/
def FiniteBinaryPatternRealized {α : Type*} (values : ℕ → α → ℝ)
    (low high : ℝ) {k : ℕ} (word : Fin k → Bool)
    (indices : Fin k → ℕ) : Prop :=
  ∃ point : α, ∀ i,
    if word i = true then high ≤ values (indices i) point
    else values (indices i) point ≤ low

/-- If every finite ordered binary pattern is realized on every increasing
tuple, the low/high level-set pairs form an independent sequence. -/
theorem thresholdPairIndependent_of_all_finiteBinaryPatternsRealized
    {α : Type*} {values : ℕ → α → ℝ} {low high : ℝ}
    (hall : ∀ (k : ℕ) (word : Fin k → Bool)
      (indices : Fin k → ℕ), StrictMono indices →
        FiniteBinaryPatternRealized values low high word indices) :
    ThresholdPairIndependent values low high := by
  classical
  intro E F hdisjoint
  let support : Finset ℕ := E ∪ F
  let indices : Fin support.card ↪o ℕ :=
    support.orderEmbOfFin rfl
  let word : Fin support.card → Bool :=
    fun i ↦ decide (indices i ∈ F)
  obtain ⟨point, hpoint⟩ :=
    hall support.card word indices indices.strictMono
  refine ⟨point, ?_, ?_⟩
  · intro i hiE
    have hiSupport : i ∈ support := Finset.mem_union_left F hiE
    have hiRange : i ∈ Set.range (indices : Fin support.card → ℕ) := by
      rw [Finset.range_orderEmbOfFin]
      exact hiSupport
    obtain ⟨j, hj⟩ := hiRange
    have hiNotF : i ∉ F :=
      Finset.disjoint_left.mp hdisjoint hiE
    have hword : word j = false := by
      simp [word, hj, hiNotF]
    simpa only [hword, Bool.false_eq_true, ↓reduceIte, hj] using hpoint j
  · intro i hiF
    have hiSupport : i ∈ support := Finset.mem_union_right E hiF
    have hiRange : i ∈ Set.range (indices : Fin support.card → ℕ) := by
      rw [Finset.range_orderEmbOfFin]
      exact hiSupport
    obtain ⟨j, hj⟩ := hiRange
    have hword : word j = true := by
      simp [word, hj, hiF]
    simpa only [hword, ↓reduceIte, hj] using hpoint j

/-- If each of two labels occurs frequently, any prescribed finite word in
the labels can be found at strictly increasing indices. -/
theorem exists_strictMono_fin_satisfying_of_frequently
    {predicate : Bool → ℕ → Prop}
    (hfrequent : ∀ bit, ∃ᶠ n in atTop, predicate bit n)
    {k : ℕ} (word : Fin k → Bool) :
    ∃ indices : Fin k → ℕ, StrictMono indices ∧
      ∀ i, predicate (word i) (indices i) := by
  induction word using Fin.snocInduction with
  | elim0 =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
  | snoc initial bit ih =>
      obtain ⟨indices, hindices, hholds⟩ := ih
      have habove : ∀ᶠ next in atTop, ∀ i, indices i < next := by
        rw [eventually_all]
        exact fun i ↦ eventually_gt_atTop (indices i)
      obtain ⟨next, hnextAbove, hnext⟩ :=
        (habove.and_frequently (hfrequent bit)).exists
      refine ⟨Fin.snoc indices next, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.lastCases with
        | cast i =>
            induction j using Fin.lastCases with
            | cast j =>
                simpa only [Fin.snoc_castSucc] using
                  hindices (by simpa only [Fin.castSucc_lt_castSucc_iff] using hij)
            | last =>
                simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
                  hnextAbove i
        | last =>
            exact (not_lt_of_ge (Fin.le_last j) hij).elim
      · intro i
        induction i using Fin.lastCases with
        | cast i =>
            simpa only [Fin.snoc_castSucc] using hholds i
        | last =>
            simpa only [Fin.snoc_last] using hnext

/-- A position-dependent sequence of frequent predicates can be met along one
strictly increasing sequence. At each step choose a witness beyond the
previous index. -/
theorem exists_strictMono_satisfying_of_positionwise_frequently
    {predicate : ℕ → ℕ → Prop}
    (hfrequent : ∀ position, ∃ᶠ n in atTop, predicate position n) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧
      ∀ position, predicate position (indices position) := by
  classical
  let candidate : ℕ → ℕ → ℕ := fun position ↦
    Classical.choose (extraction_of_frequently_atTop (hfrequent position))
  have hcandidateStrict : ∀ position, StrictMono (candidate position) :=
    fun position ↦
      (Classical.choose_spec
        (extraction_of_frequently_atTop (hfrequent position))).1
  have hcandidate : ∀ position n,
      predicate position (candidate position n) :=
    fun position ↦
      (Classical.choose_spec
        (extraction_of_frequently_atTop (hfrequent position))).2
  let indices : ℕ → ℕ := fun n ↦
    Nat.rec (candidate 0 0)
      (fun position previous ↦
        candidate (position + 1) (previous + 1)) n
  have hindicesZero : indices 0 = candidate 0 0 := rfl
  have hindicesSucc (n : ℕ) :
      indices (n + 1) = candidate (n + 1) (indices n + 1) := by
    simp only [indices]
  refine ⟨indices, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [hindicesSucc]
    exact (Nat.lt_succ_self (indices n)).trans_le
      ((hcandidateStrict (n + 1)).id_le (indices n + 1))
  · intro position
    cases position with
    | zero =>
        rw [hindicesZero]
        exact hcandidate 0 0
    | succ n =>
        rw [hindicesSucc]
        exact hcandidate (n + 1) (indices n + 1)

/-- A sequence of real-valued functions is independent when one fixed gap
realizes every finite disjoint low/high prescription. This is the exact
topological-combinatorial hypothesis excluded by the BFT theorem. -/
def HasIndependentSequence {α : Type*} (values : ℕ → α → ℝ) : Prop :=
  ∃ low high : ℝ, low < high ∧
    ThresholdPairIndependent values low high

/-- The local-type evaluation functions indexed by a row sequence. -/
def localTypeEvaluationSequence {Symbol : Type w}
    {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} (rows : ℕ → M.Row) :
    ℕ → LocalParameterType M φ → ℝ :=
  fun n type ↦ localTypeValue (rows n) type

/-- IP on the distinguished structure is exactly the existence of an
independent sequence of continuous coordinate functions on its local
parameter type space.

For the reverse implication, an independent pattern may initially be
realized only by a limit type. Shrinking the gap and using density of the
home parameters realizes each finite prescription back in the distinguished
structure. -/
theorem hasIPOnStructure_iff_exists_independent_localTypeEvaluationSequence
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} :
    HasIPOnStructure M φ ↔
      ∃ rows : ℕ → M.Row,
        HasIndependentSequence (localTypeEvaluationSequence (φ := φ) rows) := by
  constructor
  · rintro ⟨low, high, hgap, rows, hrows⟩
    refine ⟨rows, low, high, hgap, ?_⟩
    intro E F hdisjoint
    obtain ⟨parameter, hlow, hhigh⟩ := hrows E F hdisjoint
    refine ⟨homeParameterType M φ parameter, ?_, ?_⟩
    · intro i hi
      change φ.binaryValue M (rows i) parameter ≤ low
      exact hlow i hi
    · intro i hi
      change high ≤ φ.binaryValue M (rows i) parameter
      exact hhigh i hi
  · rintro ⟨rows, low, high, hgap, hindependent⟩
    let low' : ℝ := (2 * low + high) / 3
    let high' : ℝ := (low + 2 * high) / 3
    have hlow_lt_low' : low < low' := by
      dsimp [low']
      linarith
    have hhigh'_lt_high : high' < high := by
      dsimp [high']
      linarith
    have hnewGap : low' < high' := by
      dsimp [low', high']
      linarith
    refine ⟨low', high', hnewGap, rows, ?_⟩
    intro E F hdisjoint
    obtain ⟨type, hlow, hhigh⟩ := hindependent E F hdisjoint
    let neighborhood : Set (M.Row → TruthValue) :=
      (⋂ i ∈ E,
        {profile | (profile (rows i) : ℝ) < low'}) ∩
      (⋂ i ∈ F,
        {profile | high' < (profile (rows i) : ℝ)})
    have hcoordinateContinuous : ∀ row : M.Row,
        Continuous fun profile : M.Row → TruthValue ↦
          (profile row : ℝ) := by
      intro row
      exact continuous_subtype_val.comp (continuous_apply row)
    have hneighborhoodOpen : IsOpen neighborhood := by
      apply IsOpen.inter
      · exact isOpen_biInter_finset fun i _ ↦
          isOpen_Iio.preimage (hcoordinateContinuous (rows i))
      · exact isOpen_biInter_finset fun i _ ↦
          isOpen_Ioi.preimage (hcoordinateContinuous (rows i))
    have htypeMem : type.1 ∈ neighborhood := by
      constructor
      · simp only [Set.mem_iInter]
        intro i hi
        exact (hlow i hi).trans_lt hlow_lt_low'
      · simp only [Set.mem_iInter]
        intro i hi
        exact hhigh'_lt_high.trans_le (hhigh i hi)
    obtain ⟨profile, hprofileNeighborhood, parameter, hparameter⟩ :=
      mem_closure_iff.mp type.2 neighborhood hneighborhoodOpen htypeMem
    subst profile
    refine ⟨parameter, ?_, ?_⟩
    · intro i hi
      exact le_of_lt (Set.mem_iInter.mp
        (Set.mem_iInter.mp hprofileNeighborhood.1 i) hi)
    · intro i hi
      exact le_of_lt (Set.mem_iInter.mp
        (Set.mem_iInter.mp hprofileNeighborhood.2 i) hi)

/-- NIP on the distinguished structure is therefore exactly the absence of
an independent local-type evaluation sequence. -/
theorem isNIPOnStructure_iff_no_independent_localTypeEvaluationSequence
    {Symbol : Type w} {M : MultiStructure.{u, v, w} Symbol}
    {φ : MultiFormula Symbol 1 1} :
    IsNIPOnStructure M φ ↔
      ∀ rows : ℕ → M.Row,
        ¬ HasIndependentSequence
          (localTypeEvaluationSequence (φ := φ) rows) := by
  constructor
  · intro hNIP rows hindependent
    apply hNIP
    exact
      hasIPOnStructure_iff_exists_independent_localTypeEvaluationSequence.mpr
        ⟨rows, hindependent⟩
  · intro hNoIndependent hIP
    obtain ⟨rows, hindependent⟩ :=
      hasIPOnStructure_iff_exists_independent_localTypeEvaluationSequence.mp hIP
    exact hNoIndependent rows hindependent

/-- Pointwise sequential compactness for one sequence of real-valued
functions. -/
def HasPointwiseConvergentSubsequence {α : Type*}
    (values : ℕ → α → ℝ) : Prop :=
  ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
    ∀ point : α, ∃ limit : ℝ,
      Tendsto (fun n ↦ values (subsequence n) point) atTop (𝓝 limit)

/-- A sequence contains an independent subsequence. This is the second
alternative in the BFT dichotomy; the original sequence itself need not be
independent. -/
def HasIndependentSubsequence {α : Type*}
    (values : ℕ → α → ℝ) : Prop :=
  ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
    HasIndependentSequence
      (fun n point ↦ values (subsequence n) point)

/-- A strictly increasing enumeration of a subsequence, bundled so that
successive countable refinements can be defined recursively. -/
structure NatSubsequence where
  indices : ℕ → ℕ
  strictMono_indices : StrictMono indices

instance : CoeFun NatSubsequence (fun _ ↦ ℕ → ℕ) :=
  ⟨NatSubsequence.indices⟩

namespace NatSubsequence

/-- The identity subsequence. -/
def id : NatSubsequence :=
  ⟨fun n ↦ n, strictMono_id⟩

/-- Composition of two subsequence enumerations. -/
def comp (outer inner : NatSubsequence) : NatSubsequence :=
  ⟨outer ∘ inner,
    outer.strictMono_indices.comp inner.strictMono_indices⟩

@[simp]
theorem comp_apply (outer inner : NatSubsequence) (n : ℕ) :
    outer.comp inner n = outer (inner n) :=
  rfl

end NatSubsequence

/-- The exact abstract BFT dichotomy needed below: a uniformly `[0,1]`-valued
sequence of continuous functions either has a pointwise convergent
subsequence or is independent. Isolating this proposition makes the remaining
deep topological theorem independent of the continuous-logic syntax. -/
def BFTPointwiseDichotomy (α : Type*) [TopologicalSpace α] : Prop :=
  ∀ values : ℕ → α → ℝ,
    (∀ n, Continuous (values n)) →
    (∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1) →
      HasPointwiseConvergentSubsequence values ∨
        HasIndependentSubsequence values

/-- The remaining standalone topology theorem, separated completely from the
continuous-logic application: the BFT pointwise dichotomy holds on every
compact metrizable space. -/
def CompactMetrizableBFT.{κ} : Prop :=
  ∀ (α : Type κ) [TopologicalSpace α] [CompactSpace α]
    [MetrizableSpace α], BFTPointwiseDichotomy α

/-- The elementary compactness half of the BFT dichotomy. A continuous
independent sequence on a compact space cannot converge pointwise along any
subsequence: finite independence realizes alternating finite constraints,
compactness realizes all of them at one point, and the even and odd limits
then contradict the fixed gap. -/
theorem HasIndependentSequence.no_pointwiseConvergence_along
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {values : ℕ → α → ℝ}
    (hindependentSequence : HasIndependentSequence values)
    (hcontinuous : ∀ n, Continuous (values n))
    (subsequence : ℕ → ℕ) (hsubsequence : StrictMono subsequence) :
    ¬ ∀ point : α, ∃ limit : ℝ,
        Tendsto (fun n ↦ values (subsequence n) point) atTop (𝓝 limit) := by
  classical
  obtain ⟨low, high, hgap, hindependent⟩ := hindependentSequence
  let constraint : ℕ → Set α := fun n ↦
    if Even n then
      {point | high ≤ values (subsequence n) point}
    else
      {point | values (subsequence n) point ≤ low}
  have hconstraintClosed : ∀ n, IsClosed (constraint n) := by
    intro n
    dsimp [constraint]
    split_ifs
    · exact isClosed_Ici.preimage (hcontinuous (subsequence n))
    · exact isClosed_Iic.preimage (hcontinuous (subsequence n))
  have hfinite : ∀ indices : Finset ℕ,
      ((Set.univ : Set α) ∩ ⋂ n ∈ indices, constraint n).Nonempty := by
    intro indices
    let lowIndices : Finset ℕ :=
      (indices.filter fun n ↦ ¬ Even n).image subsequence
    let highIndices : Finset ℕ :=
      (indices.filter Even).image subsequence
    have hdisjoint : Disjoint lowIndices highIndices := by
      rw [Finset.disjoint_left]
      intro i hiLow hiHigh
      obtain ⟨n, hn, hni⟩ := Finset.mem_image.mp hiLow
      obtain ⟨m, hm, hmi⟩ := Finset.mem_image.mp hiHigh
      have hnm : n = m := hsubsequence.injective (hni.trans hmi.symm)
      have hnOdd : ¬ Even n := (Finset.mem_filter.mp hn).2
      have hmEven : Even m := (Finset.mem_filter.mp hm).2
      exact hnOdd (hnm ▸ hmEven)
    obtain ⟨point, hlow, hhigh⟩ :=
      hindependent lowIndices highIndices hdisjoint
    refine ⟨point, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter]
    intro n hn
    dsimp [constraint]
    split_ifs with hnEven
    · apply hhigh (subsequence n)
      exact Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨hn, hnEven⟩, rfl⟩
    · apply hlow (subsequence n)
      exact Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨hn, hnEven⟩, rfl⟩
  obtain ⟨alternatingPoint, _, hpoint⟩ :=
    isCompact_univ.inter_iInter_nonempty
      constraint hconstraintClosed hfinite
  have hpointAll : ∀ n, alternatingPoint ∈ constraint n :=
    Set.mem_iInter.mp hpoint
  intro hconverges
  obtain ⟨limit, hlimit⟩ := hconverges alternatingPoint
  have hevenMono : StrictMono (fun n : ℕ ↦ 2 * n) := by
    intro m n hmn
    change 2 * m < 2 * n
    omega
  have hoddMono : StrictMono (fun n : ℕ ↦ 2 * n + 1) := by
    intro m n hmn
    change 2 * m + 1 < 2 * n + 1
    omega
  have hevenLimit := hlimit.comp hevenMono.tendsto_atTop
  have hoddLimit := hlimit.comp hoddMono.tendsto_atTop
  have hevenBound : ∀ n : ℕ,
      high ≤ values (subsequence (2 * n)) alternatingPoint := by
    intro n
    have hn := hpointAll (2 * n)
    simpa [constraint] using hn
  have hoddBound : ∀ n : ℕ,
      values (subsequence (2 * n + 1)) alternatingPoint ≤ low := by
    intro n
    have hn := hpointAll (2 * n + 1)
    simpa [constraint, show ¬ Even (2 * n + 1) by
      exact Nat.not_even_iff_odd.mpr ⟨n, rfl⟩] using hn
  have hhighLimit : high ≤ limit :=
    ge_of_tendsto hevenLimit (Eventually.of_forall hevenBound)
  have hlimitLow : limit ≤ low :=
    le_of_tendsto hoddLimit (Eventually.of_forall hoddBound)
  linarith

/-- In particular, a continuous independent sequence on a compact space has
no pointwise convergent subsequence. -/
theorem HasIndependentSequence.no_pointwiseConvergentSubsequence
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    {values : ℕ → α → ℝ}
    (hindependent : HasIndependentSequence values)
    (hcontinuous : ∀ n, Continuous (values n)) :
    ¬ HasPointwiseConvergentSubsequence values := by
  rintro ⟨subsequence, hsubsequence, hconverges⟩
  exact hindependent.no_pointwiseConvergence_along
    hcontinuous subsequence hsubsequence hconverges

/-- On a countable domain, boundedness alone gives a pointwise convergent
subsequence. Package the functions as a sequence in the compact metrizable
countable product `[0,1]^α` and apply ordinary sequential compactness. This is
the diagonal compactness component of the BFT argument. -/
theorem hasPointwiseConvergentSubsequence_of_countable
    {α : Type*} [Countable α] {values : ℕ → α → ℝ}
    (hbounded : ∀ n point, values n point ∈ Set.Icc (0 : ℝ) 1) :
    HasPointwiseConvergentSubsequence values := by
  let profiles : ℕ → α → TruthValue :=
    fun n point ↦ ⟨values n point, hbounded n point⟩
  letI : MetrizableSpace (α → TruthValue) := inferInstance
  letI : SeqCompactSpace (α → TruthValue) :=
    compactSpace_iff_seqCompactSpace.mp inferInstance
  obtain ⟨profile, subsequence, hsubsequence, hconverges⟩ :=
    SeqCompactSpace.tendsto_subseq profiles
  refine ⟨subsequence, hsubsequence, ?_⟩
  intro point
  refine ⟨profile point, ?_⟩
  have hcoordinate : Tendsto
      (fun n ↦ profiles (subsequence n) point)
      atTop (𝓝 (profile point)) := by
    exact tendsto_pi_nhds.mp hconverges point
  exact continuous_subtype_val.continuousAt.tendsto.comp hcoordinate

/-- Hence the BFT pointwise dichotomy is already fully proved on countable
spaces; only the extension from a countable dense subset to every point of an
uncountable compact metrizable space remains genuinely deep. -/
theorem bftPointwiseDichotomy_of_countable
    (α : Type*) [TopologicalSpace α] [Countable α] :
    BFTPointwiseDichotomy α := by
  intro values _hcontinuous hbounded
  exact Or.inl (hasPointwiseConvergentSubsequence_of_countable hbounded)

end MultiFormula

end

end NormFormula.ContinuousLogic
