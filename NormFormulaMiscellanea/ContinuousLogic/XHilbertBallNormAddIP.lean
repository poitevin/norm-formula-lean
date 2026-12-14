import NormFormula.ContinuousLogic.XHilbertBallNormAddIP
import NormFormulaMiscellanea.ContinuousLogic.XHilbertBallReductGeometry

/-!
# Intermediate versions of the separable model with radius-four witnesses
-/

namespace NormFormula.X.BallLanguage

noncomputable section

open NormFormula.ContinuousLogic
open Set TopologicalSpace

universe u

/-- The fixed normalized norm-addition patterns admit a same-complete-theory
expanded ball model whose every rational-radius sort is separable and which
retains an infinite witness at the exact gap `√3/8 < √6/8`. -/
theorem exists_sortwiseSeparable_normAddIPModel :
    ∃ N : BallStructure.{0, 0} PredicateSymbol predicateRadius,
      BallSameCompleteTheory expansionStructure N ∧
      (∀ radius : ℚ≥0,
        IsSeparable (Set.univ : Set (N.Ball radius))) ∧
      normAddBallFormula.HasInfiniteIPWitness N
        (Real.sqrt 3 / 8) (Real.sqrt 6 / 8) := by
  obtain ⟨A, _, hseparable, hIP⟩ := exists_sortwiseSeparable_normAddIPModel_with_copy
  exact ⟨A.model, A.sameCompleteTheory, hseparable, hIP⟩

/-- The sortwise-separable same-theory witness has a separable complete
one-sorted rational module reconstruction.  This packages the first direct
bridge from continuous downward Löwenheim--Skolem to the ordinary completed
directed union. -/
theorem exists_separableCompletedDirectedPoint_normAddIPModel :
    ∃ A : XBallTheoryModel.{0},
      (∀ radius : ℚ≥0,
        IsSeparable (Set.univ : Set (A.model.Ball radius))) ∧
      normAddBallFormula.HasInfiniteIPWitness A.model
        (Real.sqrt 3 / 8) (Real.sqrt 6 / 8) ∧
      SeparableSpace A.CompletedDirectedPoint := by
  obtain ⟨N, hTheory, hseparable, hIP⟩ :=
    exists_sortwiseSeparable_normAddIPModel
  let A : XBallTheoryModel.{0} := ⟨N, hTheory⟩
  refine ⟨A, hseparable, hIP, ?_⟩
  exact A.completedDirectedPoint_separableSpace hseparable

/-- Consequently there is a separable complete reconstructed rational module
with a fixed-ball infinite distance-addition witness at the paper's original
unnormalized gap `√3 < √6`. -/
theorem exists_separableCompleted_normAddDistanceIPModel :
    ∃ A : XBallTheoryModel.{0},
      (∀ radius : ℚ≥0,
        IsSeparable (Set.univ : Set (A.model.Ball radius))) ∧
      SeparableSpace A.CompletedDirectedPoint ∧
      A.HasCompletedDistanceAddWitness 4 (Real.sqrt 3) (Real.sqrt 6) := by
  obtain ⟨A, hseparable, hIP, hcompletedSeparable⟩ :=
    exists_separableCompletedDirectedPoint_normAddIPModel
  have hwitness := normAddBallFormula_hasCompletedDistanceAddWitness A hIP
  refine ⟨A, hseparable, hcompletedSeparable, ?_⟩
  convert hwitness using 1 <;> norm_num [rationalBallMetricBound] <;> ring

/-- The same model therefore carries the paper's literal fixed-ball
norm-addition witness at `√3 < √6`. -/
theorem exists_separableCompleted_normAddIPModel :
    ∃ A : XBallTheoryModel.{0},
      (∀ radius : ℚ≥0,
        IsSeparable (Set.univ : Set (A.model.Ball radius))) ∧
      SeparableSpace A.CompletedDirectedPoint ∧
      A.HasCompletedNormAddWitness 4 (Real.sqrt 3) (Real.sqrt 6) := by
  obtain ⟨A, hseparable, hcompletedSeparable, hwitness⟩ :=
    exists_separableCompleted_normAddDistanceIPModel
  exact ⟨A, hseparable, hcompletedSeparable,
    (A.hasCompletedDistanceAddWitness_iff_norm 4
      (Real.sqrt 3) (Real.sqrt 6)).mp hwitness⟩

/-- There is an unconditional separable real Banach reconstruction carrying
the paper's fixed-ball norm-addition IP witness.  The real `NormedSpace`
structure and completeness are canonical instances on
`A.CompletedDirectedPoint`. -/
theorem exists_separableRealBanach_normAddIPModel :
    ∃ A : XBallTheoryModel.{0},
      (∀ radius : ℚ≥0,
        IsSeparable (Set.univ : Set (A.model.Ball radius))) ∧
      SeparableSpace A.CompletedDirectedPoint ∧
      A.HasCompletedNormAddWitness 4 (Real.sqrt 3) (Real.sqrt 6) :=
  exists_separableCompleted_normAddIPModel

end

end NormFormula.X.BallLanguage
