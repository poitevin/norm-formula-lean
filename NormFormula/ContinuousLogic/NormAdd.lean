import NormFormula.ContinuousLogic.MultiPredicate
import Mathlib.Tactic.DeriveEncodable

/-!
# The normalized norm-addition predicate on positive balls
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open scoped Topology

/-- A positive closed norm ball, used as one bounded continuous-logic sort. -/
abbrev PositiveNormBall (E : Type*) [Norm E] (R : ℝ) :=
  NormFormula.ClosedNormBall E R

variable {E : Type*} [NormedAddCommGroup E]

/-- Normalized norm addition on the positive `R`-ball. -/
def normAddTruth (R : ℝ) (hR : 0 < R)
    (x y : PositiveNormBall E R) : TruthValue := by
  refine ⟨‖x.1 + y.1‖ / (2 * R), div_nonneg (norm_nonneg _) (by positivity), ?_⟩
  apply (div_le_one (by positivity : 0 < 2 * R)).2
  calc
    ‖x.1 + y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_add_le _ _
    _ ≤ R + R := add_le_add x.2 y.2
    _ = 2 * R := by ring

@[simp]
theorem normAddTruth_coe (R : ℝ) (hR : 0 < R)
    (x y : PositiveNormBall E R) :
    ((normAddTruth R hR x y : TruthValue) : ℝ) = ‖x.1 + y.1‖ / (2 * R) :=
  rfl

/-- Uniform continuity of normalized norm addition. -/
theorem normAddTruth_uniformContinuous (R : ℝ) (hR : 0 < R) :
    UniformContinuous fun p : PositiveNormBall E R × PositiveNormBall E R ↦
      normAddTruth R hR p.1 p.2 := by
  have hfst : UniformContinuous
      (fun p : PositiveNormBall E R × PositiveNormBall E R ↦ (p.1.1 : E)) :=
    uniformContinuous_subtype_val.comp uniformContinuous_fst
  have hsnd : UniformContinuous
      (fun p : PositiveNormBall E R × PositiveNormBall E R ↦ (p.2.1 : E)) :=
    uniformContinuous_subtype_val.comp uniformContinuous_snd
  have hnorm : UniformContinuous
      (fun p : PositiveNormBall E R × PositiveNormBall E R ↦
        ‖(p.1.1 : E) + (p.2.1 : E)‖) :=
    uniformContinuous_norm.comp (hfst.add hsnd)
  exact (hnorm.div_const' (2 * R)).subtype_mk _

/-- The one-symbol language used for normalized norm addition on arbitrary
positive norm balls. -/
inductive NormAddSymbol
  | norm
  deriving DecidableEq, Encodable

/-- The one-symbol structure on a positive norm ball used for local type
spaces and direct sums. -/
def normAddMultiStructure (R : ℝ) (hR : 0 < R) :
    MultiStructure NormAddSymbol where
  Row := PositiveNormBall E R
  Parameter := PositiveNormBall E R
  rowNonempty := ⟨⟨0, by simpa using hR.le⟩⟩
  parameterNonempty := ⟨⟨0, by simpa using hR.le⟩⟩
  predicate
    | .norm => normAddTruth R hR
  predicate_uniformContinuous := by
    intro symbol
    cases symbol
    exact normAddTruth_uniformContinuous R hR

/-- The atomic norm formula in the generic one-symbol many-predicate
language. -/
def normAddMultiFormula : MultiFormula NormAddSymbol 1 1 :=
  .predicate .norm 0 0

@[simp]
theorem normAddMultiFormula_value (R : ℝ) (hR : 0 < R)
    (x y : PositiveNormBall E R) :
    normAddMultiFormula.binaryValue
        (normAddMultiStructure (E := E) R hR) x y =
      ‖x.1 + y.1‖ / (2 * R) :=
  rfl

end

end NormFormula.ContinuousLogic
