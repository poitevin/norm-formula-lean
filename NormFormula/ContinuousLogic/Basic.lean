import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Order.CompleteLatticeIntervals
import NormFormula.ModelTheory.LocalNIP

/-!
# A bounded continuous-logic fragment

The language has two sorts, a binary predicate with values in the unit
interval, continuous connectives and quantifiers over either sort.
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open scoped Topology

universe u v u' v'

/-- The truth-value interval for the bounded fragment. -/
abbrev TruthValue := Set.Icc (0 : ℝ) 1

/-- The least bounded truth value. -/
def zeroTruthValue : TruthValue := ⟨0, by constructor <;> norm_num⟩

@[simp]
theorem zeroTruthValue_coe : (zeroTruthValue : ℝ) = 0 :=
  rfl

/-- A finitary continuous connective on bounded truth values. -/
structure Connective (arity : ℕ) where
  toFun : (Fin arity → TruthValue) → TruthValue
  continuous_toFun : Continuous toFun

instance {arity : ℕ} : CoeFun (Connective arity)
    (fun _ ↦ (Fin arity → TruthValue) → TruthValue) :=
  ⟨Connective.toFun⟩

/-- Formulae in the two-sorted language.  `rowVars` and `parameterVars` count
the free variables of the two sorts.  A newly quantified variable is placed
at index zero. -/
inductive Formula : ℕ → ℕ → Type
  | predicate {rowVars parameterVars : ℕ} :
      Fin rowVars → Fin parameterVars → Formula rowVars parameterVars
  | constant {rowVars parameterVars : ℕ} :
      TruthValue → Formula rowVars parameterVars
  | connective {rowVars parameterVars arity : ℕ} :
      Connective arity →
      (Fin arity → Formula rowVars parameterVars) →
      Formula rowVars parameterVars
  | iSupRow {rowVars parameterVars : ℕ} :
      Formula (rowVars + 1) parameterVars → Formula rowVars parameterVars
  | iInfRow {rowVars parameterVars : ℕ} :
      Formula (rowVars + 1) parameterVars → Formula rowVars parameterVars
  | iSupParameter {rowVars parameterVars : ℕ} :
      Formula rowVars (parameterVars + 1) → Formula rowVars parameterVars
  | iInfParameter {rowVars parameterVars : ℕ} :
      Formula rowVars (parameterVars + 1) → Formula rowVars parameterVars

/-- A bounded two-sorted structure for the language's distinguished binary
predicate.  Uniform continuity is part of the structure, as in continuous
logic. -/
structure Structure where
  Row : Type u
  Parameter : Type v
  [rowPseudoMetricSpace : PseudoMetricSpace Row]
  [parameterPseudoMetricSpace : PseudoMetricSpace Parameter]
  [rowNonempty : Nonempty Row]
  [parameterNonempty : Nonempty Parameter]
  predicate : Row → Parameter → TruthValue
  predicate_uniformContinuous :
    UniformContinuous fun p : Row × Parameter ↦ predicate p.1 p.2

namespace Formula

/-- Semantic evaluation of a formula in a bounded structure. -/
def realize {rowVars parameterVars : ℕ}
    (φ : Formula rowVars parameterVars) (M : Structure)
    (rows : Fin rowVars → M.Row)
    (parameters : Fin parameterVars → M.Parameter) : TruthValue :=
  match φ with
  | .predicate i j => M.predicate (rows i) (parameters j)
  | .constant c => c
  | .connective F formulas =>
      F fun i ↦ realize (formulas i) M rows parameters
  | .iSupRow formula =>
      ⨆ x : M.Row, realize formula M (Fin.cons x rows) parameters
  | .iInfRow formula =>
      ⨅ x : M.Row, realize formula M (Fin.cons x rows) parameters
  | .iSupParameter formula =>
      ⨆ y : M.Parameter, realize formula M rows (Fin.cons y parameters)
  | .iInfParameter formula =>
      ⨅ y : M.Parameter, realize formula M rows (Fin.cons y parameters)

/-- The real-valued interpretation of a formula with one free variable of
each sort. -/
def binaryValue (φ : Formula 1 1) (M : Structure) : M.Row → M.Parameter → ℝ :=
  fun x y ↦ (φ.realize M (fun _ ↦ x) (fun _ ↦ y) : ℝ)

/-- The atomic binary predicate as a formula with one variable of each sort. -/
def atomic : Formula 1 1 := .predicate 0 0

@[simp]
theorem atomic_binaryValue (M : Structure) :
    atomic.binaryValue M = fun x y ↦ (M.predicate x y : ℝ) := by
  rfl

end Formula

/-- A sentence has no free variables. -/
abbrev Sentence := Formula 0 0

namespace Sentence

/-- The truth value of a sentence in a structure. -/
def value (φ : Sentence) (M : Structure) : TruthValue :=
  φ.realize M Fin.elim0 Fin.elim0

end Sentence

/-- Two structures have the same complete theory when every sentence in the
fragment has the same truth value in both. -/
def SameCompleteTheory (M : Structure.{u, v}) (N : Structure.{u', v'}) : Prop :=
  ∀ φ : Sentence, φ.value M = φ.value N

namespace SameCompleteTheory

theorem refl (M : Structure) : SameCompleteTheory M M := by
  intro φ
  rfl

theorem symm {M N : Structure} (h : SameCompleteTheory M N) :
    SameCompleteTheory N M := by
  intro φ
  exact (h φ).symm

theorem trans {M N P : Structure}
    (hMN : SameCompleteTheory M N) (hNP : SameCompleteTheory N P) :
    SameCompleteTheory M P := by
  intro φ
  exact (hMN φ).trans (hNP φ)

end SameCompleteTheory

end

end NormFormula.ContinuousLogic
