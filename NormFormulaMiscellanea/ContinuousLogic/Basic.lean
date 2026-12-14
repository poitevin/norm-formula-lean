import NormFormula.ContinuousLogic.Basic
import NormFormulaMiscellanea.ModelTheory.ContinuousIP

/-!
# A compactness interface for one-predicate structures
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open scoped Topology

universe u v u' v'

/-- One infinite low/high independence witness for a formula in a bounded
structure. -/
def HasInfiniteIPWitness
    (M : Structure.{u, v}) (φ : Formula 1 1) (low high : ℝ) : Prop :=
  ∃ rows : ℕ → M.Row,
    ∀ E F : Finset ℕ, Disjoint E F →
      ∃ b : M.Parameter,
        (∀ i ∈ E, φ.binaryValue M (rows i) b ≤ low) ∧
        (∀ i ∈ F, high ≤ φ.binaryValue M (rows i) b)

/-- Semantic IP in the complete theory: the formula has an infinite IP
witness in some structure agreeing on the value of every sentence. -/
def HasIPInCompleteTheory (M : Structure.{u, v})
    (φ : Formula 1 1) : Prop :=
  ∃ N : Structure.{u, v}, SameCompleteTheory M N ∧
    ∃ low high : ℝ, low < high ∧ HasInfiniteIPWitness N φ low high

/-- Fixed-gap finite patterns inside a bounded structure.  No external norm
bounds are needed because the two carriers are already the chosen sorts. -/
def HasFiniteIPPatternsInEveryDimension
    (M : Structure.{u, v}) (φ : Formula 1 1) (low high : ℝ) : Prop :=
  ∀ n : ℕ, ∃ rows : Fin n → M.Row,
    IsIPPattern (fun i y ↦ φ.binaryValue M (rows i) y) low high

/-- The exact compactness theorem required by this bounded fragment. This is
a named proposition, not a Lean axiom; its atomic specialization is proved by
the metric ultrapower in `ContinuousLogic.Compactness`. -/
def FinitePatternCompactness (M : Structure.{u, v}) : Prop :=
  ∀ (φ : Formula 1 1) (low high : ℝ), low < high →
    HasFiniteIPPatternsInEveryDimension M φ low high →
    HasIPInCompleteTheory M φ

/-- The atomic-only compactness principle needed by the norm-formula
application.  Keeping this smaller proposition separate makes the first
vertical slice no stronger than the paper requires. -/
def AtomicFinitePatternCompactness (M : Structure.{u, v}) : Prop :=
  ∀ (low high : ℝ), low < high →
    HasFiniteIPPatternsInEveryDimension M Formula.atomic low high →
    HasIPInCompleteTheory M Formula.atomic

theorem FinitePatternCompactness.atomic {M : Structure.{u, v}}
    (hcompact : FinitePatternCompactness M) :
    AtomicFinitePatternCompactness M :=
  hcompact Formula.atomic

/-- Once continuous compactness is supplied for a bounded structure, its
actual formula syntax and semantic theory-level IP instantiate the older
syntax-free interface. -/
def Structure.toCompleteTheoryIPSemantics
    (M : Structure.{u, v}) [Norm M.Row] [Norm M.Parameter]
    (hcompact : FinitePatternCompactness M) :
    NormFormula.CompleteTheoryIPSemantics M.Row M.Parameter where
  Formula := Formula 1 1
  formulaValue := fun φ ↦ φ.binaryValue M
  IsIPInTheory := HasIPInCompleteTheory M
  finitePatternsToTheoryIP := by
    intro φ R_x R_y low high hgap hpatterns
    apply hcompact φ low high hgap
    intro n
    obtain ⟨rows, _, hip⟩ := hpatterns n
    refine ⟨rows, ?_⟩
    intro subset
    obtain ⟨parameter, hin, hout⟩ := hip subset
    exact ⟨parameter.1, hin, hout⟩

end

end NormFormula.ContinuousLogic
