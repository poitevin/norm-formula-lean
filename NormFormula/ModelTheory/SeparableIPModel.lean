import Mathlib.Topology.Sequences
import NormFormula.ModelTheory.LocalNIP

/-!
# Bounded infinite IP witnesses
-/

namespace NormFormula

/-- A single bounded row sequence realizes every finite low/high pattern.
This is the paper's notion of IP on one distinguished model. -/
def HasBoundedInfiniteIPWitness
    {X Y : Type*} [Norm X] [Norm Y]
    (value : X → Y → ℝ) (R_x R_y low high : ℝ) : Prop :=
  ∃ rows : ℕ → X,
    (∀ i, ‖rows i‖ ≤ R_x) ∧
      ∀ E F : Finset ℕ, Disjoint E F →
        ∃ b : Y, ‖b‖ ≤ R_y ∧
          (∀ i ∈ E, value (rows i) b ≤ low) ∧
          (∀ i ∈ F, high ≤ value (rows i) b)

end NormFormula
