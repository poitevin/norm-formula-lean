import NormFormula.ContinuousLogic.CountableSyntax

/-!
# Countable rational syntax for two-sorted structures
-/

namespace NormFormula.ContinuousLogic

noncomputable section

open scoped Topology

universe w

/-- Raw countable formula codes. Natural variable indices are checked by the
separate `WellFormed` predicate below. Direct recursive binary gates keep this
datatype explicitly encodable. -/
inductive RationalFormula (Symbol : Type w) where
  | predicate : Symbol → ℕ → ℕ → RationalFormula Symbol
  | constant : ℚ → RationalFormula Symbol
  | affine₂ : ℚ → ℚ → ℚ → RationalFormula Symbol →
      RationalFormula Symbol → RationalFormula Symbol
  | min : RationalFormula Symbol → RationalFormula Symbol →
      RationalFormula Symbol
  | max : RationalFormula Symbol → RationalFormula Symbol →
      RationalFormula Symbol
  | iSupRow : RationalFormula Symbol → RationalFormula Symbol
  | iInfRow : RationalFormula Symbol → RationalFormula Symbol
  | iSupParameter : RationalFormula Symbol → RationalFormula Symbol
  | iInfParameter : RationalFormula Symbol → RationalFormula Symbol
  deriving Encodable

namespace RationalFormula

/-- A raw rational formula is well formed for the indicated numbers of free
row and parameter variables. -/
def WellFormed {Symbol : Type w} :
    ℕ → ℕ → RationalFormula Symbol → Prop
  | rowVars, parameterVars, .predicate _ row parameter =>
      row < rowVars ∧ parameter < parameterVars
  | _, _, .constant _ => True
  | rowVars, parameterVars, .affine₂ _ _ _ first second =>
      first.WellFormed rowVars parameterVars ∧
        second.WellFormed rowVars parameterVars
  | rowVars, parameterVars, .min first second =>
      first.WellFormed rowVars parameterVars ∧
        second.WellFormed rowVars parameterVars
  | rowVars, parameterVars, .max first second =>
      first.WellFormed rowVars parameterVars ∧
        second.WellFormed rowVars parameterVars
  | rowVars, parameterVars, .iSupRow formula =>
      formula.WellFormed (rowVars + 1) parameterVars
  | rowVars, parameterVars, .iInfRow formula =>
      formula.WellFormed (rowVars + 1) parameterVars
  | rowVars, parameterVars, .iSupParameter formula =>
      formula.WellFormed rowVars (parameterVars + 1)
  | rowVars, parameterVars, .iInfParameter formula =>
      formula.WellFormed rowVars (parameterVars + 1)

/-- Translate a well-formed rational code into the unrestricted continuous
formula syntax. -/
def toMultiFormula {Symbol : Type w} :
    ∀ (formula : RationalFormula Symbol) (rowVars parameterVars : ℕ),
      formula.WellFormed rowVars parameterVars →
        MultiFormula Symbol rowVars parameterVars
  | .predicate symbol row parameter, _, _, h =>
      .predicate symbol ⟨row, h.1⟩ ⟨parameter, h.2⟩
  | .constant value, _, _, _ =>
      .constant (clampTruthValue value)
  | .affine₂ bias firstCoefficient secondCoefficient left right,
      rowVars, parameterVars, h =>
      .connective
        (rationalClippedAffine₂ bias firstCoefficient secondCoefficient)
        (Fin.cases
          (left.toMultiFormula rowVars parameterVars h.1)
          (Fin.cases
            (right.toMultiFormula rowVars parameterVars h.2)
            Fin.elim0))
  | .min left right, rowVars, parameterVars, h =>
      .connective rationalMinConnective
        (Fin.cases
          (left.toMultiFormula rowVars parameterVars h.1)
          (Fin.cases
            (right.toMultiFormula rowVars parameterVars h.2)
            Fin.elim0))
  | .max left right, rowVars, parameterVars, h =>
      .connective rationalMaxConnective
        (Fin.cases
          (left.toMultiFormula rowVars parameterVars h.1)
          (Fin.cases
            (right.toMultiFormula rowVars parameterVars h.2)
            Fin.elim0))
  | .iSupRow formula, rowVars, parameterVars, h =>
      .iSupRow (formula.toMultiFormula (rowVars + 1) parameterVars h)
  | .iInfRow formula, rowVars, parameterVars, h =>
      .iInfRow (formula.toMultiFormula (rowVars + 1) parameterVars h)
  | .iSupParameter formula, rowVars, parameterVars, h =>
      .iSupParameter
        (formula.toMultiFormula rowVars (parameterVars + 1) h)
  | .iInfParameter formula, rowVars, parameterVars, h =>
      .iInfParameter
        (formula.toMultiFormula rowVars (parameterVars + 1) h)

end RationalFormula

/-- Well-formed rational formula codes with fixed free-variable counts. -/
def CountableFormula (Symbol : Type w) (rowVars parameterVars : ℕ) :=
  {formula : RationalFormula Symbol //
    formula.WellFormed rowVars parameterVars}

noncomputable instance {Symbol : Type w} [Encodable Symbol]
    (rowVars parameterVars : ℕ) :
    Countable (CountableFormula Symbol rowVars parameterVars) :=
  Function.Injective.countable Subtype.val_injective

namespace CountableFormula

/-- Embed the countable rational fragment into `MultiFormula`. -/
def toMultiFormula {Symbol : Type w} {rowVars parameterVars : ℕ}
    (formula : CountableFormula Symbol rowVars parameterVars) :
    MultiFormula Symbol rowVars parameterVars :=
  formula.1.toMultiFormula rowVars parameterVars formula.2

/-- The image of the rational fragment is a countable family of unrestricted
formulae. -/
theorem range_toMultiFormula_countable
    {Symbol : Type w} [Encodable Symbol]
    (rowVars parameterVars : ℕ) :
    (Set.range (toMultiFormula :
      CountableFormula Symbol rowVars parameterVars →
        MultiFormula Symbol rowVars parameterVars)).Countable :=
  Set.countable_range _

/-- The atomic formula for a chosen predicate symbol belongs to the
countable fragment. -/
def atomic {Symbol : Type w} (symbol : Symbol) :
    CountableFormula Symbol 1 1 :=
  ⟨.predicate symbol 0 0, by simp [RationalFormula.WellFormed]⟩

@[simp]
theorem atomic_toMultiFormula {Symbol : Type w} (symbol : Symbol) :
    (atomic symbol).toMultiFormula =
      (MultiFormula.predicate symbol 0 0 : MultiFormula Symbol 1 1) :=
  by
    simp [atomic, toMultiFormula, RationalFormula.toMultiFormula]

end CountableFormula

end

end NormFormula.ContinuousLogic
