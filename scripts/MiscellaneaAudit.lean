import NormFormulaMiscellanea
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
The optional umbrella should expose both libraries under the original
declaration names. Check all the optional declarations in one traversal.
-/

-- The direct definition used in the paper gives exactly the old image of sign profiles.
namespace NormFormula.HalfGraph
open scoped Classical

example {ρ : Type*} [Fintype ρ] {ℓ : ℕ}
    (forms : ρ → Finset (AffineForm ℓ)) (threshold : ρ → ℝ) :
    realizableRowThresholdTraces forms threshold =
      (realizableAffineSignPatterns (rowThresholdArrangement forms threshold)).image
        (rowThresholdTraceOfProfile forms) := by
  ext trace
  rw [mem_realizableRowThresholdTraces, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (mem_realizableAffineSignPatterns _ _).mpr ⟨t, rfl⟩,
      (rowThresholdTrace_eq_traceOfProfile forms threshold t).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := (mem_realizableAffineSignPatterns _ _).mp hs
    exact ⟨t, rowThresholdTrace_eq_traceOfProfile forms threshold t⟩

end NormFormula.HalfGraph

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let samples := #[
    ``NormFormula.X.iterated_norm_limits_eq,
    ``NormFormula.HalfGraph.exists_polynomial_sparse_q_trace_cover,
    ``NormFormula.euclideanConnective_isBoundedLocalNIP,
    ``NormFormula.HalfGraph.Y.normPredicateTranslate_isBoundedLocalNIP_of_connectiveClosure,
    ``NormFormula.X.exists_separableNormAddIPModel,
    ``NormFormula.X.ContinuousLanguage.parallelogram_and_midpoint_of_sameCompleteTheory,
    ``NormFormula.X.HilbertianSeparableIPModelPresentation.extractedModel_has_all_conclusions]
  let mut state : Lean.CollectAxioms.State := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`NormFormulaMiscellanea).isPrefixOf mod then
      for decl in data.constants do
        state := (((Lean.CollectAxioms.collect decl.name).run env).run state).2
        count := count + 1
  for name in samples do
    let some idx := env.getModuleIdxFor? name
      | throwError "Missing declaration {name}"
    unless (`NormFormulaMiscellanea).isPrefixOf env.header.moduleNames[idx.toNat]! do
      throwError "{name} should be in the optional library"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do
      throwError "Unexpected axiom in the optional library: {name}"
  logInfo m!"Kernel audit passed for {count} optional declarations."
