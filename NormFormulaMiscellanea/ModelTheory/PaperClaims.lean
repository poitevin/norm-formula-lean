import NormFormula.ModelTheory.PaperClaims
import NormFormulaMiscellanea.ContinuousLogic.XTheoryIP
import NormFormulaMiscellanea.ContinuousLogic.YFinitePatternNIP
import NormFormulaMiscellanea.ModelTheory.YTheorem
import NormFormulaMiscellanea.ModelTheory.XYTheorem

/-!
# Earlier formulations of the example theorems
-/

namespace NormFormula.PaperClaims

noncomputable section

open NormFormula.ContinuousLogic

/-- Earlier normalized-language version of the conclusion about `X`:
stability is for the concrete norm formula on `X`, and theory IP is in the
minimal normalized bounded norm-addition language. -/
theorem x_stable_and_normalizedNormTheoryIP :
    NormFormula.IsStableOnBounded NormFormula.X.normTranslate ∧
      NormFormulaHasIPInCompleteTheory NormFormula.X.XSpace :=
  NormFormula.X.normFormula_stableInX_and_hasSemanticTheoryIP

/-- Assumption-free complete-theory NIP for `Y` on every positive ball,
together with instability of the concrete norm formula. -/
theorem y_unstable_and_ballTheoryNIP :
    (¬ NormFormula.IsStableOnBounded
      NormFormula.HalfGraph.Y.normPredicateTranslate) ∧
      ∀ (R : ℝ) (hR : 0 < R),
        MultiFormula.IsNIPInCompleteTheory
          (NormFormula.HalfGraph.Y.ContinuousLanguage.reductStructure R hR)
          NormFormula.HalfGraph.Y.ContinuousLanguage.normFormula := by
  exact ⟨NormFormula.HalfGraph.Y.normPredicateTranslate_not_isStableOnBounded,
    NormFormula.HalfGraph.Y.ContinuousLanguage.normFormula_isNIPInCompleteTheory⟩

/-- Earlier normalized-language version of the direct-sum corollary: instability
and NIP hold on every distinguished positive ball, while theory IP is in the
minimal normalized bounded norm-addition language. -/
theorem xy_unstable_ballNIP_and_normalizedNormTheoryIP :
    (¬ NormFormula.IsStableOnBounded NormFormula.XY.normTranslate) ∧
      NormFormulaIsNIPOnPositiveBalls NormFormula.XY.XYSpace ∧
      NormFormulaHasIPInCompleteTheory NormFormula.XY.XYSpace :=
  NormFormula.XY.normFormula_unstable_locallyNIP_and_theoryIP

/-- Public assembly of the formalized conclusions: the full-language model-theoretic
conclusions for `X` and `Y`, the concrete geometry (with the direct-sum
strengthening), and the constructed separable elementary extension `W`.
The same `XSpace` is used in all conjuncts involving `X`. -/
theorem main_theorem_zeroBased :
    XFullLanguageConclusion ∧
      YFullLanguageConclusion ∧
      ConcreteGeometricConclusions ∧
      SeparableHilbertianIPModelConclusion NormFormula.X.XSpace :=
  by
    refine ⟨x_stable_and_fullBanachBallTheoryIP, y_unstable_and_fullBanachBallTheoryNIP,
      concrete_geometric_conclusions, ?_⟩
    obtain ⟨M, _, ⟨e, he⟩, hM⟩ := exists_separable_hilbertian_ip_model
    have h : IsElementaryBanachEmbedding
        (e.comp NormFormula.X.xSpaceEquivPositive.toLinearIsometry) := by
      apply IsElementaryBanachEmbedding.comp
      · exact he
      · exact IsElementaryBanachEmbedding.of_linearIsometryEquiv NormFormula.X.xSpaceEquivPositive
    exact ⟨M, IsElementaryBanachEmbedding.sameCompleteTheory h, ⟨_, h⟩, hM⟩

end

end NormFormula.PaperClaims
