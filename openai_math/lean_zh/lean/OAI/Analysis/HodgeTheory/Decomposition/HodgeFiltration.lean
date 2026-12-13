import OAI.Analysis.HodgeTheory.Decomposition.Definitions
import OAI.Analysis.HodgeTheory.Decomposition.Constructions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Hodge 滤过 -/

namespace OAI.Analysis.HodgeTheory.Decomposition.HodgeFiltration

noncomputable section

/-! HodgeDecomposition 的命题陈述，其证明由已完成的形式化给出。 -/

/-- HodgeDecomposition 涵盖 Hodge 分解、共轭与 de Rham 滤过。 -/
theorem hodge_decomposition_and_filtration
    (X : AlgebraicGeometry.Foundations.Scheme.SmoothProjective.SmoothProjectivePresentation) (n : ℕ) :
    DirectSum.IsInternal (Definitions.hodgePiece X n) ∧
    (∃ c : X.complexCohomology n →ₛₗ[starRingEnd ℂ]
        X.complexCohomology n,
      Function.Involutive c ∧
      (∀ ω : X.componentClosedForms n,
        c (X.closedFormBettiClass n ω) =
          X.closedFormBettiClass n (Definitions.conjugateClosed X n ω)) ∧
      (∀ (i : Definitions.Bidegree n) (x : X.complexCohomology n),
        x ∈ Definitions.hodgePiece X n i ↔
          c x ∈ Definitions.hodgePiece X n (Definitions.swapBidegree i))) ∧
    (∀ p : ℤ,
      Definitions.deRhamFiltrationBetti X n p =
        ⨆ (i : Definitions.Bidegree n) (_ : p ≤ (i.val.1 : ℤ)),
          Definitions.hodgePiece X n i) := by
  exact Constructions.hodge_decomposition_and_filtration X n

end

end OAI.Analysis.HodgeTheory.Decomposition.HodgeFiltration
