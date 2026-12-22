import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PowerEmbedding.BaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Graph.EmbeddingUniversalSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 任意基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际给定的幂嵌入经基变换后仍保留其次数、
维数和射影表示。泛完备性在每个仿射测试概形上都给出
一组完整的基，无须对该概形施加诺特条件。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u
variable {S T : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (E : Power.ProjectiveEmbeddings.PowerProjectiveEmbedding A.graphBundle A.abelian.scheme.hom) (f : T ⟶ S)

def PolarizationData.PolarizedAbelianWithFullLevel.graphPowerEmbeddingBaseChange :
    Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (A.pullback f).graphBundle (A.pullback f).abelian.scheme.hom :=
  E.baseChangeWithLineIso f (A.pullback f).graphBundle (A.graphBundle_baseChangeIso f)

def PolarizationData.PolarizedAbelianWithFullLevel.completeGraphPowerEmbeddingBaseChange [IsAffine S] [IsNoetherianRing Γ(S, ⊤)] [IsAffine T]
    (hN : 3 ≤ N) (hunit : IsUnit (N : Γ(S, ⊤))) (D : E.CompleteSectionData) :
    (A.graphPowerEmbeddingBaseChange E f).CompleteSectionData :=
  E.completeBaseChangeData f (A.pullback f).graphBundle (A.graphBundle_baseChangeIso f)
    (A.completeGraphEmbedding_universalSections hN hunit E D)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
