import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.NoetherianAffineProjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.External.TensorAmpleness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PowerEmbedding.GraphTwisting
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 乘积上的幂嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ProductPowerEmbedding

noncomputable section

/-! 对仿射诺特基底上任一对极化对象，由典范极化丛构造一个实际的外张量幂乘积嵌入。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
universe u

def polarizedProductPowerEmbedding
    {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    {g N : ℕ} {δ : Fin g → ℕ} (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) :
    Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (Graph.ExternalTensorBundle.externalTensorBundle A.graphBundle B.graphBundle)
      (A.abelian.scheme ⊗ B.abelian.scheme).hom := by
  have hL : (Graph.ExternalTensorBundle.externalTensorBundle A.graphBundle B.graphBundle).IsAmple :=
    Line.Bundles.LineBundle.IsAmple.externalTensor A.abelian.scheme.hom B.abelian.scheme.hom
      A.graphBundle_isAmple_of_noetherian_affine B.graphBundle_isAmple_of_noetherian_affine
  have : IsProper (A.abelian.scheme ⊗ B.abelian.scheme).hom :=
    inferInstanceAs (IsProper (Limits.pullback.fst A.abelian.scheme.hom B.abelian.scheme.hom ≫ A.abelian.scheme.hom))
  exact (hL.exists_powerProjectiveEmbedding (A.abelian.scheme ⊗ B.abelian.scheme).hom).some

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ProductPowerEmbedding
