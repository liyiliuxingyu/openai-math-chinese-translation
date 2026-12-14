import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.BundleGraphPolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.External.TensorAmpleness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 外平方的嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.ExternalSquareEmbedding

noncomputable section

/-! 在仿射基上的固有概形上，为丰沛丛的外平方构造幂嵌入。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

variable {S : Scheme.{u}} [IsAffine S] {A : Over S} [IsProper A.hom]

def ampleExternalSquarePowerEmbedding (L : Line.Bundles.LineBundle A.left) (hL : L.IsAmple) :
    Power.ProjectiveEmbeddings.PowerProjectiveEmbedding (Graph.ExternalTensorBundle.externalTensorBundle L L) (A ⊗ A).hom := by
  have hT : (Graph.ExternalTensorBundle.externalTensorBundle L L).IsAmple :=
    Line.Bundles.LineBundle.IsAmple.externalTensor A.hom A.hom hL hL
  have : IsProper (A ⊗ A).hom :=
    inferInstanceAs (IsProper (Limits.pullback.fst A.hom A.hom ≫ A.hom))
  exact (hT.exists_powerProjectiveEmbedding (A ⊗ A).hom).some

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.ExternalSquareEmbedding
