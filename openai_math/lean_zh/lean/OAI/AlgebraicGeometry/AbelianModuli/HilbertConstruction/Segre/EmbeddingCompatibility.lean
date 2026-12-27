import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.GraphIsomorphismTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.Products
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 嵌入的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Segre.EmbeddingCompatibility

noncomputable section

/-! 各因子的相容嵌入给出相容的内在 Segre 乘积
嵌入。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{u}} {X X' Y Y' : Over S} {n m : ℕ}

theorem projectiveProductEmbedding_compatible
    (a : X ⟶ X') (b : Y ⟶ Y')
    (i : X ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) (j : Y ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S m)
    (i' : X' ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n) (j' : Y' ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S m)
    (hi : a ≫ i' = i) (hj : b ≫ j' = j) :
    (a ⊗ₘ b) ≫ ((i' ⊗ₘ j') ≫ (Projective.Products.projectiveSpaceProductPresentation S n m).embedding) =
      (i ⊗ₘ j) ≫ (Projective.Products.projectiveSpaceProductPresentation S n m).embedding := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, hi, hj]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Segre.EmbeddingCompatibility
