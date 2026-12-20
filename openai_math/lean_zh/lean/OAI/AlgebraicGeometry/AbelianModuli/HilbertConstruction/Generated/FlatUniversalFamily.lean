import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Truncated.GeneratedFamily
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平坦泛族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.FlatUniversalFamily

noncomputable section

/-! 在生成参数轨迹上实际构造一个平坦且有限表示的闭泛族。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (S : Scheme.{u}) (n B : ℕ) (r : ℕ → ℕ) (N : ℕ)
variable (hB : Truncated.FinitePersistence.truncatedFlatnessBound n N ≤ B)

def generatedFlatUniversalFamily :
    Closed.Families.FlatClosedFamily (Projective.ProjectivePresentations.projectiveSpaceOver (Truncated.GeneratedParameters.truncatedGeneratedParameters S n B r N).left n) := by
  let F := Truncated.GeneratedFamily.truncatedGeneratedFamily S n B r N
  let j : F ⟶ Projective.ProjectivePresentations.projectiveSpaceOver (Truncated.GeneratedParameters.truncatedGeneratedParameters S n B r N).left n :=
    (Truncated.GeneratedFamily.truncatedGeneratedProjectivePresentation S n B r N).embedding
  have : Flat F.hom := Truncated.GeneratedFamily.truncatedGeneratedFamily_flat hB
  have : LocallyOfFinitePresentation F.hom := Truncated.GeneratedFamily.truncatedGeneratedFamily_locallyFinitePresentation S n B r N
  have : IsClosedImmersion j.left :=
    (Truncated.GeneratedFamily.truncatedGeneratedProjectivePresentation S n B r N).closedImmersion
  exact Closed.Families.FlatClosedFamily.ofEmbedding j

def generatedFlatUniversalFamilyIso :
    Truncated.GeneratedFamily.truncatedGeneratedFamily S n B r N ≅ (generatedFlatUniversalFamily S n B r N hB).scheme := by
  let F := Truncated.GeneratedFamily.truncatedGeneratedFamily S n B r N
  let j : F ⟶ Projective.ProjectivePresentations.projectiveSpaceOver (Truncated.GeneratedParameters.truncatedGeneratedParameters S n B r N).left n :=
    (Truncated.GeneratedFamily.truncatedGeneratedProjectivePresentation S n B r N).embedding
  have : Flat F.hom := Truncated.GeneratedFamily.truncatedGeneratedFamily_flat hB
  have : LocallyOfFinitePresentation F.hom := Truncated.GeneratedFamily.truncatedGeneratedFamily_locallyFinitePresentation S n B r N
  have : IsClosedImmersion j.left :=
    (Truncated.GeneratedFamily.truncatedGeneratedProjectivePresentation S n B r N).closedImmersion
  exact Closed.Families.FlatClosedFamily.ofEmbeddingIso j

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Generated.FlatUniversalFamily
