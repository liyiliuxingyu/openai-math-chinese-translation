import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationSectionData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 替换数据中的嵌入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 沿已证明的等式替换一个表示中的嵌入。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {X : Over S} {P : Projective.ProjectivePresentations.ProjectivePresentation X} {L : Line.Bundles.LineBundle X.left}
def Projective.ProjectivePresentations.ProjectivePresentation.SectionData.withEmbedding (D : P.SectionData L)
    (j : X ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S P.dimension) (hj : IsClosedImmersion j.left)
    (he : P.embedding = j) :
    (⟨P.dimension, j, hj⟩ : Projective.ProjectivePresentations.ProjectivePresentation X).SectionData L where
  sections := D.sections
  covers := D.covers
  embedding_eq := he.symm.trans D.embedding_eq

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
