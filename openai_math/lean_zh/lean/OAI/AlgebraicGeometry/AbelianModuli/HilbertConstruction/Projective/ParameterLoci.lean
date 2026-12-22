import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ProjectivePresentations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 参数子集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

noncomputable section

/-!
射影表示可限制到闭参数子集上。这些子集中的拟紧开部分
在基底上有实际的拟射影表示。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}

def ProjectivePresentations.ProjectivePresentation.ofClosedImmersion (P : ProjectivePresentations.ProjectivePresentation X)
    (j : Y ⟶ X) [IsClosedImmersion j.left] : ProjectivePresentations.ProjectivePresentation Y where
  dimension := P.dimension
  embedding := j ≫ P.embedding
  closedImmersion := IsClosedImmersion.comp j.left P.embedding.left

def ProjectivePresentations.ProjectivePresentation.quasiProjectiveOpen (P : ProjectivePresentations.ProjectivePresentation X)
    (j : Y ⟶ X) [IsOpenImmersion j.left] [QuasiCompact j.left] :
    ProjectivePresentations.QuasiProjectivePresentation Y where
  locallyFiniteType := by
    have : IsProper X.hom := P.proper
    rw [← j.w]
    infer_instance
  quasiCompact := by
    have : IsProper X.hom := P.proper
    rw [← j.w]
    infer_instance
  compactification := X
  projective := P
  embedding := j
  openImmersion := inferInstance

def ProjectivePresentations.ProjectivePresentation.quasiProjective (P : ProjectivePresentations.ProjectivePresentation X) :
    ProjectivePresentations.QuasiProjectivePresentation X := by
  have : IsOpenImmersion (𝟙 X : X ⟶ X).left :=
    inferInstanceAs (IsOpenImmersion (𝟙 X.left))
  have : QuasiCompact (𝟙 X : X ⟶ X).left :=
    inferInstanceAs (QuasiCompact (𝟙 X.left))
  exact P.quasiProjectiveOpen (𝟙 X)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective
