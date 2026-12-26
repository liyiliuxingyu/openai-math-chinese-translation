import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拟射影表示的基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的拟射影表示在任意概形基变换下都保持成立。射影紧化和相应的开嵌入均作拉回。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

def Projective.ProjectivePresentations.QuasiProjectivePresentation.baseChange
    {S T : Scheme.{u}} {X : Over S} (P : Projective.ProjectivePresentations.QuasiProjectivePresentation X) (f : T ⟶ S) :
    Projective.ProjectivePresentations.QuasiProjectivePresentation ((Over.pullback f).obj X) := by
  have : LocallyOfFiniteType X.hom := P.locallyFiniteType
  have : QuasiCompact X.hom := P.quasiCompact
  exact
    { locallyFiniteType := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
      quasiCompact := inferInstanceAs (QuasiCompact (pullback.snd X.hom f))
      compactification := (Over.pullback f).obj P.compactification
      projective := P.projective.baseChange f
      embedding := (Over.pullback f).map P.embedding
      openImmersion := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
        (Projective.PresentationBaseChange.overPullback_map_isPullback P.embedding f) P.openImmersion }

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
