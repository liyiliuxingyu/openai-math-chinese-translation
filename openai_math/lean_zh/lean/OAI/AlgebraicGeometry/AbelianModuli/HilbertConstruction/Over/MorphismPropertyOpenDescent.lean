import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射性质的开下降 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.MorphismPropertyOpenDescent

noncomputable section

/-! 对于基概形上方的概形之间的态射，若某性质在靶上是局部的，
则可在沿基底开覆盖得到的原生拉回上检验此性质。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

variable {S : Scheme.{u}} {X Y : Over S}

theorem overMorphism_property_of_openCover
    (f : X ⟶ Y) (U : S.OpenCover.{u})
    (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
    (hQ : ∀ i, Q ((Over.pullback (U.f i)).map f).left) : Q f.left := by
  apply IsZariskiLocalAtTarget.of_openCover (U.pullback₁ Y.hom)
  intro i
  let H := Projective.PresentationBaseChange.overPullback_map_isPullback f (U.f i)
  let e : Arrow.mk ((Over.pullback (U.f i)).map f).left ≅
      Arrow.mk (pullback.snd f.left (pullback.fst Y.hom (U.f i))) :=
    Arrow.isoMk H.isoPullback (Iso.refl _) (by
      change H.isoPullback.hom ≫ pullback.snd f.left (pullback.fst Y.hom (U.f i)) =
        ((Over.pullback (U.f i)).map f).left ≫ 𝟙 _
      exact H.isoPullback_hom_snd.trans (Category.comp_id _).symm)
  exact (Q.arrow_mk_iso_iff e).mp (hQ i)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.MorphismPropertyOpenDescent
