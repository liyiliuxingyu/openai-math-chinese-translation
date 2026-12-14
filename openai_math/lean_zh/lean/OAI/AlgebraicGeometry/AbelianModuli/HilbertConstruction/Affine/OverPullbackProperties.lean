import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基概形上拉回的性质 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverPullbackProperties

noncomputable section

/-! 沿环境概形的仿射开浸入拉回仿射光滑坐标图，保持其性质。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {C : Type u} [CommRing C] {B X Y : Over (Spec (.of C))}
variable (b : B ⟶ Y) (g : X ⟶ Y)

theorem affineOverPullback_isPullback :
    IsPullback (pullback.fst b g).left (pullback.snd b g).left b.left g.left :=
  (IsPullback.of_hasPullback b g).map (Over.forget _)

theorem affineOverPullback_affine [IsAffine B.left] [IsAffine X.left] [IsAffine Y.left] :
    IsAffine (pullback b g).left := by
  have : IsAffine (pullback b.left g.left) := inferInstance
  exact IsAffine.of_isIso (affineOverPullback_isPullback b g).isoPullback.hom

theorem affineOverPullback_smooth [Smooth B.hom] [IsOpenImmersion g.left] :
    Smooth (pullback b g).hom := by
  have : IsOpenImmersion (pullback.fst b g).left :=
    MorphismProperty.of_isPullback (affineOverPullback_isPullback b g).flip inferInstance
  have hs : Smooth ((pullback.fst b g).left ≫ B.hom) := inferInstance
  exact (congrArg Smooth (pullback.fst b g).w).mp hs

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverPullbackProperties
