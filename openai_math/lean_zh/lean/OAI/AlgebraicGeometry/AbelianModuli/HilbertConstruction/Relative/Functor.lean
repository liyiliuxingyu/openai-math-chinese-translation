import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.BaseChangeNaturality
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.Functor

noncomputable section

/-! 实际相对希尔伯特族的预层及其在局部诺特检验概形上的限制。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def relativeProjectiveHilbertFunctor (n : ℕ) (P : Polynomial ℚ) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := RelativeProjective.Families.RelativeProjectiveHilbertFamily T.unop n P
  map f := TypeCat.ofHom (fun F => F.pullback f.unop)
  map_id T := by
    ext F
    exact F.pullback_id
  map_comp f g := by
    ext F
    exact (F.pullback_comp f.unop g.unop).symm

def locallyNoetherianTestProperty (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun T => IsLocallyNoetherian T.left

abbrev LocallyNoetherianTest (S : Scheme.{u}) := (locallyNoetherianTestProperty S).FullSubcategory

instance locallyNoetherianTest_left {S : Scheme.{u}} (T : LocallyNoetherianTest S) :
    IsLocallyNoetherian T.obj.left := T.property

def locallyNoetherianHilbertFunctor (S : Scheme.{u}) (n : ℕ) (P : Polynomial ℚ) :
    (LocallyNoetherianTest S)ᵒᵖ ⥤ Type u :=
  ((locallyNoetherianTestProperty S).ι ⋙ Over.forget S).op ⋙ relativeProjectiveHilbertFunctor n P

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.Functor
