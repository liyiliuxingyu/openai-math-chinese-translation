import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构下的像 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage

noncomputable section

/-! 线丛沿同构的直像就是它沿逆同构的拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

def restrictFunctorInverseIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    restrictFunctor e.inv ⋙ restrictFunctor e.hom ≅ 𝟭 X.Modules :=
  (restrictFunctorComp e.hom e.inv).symm ≪≫
    restrictFunctorCongr e.hom_inv_id ≪≫ restrictFunctorId

def lineBundlePushforwardIso_of_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (L : Line.Bundles.LineBundle X) :
    (pushforward f).obj L.sheaf ≅ (L.pullback (inv f)).sheaf :=
  ((restrictFunctorInverseIso (asIso f).symm).app ((pushforward f).obj L.sheaf)).symm ≪≫
    (restrictFunctor (inv f)).mapIso ((restrictFunctorAdjCounitIso f).app L.sheaf) ≪≫
      (restrictFunctorIsoPullback (inv f)).app L.sheaf

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage
