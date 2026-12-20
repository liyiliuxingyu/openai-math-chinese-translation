import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.BaseChangeCoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 群的拉回的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GroupPullbackComposition

noncomputable section

/-! 对概形上的任意群对象，包括不连通的万有群，
原生拉回的复合保持群结构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.Obj
universe u
variable {S T U : Scheme.{u}} (X : Over S) [GrpObj X] (f : T ⟶ S) (h : U ⟶ T)

def groupPullbackCompMonIso :
    Mon.mk ((Over.pullback (h ≫ f)).obj X) ≅
      Mon.mk ((Over.pullback h).obj ((Over.pullback f).obj X)) :=
  (Functor.mapMonNatIso (Over.pullbackComp h f)).app (Mon.mk X) ≪≫
    (Functor.mapMonCompIso (F := Over.pullback f) (G := Over.pullback h)).app (Mon.mk X)

def groupPullbackCompIso :
    (Over.pullback (h ≫ f)).obj X ≅ (Over.pullback h).obj ((Over.pullback f).obj X) :=
  (Mon.forget (Over U)).mapIso (groupPullbackCompMonIso X f h)

instance groupPullbackCompIso_isMonHom : IsMonHom (groupPullbackCompIso X f h).hom :=
  inferInstanceAs (IsMonHom (groupPullbackCompMonIso X f h).hom.hom)

instance groupPullbackCompIso_inv_isMonHom : IsMonHom (groupPullbackCompIso X f h).inv :=
  inferInstanceAs (IsMonHom (groupPullbackCompMonIso X f h).inv.hom)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GroupPullbackComposition
