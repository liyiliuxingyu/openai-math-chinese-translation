import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基变换的相容性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian

noncomputable section

/-! 阿贝尔概形的拉回关于恒等态射与复合的比较。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g : ℕ} {S S' S'' : Scheme.{u}}

/-- 基变换的复合，先将其表为幺半群对象之间的同构。 -/
def Schemes.AbelianScheme.pullbackCompMonIso (A : Schemes.AbelianScheme g S) (f : S' ⟶ S) (h : S'' ⟶ S') :
    Mon.mk (A.pullback (h ≫ f)).scheme ≅ Mon.mk ((A.pullback f).pullback h).scheme :=
  (Functor.mapMonNatIso (Over.pullbackComp h f)).app (Mon.mk A.scheme) ≪≫
    (Functor.mapMonCompIso (F := Over.pullback f) (G := Over.pullback h)).app (Mon.mk A.scheme)

/-- 逐次基变换与沿复合态射作基变换之间的典范同构。 -/
def Schemes.AbelianScheme.pullbackCompIso (A : Schemes.AbelianScheme g S) (f : S' ⟶ S) (h : S'' ⟶ S') :
    (A.pullback (h ≫ f)).scheme ≅ ((A.pullback f).pullback h).scheme :=
  (Mon.forget (Over S'')).mapIso (A.pullbackCompMonIso f h)

instance Schemes.AbelianScheme.pullbackCompIso_preservesGroup (A : Schemes.AbelianScheme g S)
    (f : S' ⟶ S) (h : S'' ⟶ S') : IsMonHom (A.pullbackCompIso f h).hom :=
  inferInstanceAs (IsMonHom (A.pullbackCompMonIso f h).hom.hom)

/-- 沿恒等态射的拉回，表为幺半群对象之间的同构。 -/
def Schemes.AbelianScheme.pullbackIdMonIso (A : Schemes.AbelianScheme g S) :
    Mon.mk (A.pullback (𝟙 S)).scheme ≅ Mon.mk A.scheme :=
  (Functor.mapMonNatIso Over.pullbackId).app (Mon.mk A.scheme) ≪≫
    (Functor.mapMonIdIso (C := Over S)).app (Mon.mk A.scheme)

/-- 沿恒等态射作基变换得到原阿贝尔概形。 -/
def Schemes.AbelianScheme.pullbackIdIso (A : Schemes.AbelianScheme g S) : (A.pullback (𝟙 S)).scheme ≅ A.scheme :=
  (Mon.forget (Over S)).mapIso A.pullbackIdMonIso

instance Schemes.AbelianScheme.pullbackIdIso_preservesGroup (A : Schemes.AbelianScheme g S) :
    IsMonHom A.pullbackIdIso.hom :=
  inferInstanceAs (IsMonHom A.pullbackIdMonIso.hom.hom)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian
