import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.Scheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 几何水平结构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 将满水平结构表为群概形之间的具体同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g N : ℕ} {S : Scheme.{u}}

/-- 分裂的有序水平概形带有所表示的常值群的群律。 -/
instance Geometric.GeometricLevel.constantFullLevelScheme_group (g N : ℕ) (S : Scheme.{u}) :
    GrpObj (Level.Scheme.constantFullLevelScheme g N S) :=
  GrpObj.ofRepresentableBy (Level.Scheme.constantFullLevelScheme g N S)
    (Abelian.Schemes.AbelianScheme.constantLevelFunctor g N S) (Level.Scheme.constantFullLevelRepresentable g N S)

/-- 该分裂概形的群值 Yoneda 函子就是常值水平函子。 -/
def Geometric.GeometricLevel.constantFullLevelYonedaIso (g N : ℕ) (S : Scheme.{u}) :
    yonedaGrpObj (Level.Scheme.constantFullLevelScheme g N S) ≅ Abelian.Schemes.AbelianScheme.constantLevelFunctor g N S :=
  yonedaGrpObjIsoOfRepresentableBy (Level.Scheme.constantFullLevelScheme g N S)
    (Abelian.Schemes.AbelianScheme.constantLevelFunctor g N S) (Level.Scheme.constantFullLevelRepresentable g N S)

variable {A : Abelian.Schemes.AbelianScheme g S}

/-- 将满水平结构转移到所表示的两个群值函子上。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.yonedaLevelEquiv : A.FullLevel N ≃
    (yonedaGrpObj (Level.Scheme.constantFullLevelScheme g N S) ≅ yonedaGrpObj (A.torsionScheme N)) where
  toFun level := Geometric.GeometricLevel.constantFullLevelYonedaIso g N S ≪≫ level ≪≫ (A.torsionSchemeYonedaIso N).symm
  invFun e := (Geometric.GeometricLevel.constantFullLevelYonedaIso g N S).symm ≪≫ e ≪≫ A.torsionSchemeYonedaIso N
  left_inv level := by
    apply Iso.ext
    change (Geometric.GeometricLevel.constantFullLevelYonedaIso g N S).inv ≫
      (((Geometric.GeometricLevel.constantFullLevelYonedaIso g N S).hom ≫
        (level.hom ≫ (A.torsionSchemeYonedaIso N).inv)) ≫
          (A.torsionSchemeYonedaIso N).hom) = level.hom
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  right_inv e := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- 满有序水平结构恰好是从分裂群概形
到实际挠群概形的同构。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.geometricEquiv : A.FullLevel N ≃
    (Grp.mk (Level.Scheme.constantFullLevelScheme g N S) ≅ Grp.mk (A.torsionScheme N)) :=
  Abelian.Schemes.AbelianScheme.FullLevel.yonedaLevelEquiv.trans ((yonedaGrpFullyFaithful (C := Over S)).isoEquiv
    (X := Grp.mk (Level.Scheme.constantFullLevelScheme g N S)) (Y := Grp.mk (A.torsionScheme N))).symm

/-- 由满水平结构确定的具体群概形同构。 -/
def Abelian.Schemes.AbelianScheme.FullLevel.groupSchemeIso (level : A.FullLevel N) :
    Grp.mk (Level.Scheme.constantFullLevelScheme g N S) ≅ Grp.mk (A.torsionScheme N) :=
  Abelian.Schemes.AbelianScheme.FullLevel.geometricEquiv level

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
