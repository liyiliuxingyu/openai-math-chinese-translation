import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GroupBaseChangePoints
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GroupIsomorphismData
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.GeometricLevel
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.BaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 水平结构拉回的几何 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 任意基变换后的满水平结构恰好是拉回的常值水平概形与拉回的挠子概形之间的群概形同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.Obj

universe u

variable {S T : Scheme.{u}}

def Level.LevelPullbackGeometry.constantFullLevelBaseChangeYonedaIso (g N : ℕ) (f : T ⟶ S) :
    yonedaGrpObj ((Over.pullback f).obj (Level.Scheme.constantFullLevelScheme g N S)) ≅
      Abelian.Schemes.AbelianScheme.constantLevelFunctor g N T :=
  GroupBaseChangePoints.groupBaseChangeYonedaIso (Level.Scheme.constantFullLevelScheme g N S) f ≪≫
    Functor.isoWhiskerLeft (Over.map f).op (Geometric.GeometricLevel.constantFullLevelYonedaIso g N S)

def Abelian.Schemes.AbelianScheme.torsionPullbackYonedaIso {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) (f : T ⟶ S) :
    yonedaGrpObj ((Over.pullback f).obj (A.torsionScheme N)) ≅ (A.pullback f).torsionFunctor N :=
  GroupBaseChangePoints.groupBaseChangeYonedaIso (A.torsionScheme N) f ≪≫
    Functor.isoWhiskerLeft (Over.map f).op (A.torsionSchemeYonedaIso N) ≪≫ (A.torsionBaseChangeIso f N).symm

def Abelian.Schemes.AbelianScheme.FullLevel.baseChangeGeometricEquiv {g : ℕ} (A : Abelian.Schemes.AbelianScheme g S) (N : ℕ) (f : T ⟶ S) :
    (A.pullback f).FullLevel N ≃
      (Grp.mk ((Over.pullback f).obj (Level.Scheme.constantFullLevelScheme g N S)) ≅
        Grp.mk ((Over.pullback f).obj (A.torsionScheme N))) :=
  (GroupIsomorphismData.isoTransportEquiv (Level.LevelPullbackGeometry.constantFullLevelBaseChangeYonedaIso g N f) (A.torsionPullbackYonedaIso N f)).trans
    ((yonedaGrpFullyFaithful (C := Over T)).isoEquiv
      (X := Grp.mk ((Over.pullback f).obj (Level.Scheme.constantFullLevelScheme g N S)))
      (Y := Grp.mk ((Over.pullback f).obj (A.torsionScheme N)))).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
