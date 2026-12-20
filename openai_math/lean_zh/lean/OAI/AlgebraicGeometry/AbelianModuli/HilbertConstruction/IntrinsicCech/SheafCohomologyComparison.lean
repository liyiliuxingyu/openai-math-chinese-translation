import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.ResolutionHorizontalComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.ResolutionVerticalComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 层上同调比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntrinsicCech.SheafCohomologyComparison

noncomputable section

/-! 每个正次数上关于无环覆盖的 Čech 比较。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)

noncomputable local instance comparisonSections_additive :
    (TopologicalSheafCohomology.IntrinsicCech.globalSectionsFunctor X).Additive :=
  (CategoryTheory.constantSheafΓAdj
    (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive

/-- 纵向映射将 Čech 上同调与全复形的上同调等同起来。 -/
def cechPositiveVerticalHomologyIso (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hH : Cech.AcyclicIntersectionColumns.IntrinsicCech.CechIntersectionsAcyclic U F) (n : ℕ) :
    ((cechComplexFunctor U).obj F.obj).homology (n + 1) ≅
      ((Cech.InjectiveBicomplex.IntrinsicCech.cechInjectiveResolutionBicomplex U F).total (.up ℕ)).homology (n + 1) := by
  have : QuasiIsoAt (Cech.InjectiveVerticalEdge.IntrinsicCech.cechInjectiveResolutionVerticalEdge U F) (n + 1) :=
    Cech.ResolutionVerticalComparison.IntrinsicCech.cechInjectiveResolutionVerticalEdge_quasiIsoAt_succ U F hH n
  exact asIso (HomologicalComplex.homologyMap
    (Cech.InjectiveVerticalEdge.IntrinsicCech.cechInjectiveResolutionVerticalEdge U F) (n + 1))

/-- 横向映射将整体截面的导出函子与同一个全复形的
上同调等同起来。 -/
def cechPositiveHorizontalHomologyIso (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hU : ⨆ i, U i = ⊤) (n : ℕ) :
    (Cech.ResolutionSections.IntrinsicCech.cechResolutionSectionsComplex F).homology (n + 1) ≅
      ((Cech.InjectiveBicomplex.IntrinsicCech.cechInjectiveResolutionBicomplex U F).total (.up ℕ)).homology (n + 1) := by
  have : QuasiIsoAt (Cech.ResolutionHorizontalComparison.IntrinsicCech.cechResolutionHorizontalEdge U F) (n + 1) :=
    Cech.ResolutionHorizontalComparison.IntrinsicCech.cechResolutionHorizontalEdge_quasiIsoAt_succ U F hU n
  exact asIso (HomologicalComplex.homologyMap
    (Cech.ResolutionHorizontalComparison.IntrinsicCech.cechResolutionHorizontalEdge U F) (n + 1))

/-- 在无环覆盖上，具体的 Čech 复形计算整体截面的导出函子。 -/
def cechPositiveRightDerivedIso (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hU : ⨆ i, U i = ⊤) (hH : Cech.AcyclicIntersectionColumns.IntrinsicCech.CechIntersectionsAcyclic U F) (n : ℕ) :
    ((cechComplexFunctor U).obj F.obj).homology (n + 1) ≅
      ((TopologicalSheafCohomology.IntrinsicCech.globalSectionsFunctor X).rightDerived (n + 1)).obj F :=
  cechPositiveVerticalHomologyIso U F hH n ≪≫
    (cechPositiveHorizontalHomologyIso U F hU n).symm ≪≫
    ((injectiveResolution F).isoRightDerivedObj
      (TopologicalSheafCohomology.IntrinsicCech.globalSectionsFunctor X) (n + 1)).symm

/-- 若一个具体开覆盖的各元组交集均无环，就可用它在每个正次数上计算真正的
层 Ext 上同调。 -/
def cechHomologySuccIsoOfAcyclicIntersections (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hU : ⨆ i, U i = ⊤) (hH : Cech.AcyclicIntersectionColumns.IntrinsicCech.CechIntersectionsAcyclic U F) (n : ℕ) :
    ((cechComplexFunctor U).obj F.obj).homology (n + 1) ≅
      (CategoryTheory.Sheaf.functorH
        (Opens.grothendieckTopology X) (n + 1)).obj F :=
  cechPositiveRightDerivedIso U F hU hH n ≪≫
    (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.sheafCohomologyAddEquivRightDerived F (n + 1)).symm.toAddCommGrpIso

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntrinsicCech.SheafCohomologyComparison
