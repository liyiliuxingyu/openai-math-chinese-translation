/-
源自 AINTLIB，路径如下
  projects/ModularCurves/ModularCurves/ForMathlib/SheafCechGlobalSections.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.TopSectionDifferential
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 整体增广 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.GlobalAugmentation.IntrinsicCech

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}
variable (F : TopCat.Sheaf AddCommGrpCat.{u} X)
variable {ι : Type u} (U : ι → Opens X)
local instance : (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).Additive :=
  (CategoryTheory.constantSheafΓAdj
    (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_adjoint_additive

/-- 层范畴中的 Čech 项的整体截面与
底层预层的原生 Čech 复形中相应的项一致。 -/
noncomputable def cechGlobalSectionsXIso (n : ℕ) :
    (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).obj (IntrinsicCech.SheafTerms.cechTerm F U n) ≅
      ((cechComplexFunctor U).obj F.obj).X n :=
  (CategoryTheory.Sheaf.ΓNatIsoSheafSections
      (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop).app
        (IntrinsicCech.SheafTerms.cechTerm F U n) ≪≫
    (TopSectionCoordinates.IntrinsicCech.cechTopSectionsAddEquiv F U n).toAddCommGrpIso

/-- 先取整体截面，再施以层范畴中的 Čech 增广，将其与
原生 Čech 复形的零次项等同起来。 -/
noncomputable def cechGlobalSectionsAugmentation :
    (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).obj F ⟶ ((cechComplexFunctor U).obj F.obj).X 0 :=
  (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).map (SheafAugmentation.IntrinsicCech.cechAugmentation F U) ≫
    (cechGlobalSectionsXIso F U 0).hom

/-- 整体 Čech 增广将整体截面限制到该覆盖的
每个一重交上。 -/
theorem cechGlobalSectionsAugmentation_apply
    (x : (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).obj F) (i : Fin 1 → ι) :
    IntrinsicCech.Cochains.cechCochainAddEquiv F.obj U 0
        (cechGlobalSectionsAugmentation F U x) i =
      F.obj.map (homOfLE (show
        (∏ᶜ fun k : Fin 1 ↦ U (i k)) ≤ ⊤ from le_top)).op
        ((CategoryTheory.Sheaf.ΓNatIsoSheafSections
          (Opens.grothendieckTopology X) AddCommGrpCat.{u}
            isTerminalTop).hom.app F x) := by
  let eΓ := CategoryTheory.Sheaf.ΓNatIsoSheafSections
    (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop
  let y := eΓ.hom.app (IntrinsicCech.SheafTerms.cechTerm F U 0)
    ((HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).map (SheafAugmentation.IntrinsicCech.cechAugmentation F U) x)
  have hy : y = (SheafAugmentation.IntrinsicCech.cechAugmentation F U).hom.app (op ⊤)
      (eΓ.hom.app F x) := by
    have h := ConcreteCategory.congr_hom
      (eΓ.hom.naturality (SheafAugmentation.IntrinsicCech.cechAugmentation F U)) x
    simp only [ConcreteCategory.comp_apply] at h
    change eΓ.hom.app (IntrinsicCech.SheafTerms.cechTerm F U 0)
        ((HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).map (SheafAugmentation.IntrinsicCech.cechAugmentation F U) x) =
      (SheafAugmentation.IntrinsicCech.cechAugmentation F U).hom.app (op ⊤) (eΓ.hom.app F x) at h
    exact h
  change IntrinsicCech.Cochains.cechCochainAddEquiv F.obj U 0
    ((TopSectionCoordinates.IntrinsicCech.cechTopSectionsAddEquiv F U 0).toAddCommGrpIso.hom y) i = _
  rw [hy]
  change IntrinsicCech.Cochains.cechCochainAddEquiv F.obj U 0
    (TopSectionCoordinates.IntrinsicCech.cechTopSectionsAddEquiv F U 0
      ((SheafAugmentation.IntrinsicCech.cechAugmentation F U).hom.app (op ⊤) (eΓ.hom.app F x))) i = _
  rw [TopSectionCoordinates.IntrinsicCech.cechTopSectionsAddEquiv_apply (F := F) (U := U) 0
    ((SheafAugmentation.IntrinsicCech.cechAugmentation F U).hom.app (op ⊤) (eΓ.hom.app F x)) i]
  rw [SheafAugmentation.IntrinsicCech.cechAugmentation_apply F U (⊤ : Opens X) (eΓ.hom.app F x) i]
  change (F.obj.map _ ≫ F.obj.map _) _ = F.obj.map _ _
  exact ConcreteCategory.congr_hom
    ((F.obj.map_comp _ _).symm.trans
      (congrArg F.obj.map (Subsingleton.elim _ _))) _

/-- 原生零次增广的公开坐标公式。 -/
theorem cechGlobalSectionsAugmentation_coordinate
    (x : (HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections.additiveSheafGlobalSectionsFunctor X).obj F) (i : Fin 1 → ι) :
    IntrinsicCech.Cochains.cechCochainAddEquiv F.obj U 0 (cechGlobalSectionsAugmentation F U x) i =
      F.obj.map (homOfLE (show (∏ᶜ fun k : Fin 1 => U (i k)) ≤ ⊤ from le_top)).op
        ((CategoryTheory.Sheaf.ΓNatIsoSheafSections
          (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          isTerminalTop).hom.app F x) :=
  cechGlobalSectionsAugmentation_apply F U x i

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.GlobalAugmentation.IntrinsicCech
