/-
源自 AINTLIB
  projects/ModularCurves/ModularCurves/ForMathlib/SheafDerivedGlobalSections.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentedDerivedFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 导出整体截面 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace
universe u
variable {X : TopCat.{u}}

abbrev J (X : TopCat.{u}) := Opens.grothendieckTopology X

abbrev constantZ (X : TopCat.{u}) :
    CategoryTheory.Sheaf (J X) AddCommGrpCat.{u} :=
  (CategoryTheory.constantSheaf (J X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

abbrev additiveSheafGlobalSectionsFunctor (X : TopCat.{u}) :
    CategoryTheory.Sheaf (J X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  CategoryTheory.Sheaf.Γ (J X) AddCommGrpCat.{u}

noncomputable local instance : (additiveSheafGlobalSectionsFunctor X).Additive :=
  (CategoryTheory.constantSheafΓAdj (J X) AddCommGrpCat.{u}).right_adjoint_additive

def homToGlobalSectionsEquiv
    (F : CategoryTheory.Sheaf (J X) AddCommGrpCat.{u}) :
    (constantZ X ⟶ F) ≃+ ↑((additiveSheafGlobalSectionsFunctor X).obj F) :=
  ((CategoryTheory.constantSheafΓAdj (J X) AddCommGrpCat.{u}).homAddEquiv
      (AddCommGrpCat.of (ULift.{u} ℤ)) F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv ((additiveSheafGlobalSectionsFunctor X).obj F))

lemma homToGlobalSectionsEquiv_naturality
    {F G : CategoryTheory.Sheaf (J X) AddCommGrpCat.{u}}
    (f : constantZ X ⟶ F) (g : F ⟶ G) :
    homToGlobalSectionsEquiv G (f ≫ g) =
      (additiveSheafGlobalSectionsFunctor X).map g (homToGlobalSectionsEquiv F f) := by
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((CategoryTheory.constantSheafΓAdj (J X) AddCommGrpCat.{u}).homEquiv _ _ (f ≫ g)) = _
  rw [(CategoryTheory.constantSheafΓAdj
    (J X) AddCommGrpCat.{u}).homEquiv_naturality_right]
  rfl

/-- 层上同调与整体截面函子的右导出函子一致。 -/
noncomputable def sheafCohomologyAddEquivRightDerived
    (F : CategoryTheory.Sheaf (J X) AddCommGrpCat.{u}) (n : ℕ) :
    CategoryTheory.Sheaf.H F n ≃+ ↑(((additiveSheafGlobalSectionsFunctor X).rightDerived n).obj F) := by
  exact RepresentedDerivedFunctor.DerivedSections.addEquivRightDerived
    (additiveSheafGlobalSectionsFunctor X) (constantZ X) F
    homToGlobalSectionsEquiv
    (fun f g ↦ homToGlobalSectionsEquiv_naturality f g) n

/-- 层上同调与导出整体截面之间的等同与
层态射相容。 -/
theorem sheafCohomologyAddEquivRightDerived_naturality
    {F G : CategoryTheory.Sheaf (J X) AddCommGrpCat.{u}} (f : F ⟶ G) (n : ℕ) (x : CategoryTheory.Sheaf.H F n) :
    sheafCohomologyAddEquivRightDerived G n (CategoryTheory.Sheaf.H.map f n x) =
      (((additiveSheafGlobalSectionsFunctor X).rightDerived n).map f).hom
        (sheafCohomologyAddEquivRightDerived F n x) := by
  exact RepresentedDerivedFunctor.DerivedSections.addEquivRightDerived_naturality
    (additiveSheafGlobalSectionsFunctor X) (constantZ X) homToGlobalSectionsEquiv
      (fun a b ↦ homToGlobalSectionsEquiv_naturality a b) f n x

/-- 从导出整体截面到层上同调的逆向比较映射
关于系数层是自然的。 -/
theorem sheafCohomologyAddEquivRightDerived_symm_naturality
    {F G : CategoryTheory.Sheaf (J X) AddCommGrpCat.{u}} (f : F ⟶ G) (n : ℕ)
    (x : ((additiveSheafGlobalSectionsFunctor X).rightDerived n).obj F) :
    (sheafCohomologyAddEquivRightDerived G n).symm
        (((additiveSheafGlobalSectionsFunctor X).rightDerived n).map f x) =
      CategoryTheory.Sheaf.H.map f n ((sheafCohomologyAddEquivRightDerived F n).symm x) := by
  apply (sheafCohomologyAddEquivRightDerived G n).injective
  rw [AddEquiv.apply_symm_apply]
  rw [sheafCohomologyAddEquivRightDerived_naturality]
  rw [AddEquiv.apply_symm_apply]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.DerivedGlobalSections.DerivedSections
