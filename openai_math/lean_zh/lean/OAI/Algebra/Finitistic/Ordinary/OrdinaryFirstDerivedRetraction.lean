import OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstDerivedCompatibility
import OAI.Algebra.Finitistic.Ordinary.OrdinaryFirstComponentExact
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BlockModule
universe u
variable (L R : Type u) [Ring L] [Ring R]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} L)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (L × R))]

/-- 整个乘积环导出范畴上的正合导出第一分量函子。 -/
abbrev derivedFirstComponent := (ProductModules.firstFunctor.{u,u} L R).mapDerivedCategory

def firstComplexComponentIso : firstComplexFunctor L R ⋙
    (ProductModules.firstFunctor L R).mapHomologicalComplex (.up ℤ) ≅
      𝟭 (CochainComplex (ModuleCat.{u} L) ℤ) :=
  Functor.mapHomologicalComplexCompIso (ProductModules.firstInflationComponentIso L R) (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso (ModuleCat.{u} L) (.up ℤ)

/-- 在链复形代表上，复合函子就是恒等函子的局部化。 -/
def derivedFirstComponentFactors : DerivedCategory.Q ⋙ derivedFirst L R ⋙
    derivedFirstComponent L R ≅ (DerivedCategory.Q : CochainComplex (ModuleCat.{u} L) ℤ ⥤ _) :=
  (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (derivedFirstComparison L R) _ ≪≫
    Functor.associator .. ≪≫
    Functor.isoWhiskerLeft _ (ProductModules.firstFunctor L R).mapDerivedCategoryFactors ≪≫
    (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (firstComplexComponentIso L R) _ ≪≫ Functor.leftUnitor _

/-- 取第一分量可自然地恢复每个导出对象。 -/
def derivedFirstRetraction : derivedFirst L R ⋙ derivedFirstComponent L R ≅
    𝟭 (DerivedCategory (ModuleCat.{u} L)) := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ)) DerivedCategory.Q
      (derivedFirst L R ⋙ derivedFirstComponent L R) := ⟨derivedFirstComponentFactors L R⟩
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} L) (.up ℤ))
    DerivedCategory.Q DerivedCategory.Q _ _ (Iso.refl _)

/-- 对 mathlib 的正合导出膨胀函子给出同样的收缩映射。 -/
def exactFirstRetraction : (ProductModules.firstInflation L R).mapDerivedCategory ⋙
    derivedFirstComponent L R ≅ 𝟭 (DerivedCategory (ModuleCat.{u} L)) :=
  Functor.isoWhiskerRight (derivedFirstIso L R).symm _ ≪≫ derivedFirstRetraction L R

instance derivedFirst_additive : (derivedFirst L R).Additive :=
  Functor.additive_of_iso (derivedFirstIso L R).symm

/-- 将导出对象放入第一块不会使任何非零导出对象变为零。 -/
theorem derivedFirst_isZero_iff (Y : DerivedCategory (ModuleCat.{u} L)) :
    IsZero ((derivedFirst L R).obj Y) ↔ IsZero Y := by
  constructor
  · intro h
    exact ((derivedFirstRetraction L R).app Y).isZero_iff.mp
      ((derivedFirstComponent L R).map_isZero h)
  · exact (derivedFirst L R).map_isZero

theorem exactFirst_isZero_iff (Y : DerivedCategory (ModuleCat.{u} L)) :
    IsZero ((ProductModules.firstInflation L R).mapDerivedCategory.obj Y) ↔ IsZero Y :=
  ((derivedFirstIso L R).app Y).isZero_iff.symm.trans (derivedFirst_isZero_iff L R Y)
end LittleFinitistic.BlockModule

end

end OAI
