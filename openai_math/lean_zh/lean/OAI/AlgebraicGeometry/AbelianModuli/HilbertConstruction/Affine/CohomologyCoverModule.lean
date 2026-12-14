import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ZariskiExactness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 上同调中的覆盖模 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverModule.ZariskiCohomology

noncomputable section

universe u
open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace _root_.AlgebraicGeometry

/-- 仿射谱上的有限个拟凝聚模之积
仍为拟凝聚模。 -/
theorem moduleSpec_isQuasicoherent_pi {R : CommRingCat.{u}}
    {I : Type u} [Finite I] (F : I → (Spec R).Modules)
    [∀ i, (F i).IsQuasicoherent] :
    (∏ᶜ F).IsQuasicoherent := by
  let P := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let : P.IsClosedUnderLimitsOfShape (Discrete I) := by
    change (SheafOfModules.isQuasicoherent
      (Spec R).ringCatSheaf).IsClosedUnderLimitsOfShape (Discrete I)
    rw [← AlgebraicGeometry.essImage_tilde]
    have : HasLimitsOfShape (Discrete I) (ModuleCat R) := inferInstance
    have : PreservesLimitsOfShape (Discrete I) (tilde.functor R) :=
      inferInstance
    exact
    instIsClosedUnderLimitsOfShapeEssImageOfHasLimitsOfShapeOfPreservesLimitsOfShapeOfFullOfFaithful
      (tilde.functor R)
  exact P.prop_limit (Discrete.functor F) (fun i ↦
    inferInstanceAs ((F i.as).IsQuasicoherent))

/-- 由先限制再取正向像构成的有限覆盖模。 -/
noncomputable def affineCoverModule {R : CommRingCat.{u}} {I : Type u}
    (M : (Spec R).Modules) (U : I → (Spec R).Opens) :
    (Spec R).Modules :=
  ∏ᶜ fun i ↦
    (Scheme.Modules.restrictFunctor (U i).ι ⋙
      Scheme.Modules.pushforward (U i).ι).obj M

/-- 各伴随的单位态射给出从一个模到其有限覆盖模的映射。 -/
noncomputable def toAffineCoverModule {R : CommRingCat.{u}} {I : Type u}
    (M : (Spec R).Modules) (U : I → (Spec R).Opens) :
    M ⟶ affineCoverModule M U :=
  Pi.lift fun i ↦ (Scheme.Modules.restrictAdjunction (U i).ι).unit.app M

@[simp]
theorem toAffineCoverModule_comp_pi {R : CommRingCat.{u}} {I : Type u}
    (M : (Spec R).Modules) (U : I → (Spec R).Opens) (i : I) :
    toAffineCoverModule M U ≫
      Pi.π (fun i ↦
        (Scheme.Modules.restrictFunctor (U i).ι ⋙
          Scheme.Modules.pushforward (U i).ι).obj M) i =
      (Scheme.Modules.restrictAdjunction (U i).ι).unit.app M := by
  simp [toAffineCoverModule, affineCoverModule]

/-- 在仿射谱上，由有限仿射覆盖经限制再取正向像构成的覆盖模
是拟凝聚的。 -/
theorem affineCoverModule_isQuasicoherent {R : CommRingCat.{u}}
    {I : Type u} [Finite I] (M : (Spec R).Modules)
    [M.IsQuasicoherent] (U : I → (Spec R).Opens)
    [∀ i, IsAffine (U i)] :
    (affineCoverModule M U).IsQuasicoherent := by
  let (i : I) :
      ((Scheme.Modules.restrictFunctor (U i).ι).obj M).IsQuasicoherent :=
    inferInstance
  let (i : I) :
      ((Scheme.Modules.restrictFunctor (U i).ι ⋙
        Scheme.Modules.pushforward (U i).ι).obj M).IsQuasicoherent := by
    change ((Scheme.Modules.pushforward (U i).ι).obj
      ((Scheme.Modules.restrictFunctor (U i).ι).obj M)).IsQuasicoherent
    exact Quasicoherent.Image.quasiCompact_separated_directImage_affine (U i).ι _
  exact moduleSpec_isQuasicoherent_pi _

/-- 有限覆盖映射在环境范畴中的余核是拟凝聚的。这里将仿射情形下
拟凝聚模对取余核封闭的结果用于有限覆盖。 -/
theorem affineCoverCokernel_isQuasicoherent {R : CommRingCat.{u}}
    {I : Type u} [Finite I] (M : (Spec R).Modules)
    [M.IsQuasicoherent] (U : I → (Spec R).Opens)
    [∀ i, IsAffine (U i)] :
    (cokernel (toAffineCoverModule M U)).IsQuasicoherent := by
  let : (affineCoverModule M U).IsQuasicoherent :=
    affineCoverModule_isQuasicoherent M U
  exact ZariskiExactness.ZariskiCohomology.moduleSpec_isQuasicoherent_cokernel (toAffineCoverModule M U)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.CohomologyCoverModule.ZariskiCohomology
