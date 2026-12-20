import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 纤维平坦性判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberFlatCriterion.LocalSectionLifting

noncomputable section

/-! 在 Openness 中从剩余域纤维提升有限模同构。 -/

open IsLocalRing TensorProduct
open scoped TensorProduct

variable (R A : Type*) [CommRing R] [CommRing A]
  [IsLocalRing R] [IsLocalRing A] [Algebra R A]
  [IsLocalHom (algebraMap R A)]

/-- 利用局部代数上的中山引理，可以借助较小的局部环的剩余域
判别一个有限模是否为零。 -/
theorem subsingleton_of_residueField_tensor
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Finite A M]
    [Subsingleton (ResidueField R ⊗[R] M)] : Subsingleton M := by
  have : Subsingleton
      (ResidueField A ⊗[ResidueField R] (ResidueField R ⊗[R] M)) := inferInstance
  have : Subsingleton (ResidueField A ⊗[R] M) :=
    (AlgebraTensorModule.cancelBaseChange R (ResidueField R) (ResidueField A)
      (ResidueField A) M).surjective.subsingleton
  have : Subsingleton (ResidueField A ⊗[A] M) :=
    (TensorProduct.mapOfCompatibleSMul_surjective A R (ResidueField A) (ResidueField A) M).subsingleton
  exact (IsLocalRing.subsingleton_tensorProduct (R := A) (M := M)).mp inferInstance

variable {R A}

/-- 局部代数上的有限模映射是否满射，可以在向基环的剩余域
作基变换后检验。 -/
theorem surjective_of_residueField_tensor
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N] [Module.Finite A N]
    (f : M →ₗ[A] N)
    (hf : Function.Surjective ((f.restrictScalars R).lTensor (ResidueField R))) :
    Function.Surjective f := by
  let Q := N ⧸ LinearMap.range f
  let g : N →ₗ[A] Q := (LinearMap.range f).mkQ
  have hg : Function.Surjective (g.restrictScalars R) :=
    Submodule.mkQ_surjective (LinearMap.range f)
  have hex : Function.Exact (f.restrictScalars R) (g.restrictScalars R) :=
    f.exact_map_mkQ_range
  have htex := _root_.lTensor_exact (ResidueField R) hex hg
  have hgtex := (g.restrictScalars R).lTensor_surjective (ResidueField R) hg
  have : Subsingleton (ResidueField R ⊗[R] Q) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun q => ?_
    obtain ⟨n, rfl⟩ := hgtex q
    obtain ⟨m, rfl⟩ := hf n
    exact htex.apply_apply_eq_zero m
  have : Subsingleton Q := subsingleton_of_residueField_tensor R A Q
  intro n
  have hn : g n = 0 := Subsingleton.elim _ _
  have hnk : n ∈ LinearMap.ker ((LinearMap.range f).mkQ) := hn
  change n ∈ LinearMap.range f
  simpa only [Submodule.ker_mkQ] using hnk

/-- 对余域在基上平坦的满射，其剩余域纤维上的单射性
可提升为局部代数上的单射性。 -/
theorem injective_of_surjective_of_flat_of_residueField_tensor
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N]
    [Module.Finite A M] [Module.FinitePresentation A N] [Module.Flat R N]
    (f : M →ₗ[A] N) (hsurj : Function.Surjective f)
    (hinj : Function.Injective ((f.restrictScalars R).lTensor (ResidueField R))) :
    Function.Injective f := by
  let H := LinearMap.ker f
  have : Module.Finite A H := .of_fg (Module.FinitePresentation.fg_ker f hsurj)
  let i : H →ₗ[A] M := H.subtype
  have hi : Function.Injective (i.restrictScalars R) := Subtype.val_injective
  have hex : Function.Exact (i.restrictScalars R) (f.restrictScalars R) :=
    f.exact_subtype_ker_map
  have hit := LinearMap.lTensor_injective_of_exact_of_flat
    (f.restrictScalars R) hsurj (i.restrictScalars R) hi hex (ResidueField R)
  have htex := _root_.lTensor_exact (ResidueField R) hex hsurj
  have : Subsingleton (ResidueField R ⊗[R] H) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun h => ?_
    apply hit
    apply hinj
    simpa only [map_zero] using htex.apply_apply_eq_zero h
  have : Subsingleton H := subsingleton_of_residueField_tensor R A H
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.subsingleton_iff_eq_bot.mp inferInstance

/-- 若有限模映射的余域在局部基环上平坦，且该映射在基环的剩余域纤维上
是同构，则它是同构。 -/
theorem bijective_of_flat_of_residueField_tensor
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N]
    [Module.Finite A M] [Module.FinitePresentation A N] [Module.Flat R N]
    (f : M →ₗ[A] N)
    (hf : Function.Bijective ((f.restrictScalars R).lTensor (ResidueField R))) :
    Function.Bijective f := by
  have hs := surjective_of_residueField_tensor f hf.surjective
  exact ⟨injective_of_surjective_of_flat_of_residueField_tensor f hs hf.injective, hs⟩

/-- 从有限平坦模到在基环上平坦的有限表现模的映射，若在剩余域上诱导同构，
就能证明目标模在局部代数上平坦。 -/
theorem flat_of_flat_source_of_residueField_tensor_iso
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N]
    [Module.Finite A M] [Module.Flat A M]
    [Module.FinitePresentation A N] [Module.Flat R N]
    (f : M →ₗ[A] N)
    (hf : Function.Bijective ((f.restrictScalars R).lTensor (ResidueField R))) :
    Module.Flat A N := by
  let e : M ≃ₗ[A] N := LinearEquiv.ofBijective f
    (bijective_of_flat_of_residueField_tensor f hf)
  exact Module.Flat.of_linearEquiv e.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberFlatCriterion.LocalSectionLifting
