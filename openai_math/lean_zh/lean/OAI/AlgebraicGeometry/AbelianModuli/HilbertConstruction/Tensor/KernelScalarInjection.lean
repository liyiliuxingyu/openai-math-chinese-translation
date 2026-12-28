import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Scalar.Monomorphisms
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.KernelScalarExactness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 核的标量扩张与单射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.KernelScalarInjection

noncomputable section

/-! 标量扩张后在新系数上的单态射给出典范张量映射在原微分的核上的单射性。 -/
open _root_.CategoryTheory
universe u

theorem tensor_kernel_injective_of_native_mono
    {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    {M N : ModuleCat.{u} R} (d : M ⟶ N)
    (h : Mono ((ModuleCat.extendScalars f).map (ModuleCat.ofHom d.hom.ker.subtype))) :
    letI : Algebra R B := f.toAlgebra
    Function.Injective (d.hom.ker.subtype.lTensor B) := by
  let : Algebra R B := f.toAlgebra
  let i : ModuleCat.of R d.hom.ker ⟶ M := ModuleCat.ofHom d.hom.ker.subtype
  have hres : Mono ((ModuleCat.restrictScalars f).map ((ModuleCat.extendScalars f).map i)) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    exact (ModuleCat.mono_iff_injective ((ModuleCat.extendScalars f).map i)).mp h
  have ht : Mono ((Module.TensorFunctor.ModuleTensorFunctor.tensor B).map i) :=
    (Scalar.Monomorphisms.mono_map_iff_of_functor_iso (Extension.TensorExtension.iso f) i).mpr hres
  exact (ModuleCat.mono_iff_injective _).mp ht

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.KernelScalarInjection
