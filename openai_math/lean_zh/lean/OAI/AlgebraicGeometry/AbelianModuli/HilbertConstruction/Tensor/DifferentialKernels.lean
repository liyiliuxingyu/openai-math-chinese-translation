import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.TensorFunctor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 微分的核 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.DifferentialKernels

noncomputable section

/-! 从微分的核与另一模的张量积到张量化后微分的核的典范映射，以及其实际取值与满射判据。 -/
open _root_.CategoryTheory
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R] (A : Type u) [AddCommGroup A] [Module R A]
variable {M N : ModuleCat.{u} R} (d : M ⟶ N)

def tensorDifferentialKernelMap : A ⊗[R] d.hom.ker →ₗ[R] (d.hom.lTensor A).ker :=
  (d.hom.ker.subtype.lTensor A).codRestrict _ (by
    intro z
    have h : (d.hom.lTensor A).comp (d.hom.ker.subtype.lTensor A) = 0 := by
      rw [← LinearMap.lTensor_comp]
      have hzero : d.hom.comp d.hom.ker.subtype = 0 := by
        ext m
        exact m.property
      rw [hzero]
      exact LinearMap.lTensor_zero A
    exact congrArg (fun f => f z) h)

theorem tensorDifferentialKernelMap_val (z : A ⊗[R] d.hom.ker) :
    (tensorDifferentialKernelMap A d z).val = d.hom.ker.subtype.lTensor A z := rfl

theorem tensorDifferentialKernelMap_tmul_val (a : A) (m : d.hom.ker) :
    (tensorDifferentialKernelMap A d (a ⊗ₜ[R] m)).val = a ⊗ₜ[R] m.val := rfl

theorem tensorDifferentialKernelMap_surjective
    (h : (d.hom.lTensor A).ker ≤ (d.hom.ker.subtype.lTensor A).range) :
    Function.Surjective (tensorDifferentialKernelMap A d) := by
  intro z
  obtain ⟨w, hw⟩ := h z.property
  exact ⟨w, Subtype.ext hw⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.DifferentialKernels
