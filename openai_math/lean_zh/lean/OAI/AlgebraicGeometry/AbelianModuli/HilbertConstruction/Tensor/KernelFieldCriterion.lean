import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Universal.KernelFieldCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 核的域判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.KernelFieldCriterion

noncomputable section

/-! 把张量复形视为原系数环上的复形时，
普遍完备性判据保持不变。这与几何 Čech 张量比较映射
采用的系数约定一致。 -/
open _root_.CategoryTheory
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R]
variable {V M N : Type u}
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable (s : V →ₗ[R] M) (d : M →ₗ[R] N) (h : d.comp s = 0)

def tensorCycleComparison (A : Type u) [AddCommGroup A] [Module R A] :
    (A ⊗[R] V) →ₗ[R] (d.lTensor A).ker :=
  KernelDimensionCriterion.linearKernelComparison (s.lTensor A) (d.lTensor A) (by
    rw [← LinearMap.lTensor_comp, h]
    exact LinearMap.lTensor_zero A)

theorem scalarExtendedCycleComparison_bijective_iff_tensor
    (B : Type u) [CommRing B] [Algebra R B] :
    Function.Bijective (Universal.KernelFieldCriterion.scalarExtendedCycleComparison s d h B) ↔
      Function.Bijective (tensorCycleComparison s d h B) := by
  change Function.Bijective (KernelDimensionCriterion.linearKernelComparison (s.baseChange B) (d.baseChange B) _) ↔
    Function.Bijective (KernelDimensionCriterion.linearKernelComparison (s.lTensor B) (d.lTensor B) _)
  rw [Linear.KernelExactCriterion.linearKernelComparison_bijective_iff_values, Linear.KernelExactCriterion.linearKernelComparison_bijective_iff_values]
  simp only [LinearMap.baseChange_eq_ltensor]

theorem completeKernel_tensor_universal_of_field_tests
    [Module.Finite R V] [Module.Projective R V]
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (hfield : ∀ (K : Type u) [Field K] (q : R →+* K),
      letI := q.toAlgebra
      Function.Bijective (tensorCycleComparison s d h K))
    (B : Type u) [CommRing B] [Algebra R B] :
    Function.Bijective (tensorCycleComparison s d h B) := by
  apply (scalarExtendedCycleComparison_bijective_iff_tensor s d h B).mp
  apply Universal.KernelFieldCriterion.completeKernel_universal_of_field_tests s d h
  intro K _ q
  let := q.toAlgebra
  exact (scalarExtendedCycleComparison_bijective_iff_tensor s d h K).mpr (hfield K q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.KernelFieldCriterion
