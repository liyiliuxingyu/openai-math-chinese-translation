import Mathlib.LinearAlgebra.TensorProduct.Tower
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 分裂单射的张量积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SplitTensorInjection

noncomputable section

/-! 分裂的线性包含映射在任意标量扩张后仍是单射。 -/
open scoped TensorProduct
universe u

theorem baseChange_injective_of_linear_retraction
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (i : M →ₗ[R] N) (r : N →ₗ[R] M) (hr : r.comp i = LinearMap.id) :
    Function.Injective (i.baseChange A) := by
  have h : (r.baseChange A).comp (i.baseChange A) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  have hi : Function.LeftInverse (r.baseChange A) (i.baseChange A) :=
    fun x => congrArg (fun k => k x) h
  exact hi.injective

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SplitTensorInjection
