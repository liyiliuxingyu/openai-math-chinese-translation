import Mathlib.LinearAlgebra.TensorProduct.Prod
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 积映射的投影 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductMapProjections

noncomputable section

/-! 对线性映射的积取张量积与目标的两个投影均交换。 -/

universe u v w z t

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type z} [AddCommGroup P] [Module R P]
variable (A : Type t) [AddCommGroup A] [Module R A]

theorem tensor_productMap_fst (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    ((LinearMap.fst R N P).lTensor A).comp ((f.prod g).lTensor A) = f.lTensor A := by
  rw [← LinearMap.lTensor_comp]
  rfl

theorem tensor_productMap_snd (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    ((LinearMap.snd R N P).lTensor A).comp ((f.prod g).lTensor A) = g.lTensor A := by
  rw [← LinearMap.lTensor_comp]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductMapProjections
