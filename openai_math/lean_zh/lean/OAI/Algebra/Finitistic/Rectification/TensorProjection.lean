import Mathlib.LinearAlgebra.TensorProduct.Tower
import OAI.Algebra.Finitistic.Rectification.ExternalTensor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.TensorProjection
attribute [local instance] ExternalTensor.rightModule
variable {k B M M' N : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]

/-- 将 k-线性映射与恒等映射作张量积，同时保留原有的右 B-作用。 -/
def rightMap (f : M →ₗ[k] M') : (M ⊗[k] N) →ₗ[Bᵐᵒᵖ] (M' ⊗[k] N) where
  __ := (TensorProduct.map f LinearMap.id).toAddMonoidHom
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp [ExternalTensor.right_smul_tmul]
    | add x y hx hy => simp_all [smul_add]

@[simp] theorem rightMap_tmul (f : M →ₗ[k] M') (m : M) (n : N) :
    rightMap (B := B) f (m ⊗ₜ[k] n) = f m ⊗ₜ[k] n := rfl

/-- 将第一因子上的向量空间同构传递为右模同构。 -/
def rightCongr (e : M ≃ₗ[k] M') : (M ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] (M' ⊗[k] N) where
  __ := rightMap (B := B) (N := N) e.toLinearMap
  invFun := rightMap (B := B) (N := N) e.symm.toLinearMap
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp
    | add x y hx hy => simp_all
  right_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp
    | add x y hx hy => simp_all

variable (p : M →ₗ[k] M)

/-- 第一张量因子上的投影算子所确定的不动点子模。 -/
def fixed : Submodule Bᵐᵒᵖ (M ⊗[k] N) := (rightMap (B := B) p - LinearMap.id).ker

@[simp] theorem mem_fixed (x : M ⊗[k] N) : x ∈ fixed (B := B) p ↔ rightMap (B := B) p x = x := by
  simp [fixed,sub_eq_zero]

theorem range_fixed (hp : p.comp p = p) (x : p.range) : p x.val = x.val := by
  obtain ⟨m,hm⟩ := x.property
  have h := LinearMap.congr_fun hp m
  simpa only [LinearMap.comp_apply,hm] using h

/-- 作为右模，特征子空间 e(M tensor N) 恰为 (eM) tensor N。 -/
def imageTensorEquiv (hp : p.comp p = p) : (p.range ⊗[k] N) ≃ₗ[Bᵐᵒᵖ] fixed (B := B) (N := N) p where
  toFun x := ⟨rightMap (B := B) (N := N) p.range.subtype x,by
    rw [mem_fixed]
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp [range_fixed p hp m]
    | add x y hx hy => simp_all⟩
  invFun x := rightMap (B := B) (N := N) p.rangeRestrict x.val
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [rightMap_tmul]
      congr 1
      apply Subtype.ext
      exact range_fixed p hp m
    | add x y hx hy => simp_all
  right_inv x := by
    apply Subtype.ext
    have h : rightMap (B := B) p.range.subtype (rightMap (B := B) (N := N) p.rangeRestrict x.val) =
        rightMap (B := B) p x.val := by
      generalize x.val = y
      induction y using TensorProduct.inductionOn with
      | tmul m n => rfl
      | add a b ha hb => simp_all
    exact h.trans ((mem_fixed p x.val).1 x.property)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' c x := Subtype.ext (map_smul _ c x)
end LittleFinitistic.TensorProjection

end

end OAI
