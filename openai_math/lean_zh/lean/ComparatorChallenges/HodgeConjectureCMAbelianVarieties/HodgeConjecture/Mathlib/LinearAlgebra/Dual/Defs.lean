/-
This file has been modified.（本文件已经修改。）
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.LinearAlgebra.Dual.Defs

namespace OAI.LinearAlgebra.Foundations.DualDefs

section

/-- 零映射的对偶是零映射。 -/
@[simp]
theorem LinearMap.dualMap_zero {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] : (0 : M₁ →ₗ[R] M₂).dualMap = 0 := by
  rw [LinearMap.dualMap_def, map_zero]

/-- 映射之和的对偶等于各映射的对偶之和。 -/
theorem LinearMap.dualMap_add {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f g : M₁ →ₗ[R] M₂) :
    (f + g).dualMap = f.dualMap + g.dualMap := by
  rw [LinearMap.dualMap_def, LinearMap.dualMap_def, LinearMap.dualMap_def, map_add]

/-- 映射之差的对偶等于各映射的对偶之差。 -/
theorem LinearMap.dualMap_sub {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f g : M₁ →ₗ[R] M₂) :
    (f - g).dualMap = f.dualMap - g.dualMap := by
  rw [LinearMap.dualMap_def, LinearMap.dualMap_def, LinearMap.dualMap_def, map_sub]

/-- 分裂单射的对偶是满射。与收缩映射预合成即可延拓
线性泛函。在域上可用 `LinearMap.dualMap_surjective_of_injective`，此时无须
分裂条件。 -/
theorem LinearMap.dualMap_surjective_of_comp_eq_id {R M₁ M₂ : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₁} (h : g.comp f = LinearMap.id) :
    Function.Surjective f.dualMap :=
  fun φ => ⟨φ.comp g, LinearMap.ext fun x => congrArg φ (LinearMap.congr_fun h x)⟩

end

end OAI.LinearAlgebra.Foundations.DualDefs
