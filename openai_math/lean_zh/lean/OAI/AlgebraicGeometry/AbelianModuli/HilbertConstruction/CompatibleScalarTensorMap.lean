import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 相容的标量张量映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleScalarTensorMap

noncomputable section

/-! 与系数相容的环作用将线性映射典范地延拓为张量积映射。 -/

universe u

variable {R B V G : Type u} [CommRing R] [CommRing B] [Algebra R B]
variable [AddCommGroup V] [Module R V] [AddCommGroup G] [Module R G]
variable (ρ : B →+* Module.End R G)
variable (hρ : ∀ (r : R) (x : G), ρ (algebraMap R B r) x = r • x)

def compatibleScalarActionLinearMap : B →ₗ[R] G →ₗ[R] G where
  toFun := ρ
  map_add' := ρ.map_add
  map_smul' r b := by
    rw [Algebra.smul_def, map_mul]
    apply LinearMap.ext
    intro x
    exact hρ r (ρ b x)

def compatibleScalarTensorMap (a : V →ₗ[R] G) : TensorProduct R B V →ₗ[R] G :=
  TensorProduct.lift ((compatibleScalarActionLinearMap ρ hρ).compl₂ a)

theorem compatibleScalarTensorMap_tmul (a : V →ₗ[R] G) (b : B) (v : V) :
    compatibleScalarTensorMap ρ hρ a (b ⊗ₜ[R] v) = ρ b (a v) := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleScalarTensorMap
