import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleScalarTensorMap
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 相容的张量标量作用 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleTensorScalarAction

noncomputable section

/-! 所构造的相容张量映射保持整个左侧系数环的作用，包括超出原系数环的部分。 -/
open scoped TensorProduct
universe u

variable {R B V G : Type u} [CommRing R] [CommRing B] [Algebra R B]
variable [AddCommGroup V] [Module R V] [AddCommGroup G] [Module R G]
variable (ρ : B →+* Module.End R G)
variable (hρ : ∀ (r : R) (x : G), ρ (algebraMap R B r) x = r • x)

theorem compatibleScalarTensorMap_left_action (a : V →ₗ[R] G)
    (b : B) (z : TensorProduct R B V) :
    CompatibleScalarTensorMap.compatibleScalarTensorMap ρ hρ a (b • z) = ρ b (CompatibleScalarTensorMap.compatibleScalarTensorMap ρ hρ a z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, CompatibleScalarTensorMap.compatibleScalarTensorMap_tmul,
      CompatibleScalarTensorMap.compatibleScalarTensorMap_tmul, map_mul]
    rfl
  | add z w hz hw =>
    simp only [smul_add, map_add, hz, hw]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompatibleTensorScalarAction
