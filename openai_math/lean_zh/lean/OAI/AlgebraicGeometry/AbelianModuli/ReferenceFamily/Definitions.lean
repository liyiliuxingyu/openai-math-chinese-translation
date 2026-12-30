import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AdelicData
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ComponentUniformization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 定义 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Definitions

noncomputable section

/-! ReferenceFamily 的陈述中所用的定义。 -/

variable {E : Type}
  [Field E] [NumberField E] [Algebra ℚ E]
  [NumberField.IsCMField E] [IsGalois ℚ E]

/-- 指定格上的特殊酉群主同余级。 -/
def SpecialUnitaryPrincipalLevel
    (b : E) (Λ : Submodule ℤ (NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E)) (N : ℕ)
    (g : NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E ≃ₗ[E] NumberTheory.ArithmeticGroups.Data.CongruenceLevel.VE E) : Prop :=
  NumberTheory.ArithmeticGroups.Data.CongruenceLevel.PrincipalLevel b Λ N g ∧
    LinearMap.det g.toLinearMap = 1

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Definitions
