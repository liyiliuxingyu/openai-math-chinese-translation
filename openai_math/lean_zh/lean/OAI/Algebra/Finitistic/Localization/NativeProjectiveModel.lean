import OAI.Algebra.Finitistic.Localization.NativeBoundedDerived
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- 直接将原生固定严格化中的有界性与右投射性字段转换为所需形式。 -/
def nativeProjectiveModel (P : BiComplex k B) (lo hi : ℤ)
    (bounded : ∀ n, n < lo ∨ hi < n → IsZero (P.X n))
    (projective : ∀ n, CategoryTheory.Projective ((right k B P).X n)) :
    BoundedProjective k B P where
  lower := lo
  upper := hi
  bounded := bounded
  projective n := by
    let := projective n
    exact inferInstanceAs (Module.Projective Bᵐᵒᵖ ((right k B P).X n))
end LittleFinitistic.BimoduleTotal

end

end OAI
