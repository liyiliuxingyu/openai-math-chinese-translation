/-
This file has been modified.（本文件已经修改。）
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OAI.LinearAlgebra.Foundations.QuotientBasic

open _root_.Submodule

section

namespace Submodule
open _root_.Submodule

variable {R M R₂ M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [Ring R₂] [AddCommGroup M₂] [Module R₂ M₂] {τ₁₂ : R →+* R₂}

/-- 映射之和在商上诱导的映射，等于各映射在商上诱导的映射之和。 -/
theorem liftQ_add (p : Submodule R M) {f g : M →ₛₗ[τ₁₂] M₂}
    (hf : p ≤ LinearMap.ker f) (hg : p ≤ LinearMap.ker g)
    {h : p ≤ LinearMap.ker (f + g)} :
    p.liftQ (f + g) h = p.liftQ f hf + p.liftQ g hg :=
  p.linearMap_qext (by ext; simp)

/-- 映射的标量倍在商上诱导的映射，等于原映射在商上诱导的映射的相应标量倍。 -/
theorem liftQ_smul {S : Type*} [Monoid S] [DistribMulAction S M₂] [SMulCommClass R₂ S M₂]
    (p : Submodule R M) {f : M →ₛₗ[τ₁₂] M₂} (hf : p ≤ LinearMap.ker f) (c : S)
    {h : p ≤ LinearMap.ker (c • f)} :
    p.liftQ (c • f) h = c • p.liftQ f hf :=
  p.linearMap_qext (by ext; simp)

end Submodule

end

end OAI.LinearAlgebra.Foundations.QuotientBasic
