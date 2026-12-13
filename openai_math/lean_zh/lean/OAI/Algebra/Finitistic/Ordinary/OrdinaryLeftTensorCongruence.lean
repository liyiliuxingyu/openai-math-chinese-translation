import OAI.Algebra.Finitistic.Ordinary.OrdinaryLeftTensorMaps
import OAI.Algebra.Finitistic.Ordinary.OrdinaryBalancedCongruence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.LeftTensor
universe u
variable {k A S M M' N N' : Type u} [Field k] [Ring A] [Ring S] [Algebra k A] [Algebra k S]
variable [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module S M] [IsScalarTower k S M] [SMulCommClass S Aᵐᵒᵖ M]
variable [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
  [Module S M'] [IsScalarTower k S M'] [SMulCommClass S Aᵐᵒᵖ M']
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']

/-- 保留外侧左作用的实际平衡张量积同构。 -/
def congr (f : M ≃ₗ[Aᵐᵒᵖ] M') (hf : ∀ (s : S) m, f (s • m) = s • f m)
    (g : N ≃ₗ[A] N') : LeftTensor k A S M N ≃ₗ[S] LeftTensor k A S M' N' where
  __ := bimap f.toLinearMap hf g.toLinearMap
  invFun := (BalancedTensor.congr (k := k) f g).symm
  left_inv := (BalancedTensor.congr (k := k) f g).left_inv
  right_inv := (BalancedTensor.congr (k := k) f g).right_inv
end LittleFinitistic.LeftTensor

end

end OAI
