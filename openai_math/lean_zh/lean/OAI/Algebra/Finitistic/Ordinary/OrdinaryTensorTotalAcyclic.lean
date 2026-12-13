import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorFiniteMatrix
import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorColumnAcyclic
import OAI.Algebra.Finitistic.Ordinary.OrdinaryIntegerResolution
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic
namespace ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable (Z : CochainComplex (ModuleCat.{u} A) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- 由投射右模项构成的实际带符号有限张量积总复形保持无环性。
对 Z 不作任何有界性、有限性、维数或投射性假设。 -/
theorem finiteTotal_acyclic [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))]
    (hZ : Z.Acyclic) : (finiteTotal k A Q Z p hp).Acyclic :=
  FiniteColumnComplex.total_acyclic (columns k A Q Z p) (tensorHorizontal k A Q Z p hp)
    (fun i => column_acyclic k A Q Z (p i) hZ)

end ComplexTensor
namespace OrdinarySimulation.TensorResolution
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

/-- 与原稿中 Q_T 的有限区间 [-l,0] 完全一致。 -/
def finiteDegrees (i : Fin (l+1)) : ℤ := -(l:ℤ) + i.val

theorem finiteDegrees_strictMono : StrictMono (finiteDegrees l) := by
  intro i j hij
  change -(l:ℤ) + (i.val:ℤ) < -(l:ℤ) + (j.val:ℤ)
  change i.val < j.val at hij
  omega

instance integerTerm_moduleProjective (n : ℤ) :
    Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ
      (ComplexTensor.rightTerm k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) n) := by
  let := integerTerm_projective k B l n
  exact (inferInstance : Module.Projective (B ⊗[k] ChainAlgebra k l)ᵐᵒᵖ ((integerComplex k B l).X n))

/-- 在任意 BC-模复形上与原稿中的 Q_T 作实际的带符号张量积。 -/
def tensorTotal (Z : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ComplexTensor.finiteTotal k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) Z
    (finiteDegrees l) (finiteDegrees_strictMono l)

/-- 对其实际的带符号张量积总复形，按无环输入判据，Q_T 是 K-平坦的。 -/
theorem tensorTotal_acyclic (Z : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ)
    (hZ : Z.Acyclic) : (tensorTotal k B l Z).Acyclic :=
  ComplexTensor.finiteTotal_acyclic k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) Z
    (finiteDegrees l) (finiteDegrees_strictMono l) hZ
end OrdinarySimulation.TensorResolution
end LittleFinitistic

end

end OAI
