import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalFunctor
import OAI.Algebra.Finitistic.Ordinary.OrdinaryFiniteConeTriangular
import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalAcyclic
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic
namespace ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z')

/-- 每个平移后的投射张量积列均保持任意拟同构。 -/
theorem columnMap_quasiIso (p : ℤ) [Module.Projective Aᵐᵒᵖ (rightTerm k A Q p)] [QuasiIso f] :
    QuasiIso (columnMap k A Q f p) := by
  have ht := BalancedTensor.projectiveTensor_quasiIso k A (rightTerm k A Q p) f
  let := ht
  exact inferInstanceAs (QuasiIso ((shiftFunctor _ (-p)).map
    (((BalancedTensor.fixedTensorFunctor k A (rightTerm k A Q p)).mapHomologicalComplex
      (.up ℤ)).map f)))

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

/-- 实际的带符号有限张量积函子保持任意复形之间的拟同构。 -/
theorem finiteTotalMap_quasiIso [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))] [QuasiIso f] :
    QuasiIso (finiteTotalMap k A Q p hp f) := by
  let (i : Fin l) := columnMap_quasiIso k A Q f (p i)
  unfold finiteTotalMap
  exact FiniteColumnComplex.complexMap_quasiIso _ _ _ _ _ _

end ComplexTensor
namespace OrdinarySimulation.TensorResolution
open scoped TensorProduct
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B] (l : ℕ)

def tensorTotalFunctor : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ ⥤
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ComplexTensor.finiteTotalFunctor k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l)
    (finiteDegrees l) (finiteDegrees_strictMono l)

/-- 实际的有界投射复形 Q_T 在每个输入复形上计算出同伦不变的张量积。 -/
theorem tensorTotalFunctor_quasiIso
    {Z Z' : CochainComplex (ModuleCat.{u} (B ⊗[k] ChainAlgebra k l)) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso ((tensorTotalFunctor k B l).map f) :=
  ComplexTensor.finiteTotalMap_quasiIso k (B ⊗[k] ChainAlgebra k l) (integerComplex k B l) f
    (finiteDegrees l) (finiteDegrees_strictMono l)
end OrdinarySimulation.TensorResolution
end LittleFinitistic

end

end OAI
