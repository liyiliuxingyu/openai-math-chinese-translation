import OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleDerivedTensor
import OAI.Algebra.Finitistic.Ordinary.OrdinaryBimoduleTensorFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic
universe u

/-- 与真正的双模复形作张量积的有限模型，其支撑条件和右投射性均已证明。 -/
structure FiniteProjectiveBimoduleComplex (k S A : Type u) [Field k] [Ring S] [Ring A]
    [Algebra k S] [Algebra k A] where
  complex : CochainComplex (ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) ℤ
  size : ℕ
  degrees : Fin size → ℤ
  strictMono : StrictMono degrees
  support : ∀ n, n ∉ Set.range degrees → IsZero (complex.X n)
  rightProjective : ∀ n, Module.Projective Aᵐᵒᵖ (BimoduleCoefficients k S A (complex.X n))

namespace FiniteProjectiveBimoduleComplex
variable {k S A : Type u} [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable (Q : FiniteProjectiveBimoduleComplex k S A)

instance rightTerm_projective (n : ℤ) : Module.Projective Aᵐᵒᵖ
    (ComplexTensor.rightTerm k A (BimoduleComplexTensor.rightComplex k S A Q.complex) n) := Q.rightProjective n

abbrev tensorFunctor := BimoduleComplexTensor.totalFunctor k S A Q.complex Q.degrees Q.strictMono

/-- 经验证的模型将输入的每个拟同构都变为同构，对输入复形不加限制。 -/
theorem tensorFunctor_quasiIso {Z Z' : CochainComplex (ModuleCat.{u} A) ℤ} (f : Z ⟶ Z') [QuasiIso f] :
    QuasiIso (Q.tensorFunctor.map f) :=
  BimoduleComplexTensor.totalFunctor_quasiIso k S A Q.complex Q.degrees Q.strictMono f

variable [HasDerivedCategory.{u+1} (ModuleCat.{u} A)] [HasDerivedCategory.{u+1} (ModuleCat.{u} S)]

def derivedTensor : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  BimoduleComplexTensor.derivedTotal k S A Q.complex Q.degrees Q.strictMono

def comparison : DerivedCategory.Q ⋙ Q.derivedTensor ≅ Q.tensorFunctor ⋙ DerivedCategory.Q :=
  BimoduleComplexTensor.derivedTotalComparison k S A Q.complex Q.degrees Q.strictMono
end FiniteProjectiveBimoduleComplex

/-- 配有具体有界右投射解消的普通双模。 -/
structure BoundedBimoduleResolution (k S A : Type u) [Field k] [Ring S] [Ring A]
    [Algebra k S] [Algebra k A] (M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)) extends FiniteProjectiveBimoduleComplex k S A where
  augmentation : complex ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj M
  augmentation_quasiIso : QuasiIso augmentation

namespace BoundedBimoduleResolution
variable {k S A : Type u} [Field k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
variable {M : ModuleCat.{u} (S ⊗[k] Aᵐᵒᵖ)} (Q : BoundedBimoduleResolution k S A M)
variable (B N : Type u) [Ring B] [Algebra k B]
variable [AddCommGroup N] [Module k N] [Module A N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
local instance : SMulCommClass Bᵐᵒᵖ A N := ⟨fun b a n => (smul_comm a b n).symm⟩
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (S ⊗[k] Bᵐᵒᵖ))]

/-- 经解消得到的普通张量积对象，位于保留两个外侧作用的内置导出范畴中。
解消、相应的拟同构、有限支撑及右投射性均是 Q 的字段。 -/
def tensorOrdinary : DerivedCategory (ModuleCat.{u} (S ⊗[k] Bᵐᵒᵖ)) :=
  DerivedCategory.Q.obj (((bimoduleTensorFunctor k S A Bᵐᵒᵖ N).mapHomologicalComplex (.up ℤ)).obj Q.complex)
end BoundedBimoduleResolution
end LittleFinitistic

end

end OAI
