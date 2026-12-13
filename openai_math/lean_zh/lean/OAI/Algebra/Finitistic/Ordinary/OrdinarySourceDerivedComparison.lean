import OAI.Algebra.Finitistic.Ordinary.OrdinarySourceResolutionModels
import OAI.Algebra.Finitistic.Ordinary.OrdinaryDerivedSquareComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory Limits
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))

section Bimodule
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (Enveloping k B))]

/-- 在真正的 B-双模的内置导出范畴中，对原文经过解消的 T 与 O 的张量积作比较。
其左操作数包括具体的有界右 BC-投射解消及到 T 的增广映射。 -/
def resolvedBimoduleComparison :
    (TensorResolution.resolutionModel k B l).tensorOrdinary B (BimoduleO P a l) ≅
      DerivedCategory.Q.obj (P⟦b⟧) :=
  DerivedCategory.Q.mapIso (genuineSourceShiftComparison P a l b hb hP)
end Bimodule

variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- 原文的内置导出范畴中的平方，其中两个张量积函子均与各自已验证的全支撑模型相联系。 -/
def resolvedSquareComparison (Z : CochainComplex (ModuleCat.{u} B) ℤ) :
    (XResolution.resolutionModel P a l).toFiniteProjectiveBimoduleComplex.derivedTensor.obj
      ((XResolution.resolutionModel P a l).toFiniteProjectiveBimoduleComplex.derivedTensor.obj
        ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj (DerivedCategory.Q.obj Z))) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      ((shiftedResolutionModel P a l b hb hP).derivedTensor.obj (DerivedCategory.Q.obj Z)) :=
  XResolution.derivedSquareComparison P a l b hb hP Z
end LittleFinitistic.OrdinarySimulation

end

end OAI
