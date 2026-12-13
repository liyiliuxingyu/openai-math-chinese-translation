import OAI.Algebra.Finitistic.Ordinary.OrdinarySourceDerivedComparison
import Mathlib.Logic.Function.Iterate
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace LittleFinitistic.OrdinarySimulation.XResolution
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable (P : CochainComplex (ModuleCat.{u} (Enveloping k B)) ℤ) (a : ℤ) (l : ℕ)
variable (b : ℤ) (hb : a+(l:ℤ)=b)
variable (hP : ∀ n : ℤ, n < a ∨ b < n → Limits.IsZero (P.X n))
variable [∀ n, Module.Projective Bᵐᵒᵖ ((underlyingRightComplex P).X n)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} (AlgebraD k l B))]

/-- 利用 Q 的本质满射性，在每个原生导出对象上给出实际的通常平方。 -/
def derivedSquareObject (Y : DerivedCategory (ModuleCat.{u} B)) :
    (derivedTensor P a l).obj ((derivedTensor P a l).obj
      ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj Y)) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      ((shiftedDerivedTensor P b l).obj Y) :=
  let e := DerivedCategory.Q.objObjPreimageIso Y
  (derivedTensor P a l).mapIso ((derivedTensor P a l).mapIso
    ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).mapIso e.symm)) ≪≫
  derivedSquareComparison P a l b hb hP (DerivedCategory.Q.objPreimage Y) ≪≫
  (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).mapIso
    ((shiftedDerivedTensor P b l).mapIso e)

/-- 每个偶数次迭代都是相应的实际 P[b] 张量迭代在第一块上的膨胀。 -/
def derivedEvenIterate (n : ℕ) (Y : DerivedCategory (ModuleCat.{u} B)) :
    ((derivedTensor P a l).obj)^[2*n]
      ((BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj Y) ≅
    (BlockModule.derivedFirst B (B ⊗[k] ChainAlgebra k l)).obj
      (((shiftedDerivedTensor P b l).obj)^[n] Y) := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih =>
    have hn : 2*(n+1) = (2*n+1)+1 := by omega
    rw [hn,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (derivedTensor P a l).mapIso ((derivedTensor P a l).mapIso ih) ≪≫
      derivedSquareObject P a l b hb hP (((shiftedDerivedTensor P b l).obj)^[n] Y)
end LittleFinitistic.OrdinarySimulation.XResolution

end

end OAI
