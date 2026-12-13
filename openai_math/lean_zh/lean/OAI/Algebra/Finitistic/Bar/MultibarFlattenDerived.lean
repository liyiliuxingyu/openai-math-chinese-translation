import OAI.Algebra.Finitistic.Bar.RecursiveTotalDifferential
import OAI.Algebra.Finitistic.Bar.BarAdditive
import OAI.Algebra.Finitistic.Bar.TotalBarDerived
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory
noncomputable section
namespace DerivedBar
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local notation "c" => ComplexShape.down ℕ

/-- 双边 X-bar 构成的实际序列，最后接一个首部自由 D-bar。 -/
def leadingBarSequence (r j : ℕ) :
    ModuleCat.{u} D ⥤ ChainComplex (ModuleCat.{u} D) ℕ :=
  if j<r then BimoduleTensor.twoSidedBarFunctor k D X else barFunctor k D

instance leadingBarSequence_additive (r j : ℕ) :
    (leadingBarSequence k D X r j).Additive := by
  unfold leadingBarSequence
  split <;> infer_instance

variable (Z : ChainComplex (ModuleCat.{u} D) ℕ)

/-- 在最后的 D-bar 之前，实际构造的递归复形一致。 -/
theorem leadingBarSequence_prefix (r n : ℕ) (h : n≤r) :
    RecursiveTotal.iter (leadingBarSequence k D X r) Z n = explicitMultibar k D X n Z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n<r := by omega
    simp only [RecursiveTotal.iter, RecursiveTotal.bicomplex, leadingBarSequence,
      ite_eq_left hn, ih (by omega), explicitMultibar,
      BimoduleTensor.explicitBarTotal, BimoduleTensor.twoSidedBarBicomplex]

/-- 最终的递归总复形正是原稿中的首部 D-bar 复形。 -/
theorem leadingBarSequence_total (r : ℕ) :
    RecursiveTotal.iter (leadingBarSequence k D X r) Z (r+1) =
      barTotal k D (explicitMultibar k D X r Z) := by
  simp only [RecursiveTotal.iter, RecursiveTotal.bicomplex, leadingBarSequence,
    lt_self_iff_false, ite_false, leadingBarSequence_prefix k D X Z r r le_rfl,
    barTotal, barBicomplex]

/-- 具体的有限直和，配备独立递归定义的 bar
面映射。此定义未使用计数微分或导出比较映射。 -/
def flatLeadingMultibar (r : ℕ) : ChainComplex (ModuleCat.{u} D) ℕ :=
  RecursiveTotal.flatComplex (leadingBarSequence k D X r) Z (r+1)

/-- 将分配律应用于所有递归 X-bar 及首部 D-bar 总复形所得的链同构。 -/
def flatLeadingMultibarIso (r : ℕ) : flatLeadingMultibar k D X Z r ≅
    barTotal k D (explicitMultibar k D X r Z) :=
  RecursiveTotal.flattenChainIso (leadingBarSequence k D X r) Z (r+1) ≪≫
    eqToIso (leadingBarSequence_total k D X Z r)

/-- 展平后的复形表示所构造的左导出张量积的实际有限次
迭代。这里用到了先前已证的导出泛性质。 -/
def derivedIterateFlatIso (r : ℕ) :
    (derivedTensorIterate k D X r).obj ((chainQ D).obj Z) ≅
      (chainQ D).obj (flatLeadingMultibar k D X Z r) :=
  derivedIterateLeadingBarIso k D X Z r ≪≫
    (chainQ D).mapIso (flatLeadingMultibarIso k D X Z r).symm
end DerivedBar

end

end OAI
