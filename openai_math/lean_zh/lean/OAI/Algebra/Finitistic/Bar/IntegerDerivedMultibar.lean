import OAI.Algebra.Finitistic.Bar.IndexedMultibarTotal
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]

/-- 选取 mathlib 已构造的局部化，无须假设存在导出范畴。 -/
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- 非负同调次数 n 对应于整数上链次数 -n，
正的上链次数处以零延拓。 -/
abbrev integerExtension : ChainComplex (ModuleCat.{u} D) ℕ ⥤
    CochainComplex (ModuleCat.{u} D) ℤ :=
  ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} D)

/-- 非负次链复形在整数分次导出范畴中对应的具体对象。 -/
def integerQ : ChainComplex (ModuleCat.{u} D) ℕ ⥤ DerivedCategory (ModuleCat.{u} D) :=
  integerExtension D ⋙ DerivedCategory.Q

theorem integerQ_inverts : (chainQuasiIso D).IsInvertedBy (integerQ D) := by
  intro Z W f hf
  have : QuasiIso f := hf
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat)))

/-- 从非负次链复形的局部化到整数分次上链导出范畴的
比较函子，由局部化的泛性质得到。 -/
def chainToIntegerDerived : chainDerived D ⥤ DerivedCategory (ModuleCat.{u} D) :=
  Localization.lift (integerQ D) (integerQ_inverts D) (chainQ D)

def chainToIntegerDerivedIso : chainQ D ⋙ chainToIntegerDerived D ≅ integerQ D :=
  Localization.fac (integerQ D) (integerQ_inverts D) (chainQ D)

/-- 整数分次构造下同调次数的精确比较。 -/
def integerExtensionHomologyIso (Z : ChainComplex (ModuleCat.{u} D) ℕ) (n : ℕ) :
    ((integerExtension D).obj Z).homology (-(n : ℤ)) ≅ Z.homology n :=
  Z.extendHomologyIso ComplexShape.embeddingDownNat rfl

variable (k X : Type u) [Field k] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
variable (N : ModuleCat.{u} D)
local notation "Z" => (Functor.obj (ChainComplex.single₀ (ModuleCat D)) N)

/-- 将已构造的有限次导出迭代视为整数分次上链导出范畴中的对象，
它由精确的带指标块复形表示。
这里未断言张量积函子能延拓到任意整数分次输入。 -/
def integerDerivedIterateIndexedIso (r : ℕ) :
    (chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj Z)) ≅
    DerivedCategory.Q.obj
      ((integerExtension D).obj (RecursiveTotal.indexedMultibar k D X N r)) :=
  (chainToIntegerDerived D).mapIso (RecursiveTotal.derivedIterateIndexedIso k D X N r) ≪≫
    (chainToIntegerDerivedIso D).app (RecursiveTotal.indexedMultibar k D X N r)

/-- 整个首部 bar 链同构在整数分次导出范畴中仍然成立。 -/
def integerIndexedLeadingIso (r : ℕ) :
    (integerQ D).obj (RecursiveTotal.indexedMultibar k D X N r) ≅
      (integerQ D).obj (barTotal k D (explicitMultibar k D X r Z)) :=
  (integerQ D).mapIso (RecursiveTotal.indexedLeadingIso k D X N r)
end DerivedBar

end

end OAI
