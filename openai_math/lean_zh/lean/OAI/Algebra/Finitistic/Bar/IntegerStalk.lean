import OAI.Algebra.Finitistic.Bar.IntegerDerivedMultibar
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace DerivedBar
universe u
variable (D : Type u) [Ring D]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)

/-- 原非负次单项复形映到整数分次导出范畴中的实际单项复形。 -/
def integerStalkIso (N : ModuleCat.{u} D) :
    (integerQ D).obj ((ChainComplex.single₀ (ModuleCat D)).obj N) ≅
      (DerivedCategory.singleFunctor (ModuleCat D) 0).obj N :=
  DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso
    ComplexShape.embeddingDownNat N 0 0 rfl) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat D) 0).app N).symm
end DerivedBar

end

end OAI
