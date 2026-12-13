import OAI.Algebra.Finitistic.Bar.DerivedCountCoproduct
import OAI.Algebra.Finitistic.Bar.TensorModel
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits TensorProduct TrivSqZeroExt
open scoped TensorProduct DirectSum
noncomputable section
namespace DerivedBar.ParityBridge
universe u
variable (k D X : Type u) [Field k] [Ring D] [Algebra k D]
  [AddCommGroup X] [Module k X] [Module D X] [Module Dᵐᵒᵖ X]
  [SMulCommClass D Dᵐᵒᵖ X] [IsScalarTower k D X] [IsScalarTower k Dᵐᵒᵖ X]
local instance (V : ModuleCat D) : Module k V := BimoduleTensor.scalarModule k D V
local instance (V : ModuleCat D) : IsScalarTower k D V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
variable (N : ModuleCat D)
local notation "A" => TrivSqZeroExt D X
local notation "Z" => Functor.obj (ChainComplex.single₀ (ModuleCat D)) N
local instance : Module A N := inflatedModule D X N
local instance : IsScalarTower k A N := IsScalarTower.of_algebraMap_smul
    (fun a v => IsScalarTower.algebraMap_smul D a v)
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} D) :=
  HasDerivedCategory.standard (ModuleCat.{u} D)
local notation "S" => SquareZero.twoSidedWeightComplex k D X N (inflated_ideal_zero D X N)

/-- 有限次导出张量积迭代经移位后构成的具体离散图式。 -/
def shiftedIterateDiagram : Discrete ℕ ⥤ DerivedCategory (ModuleCat.{u} D) :=
  Discrete.functor (fun r : ℕ =>
    ((chainToIntegerDerived D).obj
      ((derivedTensorIterate k D X r).obj ((chainQ D).obj Z)))⟦(r:ℤ)⟧)

def shiftedIterateCountIso : shiftedIterateDiagram k D X N ≅
    Discrete.functor S ⋙ integerQ D :=
  Discrete.natIso (fun r => derivedIterateWeightShiftIso k D X N r.as)

def shiftedIterateCocone : Cocone (shiftedIterateDiagram k D X N) :=
  (Cocone.precompose (shiftedIterateCountIso k D X N).hom).obj
    ((integerQ D).mapCocone (directSumComplexCocone D S))

/-- 移位后的迭代满足导出余积泛性质中的存在性和唯一性，
无须预先假定核心分裂定理。 -/
def shiftedIterateIsColimit : IsColimit (shiftedIterateCocone k D X N) :=
  (IsColimit.precomposeHomEquiv (shiftedIterateCountIso k D X N) _).symm
    (derivedCountCoproductIsColimit k D X N (inflated_ideal_zero D X N))

instance hasColimitShiftedIterates : HasColimit (shiftedIterateDiagram k D X N) :=
  ⟨⟨_, shiftedIterateIsColimit k D X N⟩⟩

/-- 原稿的 prop:bar-splitting、eq:bar-splitting。在整数分次导出范畴中，
D 与已验证的自由 A-bar 解消的平衡张量积
同构于各 (F^r N)[r] 的余积。 -/
def derivedBarSplitting :
    (integerQ D).obj (tensorBarComplex k A D N (fstHom k D X)) ≅
      colimit (shiftedIterateDiagram k D X N) :=
  (integerQ D).mapIso (SquareZero.tensorCountSplitting k D X N
    (inflated_ideal_zero D X N)) ≪≫
  (shiftedIterateIsColimit k D X N).coconePointUniqueUpToIso
    (colimit.isColimit (shiftedIterateDiagram k D X N))
end DerivedBar.ParityBridge

end

end OAI
