import OAI.Algebra.Finitistic.Bimodule.BoundedBimoduleDerived
import OAI.Algebra.Finitistic.Bimodule.BimoduleLeftNaturality
import OAI.Algebra.Finitistic.Bar.IntegerDerivedMultibar
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} (data : BoundedProjective k B P)

abbrev integerTotalFunctor := DerivedBar.integerExtension B ⋙
  functor k B P data.degrees (intervalDegrees_strictMono data.lower data.upper) ⋙ DerivedCategory.Q

/-- 先取原有的 bar 增广，再施加固定的有限双模总复形构造。 -/
def barInputAugmentation : DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data ⟶
    integerTotalFunctor data :=
  Functor.whiskerRight (DerivedBar.barTotalAugmentationNat k B) (integerTotalFunctor data)

/-- 对每个链复形输入，实际锯齿形比较图中的左侧映射都可逆。 -/
instance barInputAugmentation_isIso : IsIso (barInputAugmentation data) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let : ∀ i, Module.Projective Bᵐᵒᵖ
      (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  let ε := (DerivedBar.integerExtension B).map (DerivedBar.barTotalAugmentation k B Z)
  have : QuasiIso ε := inferInstanceAs (QuasiIso
    (HomologicalComplex.extendMap (DerivedBar.barTotalAugmentation k B Z)
      ComplexShape.embeddingDownNat))
  have := totalMap_quasiIso k B P data.degrees
    (intervalDegrees_strictMono data.lower data.upper) ε
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (totalMap k B P data.degrees (intervalDegrees_strictMono data.lower data.upper) ε)))

/-- 延拓到整数指标后，用实际的投射 bar 解消计算原生
导出张量积，无须对输入的各项作任何假设。 -/
def nativeBarResolutionIso : DerivedBar.integerQ B ⋙ data.derived ≅
    DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedBar.integerExtension B) data.comparison ≪≫
    (asIso (barInputAugmentation data)).symm

/-- 利用原生的链复形局部化包含函子写出同一比较。 -/
def nativeChainBarResolutionIso :
    DerivedBar.chainQ B ⋙ (DerivedBar.chainToIntegerDerived B ⋙ data.derived) ≅
      DerivedBar.barTotalFunctor k B ⋙ integerTotalFunctor data :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedBar.chainToIntegerDerivedIso B) data.derived ≪≫
    nativeBarResolutionIso data
end LittleFinitistic.BimoduleTotal

end

end OAI
