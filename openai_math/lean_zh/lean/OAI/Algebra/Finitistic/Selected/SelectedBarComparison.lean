import OAI.Algebra.Finitistic.Selected.SelectedBarBimodule
import OAI.Algebra.Finitistic.Bar.BarBimoduleCongruence
import OAI.Algebra.Finitistic.Bimodule.BimoduleResolutionBarAPI
import OAI.Algebra.Finitistic.Selected.SelectedBarStart
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.SelectedBarComparison
open SelectedOrdinaryAlgebra SelectedBarBimodule
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 固定的具体解消满足原生构造与 bar 构造的一般比较所需的全部前提。 -/
def resolution := BimoduleTotal.ofNonpositiveResolution
  SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
  SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
  (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded

/-- 与具体的 Q_X 作张量积的原生有限区间表示。
它与通常的总复形表示之间的比较另行证明。 -/
abbrev native := resolution.data.derived

/-- 与具体的 Q_X 作张量积的原生构造，自然同构于通过 bar 解消与原来的 X
 作导出张量积的构造，无须再假设增广映射或作用满足额外条件。 -/
def naturalIso : DerivedBar.chainToIntegerDerived D ⋙ native ≅
    DerivedBar.derivedTensor ℂ D X ⋙ DerivedBar.chainToIntegerDerived D :=
  BimoduleTotal.nonpositiveResolutionBarIso
    SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
    SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
    (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded ≪≫
  isoWhiskerRight (DerivedBar.BimoduleTensor.derivedTensorCongr ℂ D leftEquiv right_action)
    (DerivedBar.chainToIntegerDerived D)

/-- 在单项复形上，原生构造的每次迭代都对应于用原来的 X 作 bar 导出张量积的相应迭代。 -/
def powerIso (N : ModuleCat.{0} D) (r : ℕ) :
    (native.obj^[r]) (DerivedCategory.Q.obj (BimoduleTotal.singleInput D N)) ≅
      DerivedBar.IterateSupport.object ℂ D X N r :=
  BimoduleTotal.nonpositiveResolutionPowerIso
    SelectedOrdinaryResolution.complex SelectedOrdinaryResolution.target length
    SelectedOrdinaryResolution.augmentation SelectedOrdinaryResolution.augmentation_quasiIso
    (fun n => SelectedOrdinaryResolution.right_projective n) SelectedOrdinaryResolution.bounded N r ≪≫
  (DerivedBar.integerDerivedIterateIndexedIso D ℂ comparisonX N r).symm ≪≫
  (DerivedBar.chainToIntegerDerived D).mapIso
    ((DerivedBar.BimoduleTensor.derivedIterateCongr ℂ D leftEquiv right_action r).app
      ((DerivedBar.chainQ D).obj ((ChainComplex.single₀ (ModuleCat D)).obj N)))
end LittleFinitistic.SelectedBarComparison

end

end OAI
