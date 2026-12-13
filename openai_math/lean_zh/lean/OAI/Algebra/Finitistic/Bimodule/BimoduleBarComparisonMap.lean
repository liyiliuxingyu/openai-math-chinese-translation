import OAI.Algebra.Finitistic.Bimodule.BimoduleStalkTotal
import OAI.Algebra.Finitistic.Bimodule.BimoduleBarTensorComparison
import OAI.Algebra.Finitistic.Localization.IntegerExtensionFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
local instance : HasDerivedCategory.{u+1} (ModuleCat.{u} B) :=
  HasDerivedCategory.standard (ModuleCat.{u} B)
variable {P : BiComplex k B} {X : ModuleCat.{u} (Enveloping k B)}
variable (res : AugmentedProjective k B P X)
variable (i₀ : Fin ((res.data.upper-res.data.lower).toNat+1)) (hi₀ : res.data.degrees i₀=0)

abbrev barModule := BimoduleBarComparison.Actions k B X
abbrev actualBarFunctor := DerivedBar.BimoduleTensor.tensorFunctor k B (barModule (X := X))

/-- 延拓后的链复形上的单项复形总构造与 DerivedBar 所用的张量积函子完全一致。 -/
def stalkChainIso : DerivedBar.integerExtension B ⋙
    functor k B (bimoduleStalk k B X) res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) ≅
    (actualBarFunctor (X := X)).mapHomologicalComplex (.down ℕ) ⋙ DerivedBar.integerExtension B :=
  isoWhiskerLeft (DerivedBar.integerExtension B)
    (stalkTotalIso k B X res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper) i₀ hi₀) ≪≫
  isoWhiskerLeft (DerivedBar.integerExtension B)
    (NatIso.mapHomologicalComplex (BimoduleBarComparison.tensorFunctorIso k B X) (.up ℤ)) ≪≫
  IntegerExtensionFunctor.naturalIso (actualBarFunctor (X := X))

def resolvedStalkIso :
    DerivedBar.barTotalFunctor k B ⋙ DerivedBar.integerExtension B ⋙
      functor k B (bimoduleStalk k B X) res.data.degrees
        (intervalDegrees_strictMono res.data.lower res.data.upper) ⋙ DerivedCategory.Q ≅
    DerivedBar.tensorTotalFunctor k B (barModule (X := X)) ⋙ DerivedBar.integerQ B :=
  isoWhiskerLeft (DerivedBar.barTotalFunctor k B)
    ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (stalkChainIso res i₀ hi₀) DerivedCategory.Q ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm

/-- 原生 bar 函子定义中的局部化比较，包含到整数指标的延拓。 -/
def actualBarResolutionIso :
    DerivedBar.chainQ B ⋙
      (DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B) ≅
    DerivedBar.tensorTotalFunctor k B (barModule (X := X)) ⋙ DerivedBar.integerQ B :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedBar.derivedTensorResolutionIso k B (barModule (X := X)))
      (DerivedBar.chainToIntegerDerived B) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (DerivedBar.tensorTotalFunctor k B (barModule (X := X)))
      (DerivedBar.chainToIntegerDerivedIso B)

/-- 在沿局部化下降之前，由实际双模增广诱导的具体比较映射。
其可逆性仍须通过有限总复形另行证明。 -/
def augmentationComparisonOnChains :
    DerivedBar.chainQ B ⋙ (DerivedBar.chainToIntegerDerived B ⋙ res.data.derived) ⟶
    DerivedBar.chainQ B ⋙
      (DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B) :=
  (nativeChainBarResolutionIso res.data).hom ≫
    whiskerLeft (DerivedBar.barTotalFunctor k B)
      (whiskerLeft (DerivedBar.integerExtension B)
        (whiskerRight res.tensorAugmentation DerivedCategory.Q)) ≫
    (resolvedStalkIso res i₀ hi₀).hom ≫
    (actualBarResolutionIso (X := X)).inv

/-- 具体的增广比较映射下降到链复形的实际局部化。
这里只构造映射，其同构性尚未证明。 -/
def augmentationComparison :
    DerivedBar.chainToIntegerDerived B ⋙ res.data.derived ⟶
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).preimage
      (augmentationComparisonOnChains res i₀ hi₀)

/-- 下降后保留原来的比较映射，无须另选无关的映射。 -/
theorem augmentationComparison_fac :
    whiskerLeft (DerivedBar.chainQ B) (augmentationComparison res i₀ hi₀) =
      augmentationComparisonOnChains res i₀ hi₀ :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).map_preimage _
end LittleFinitistic.BimoduleTotal

end

end OAI
