import OAI.Algebra.Finitistic.Bimodule.BimoduleBarComparisonMap
import OAI.Algebra.Finitistic.Bimodule.BimoduleAugmentationQuasiIso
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

/-- 原有增广在实际的自由 bar 解消上求值后，
在以整数为指标的导出范畴中成为同构。 -/
instance resolvedTensorAugmentation_isIso : IsIso
    (whiskerLeft (DerivedBar.barTotalFunctor k B)
      (whiskerLeft (DerivedBar.integerExtension B)
        (whiskerRight res.tensorAugmentation DerivedCategory.Q))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  let : ∀ n, Projective ((DerivedBar.barTotal k B Z).X n) :=
    DerivedBar.barTotal_projective k B Z
  let Z' := (DerivedBar.integerExtension B).obj (DerivedBar.barTotal k B Z)
  have : ∀ n, Projective (Z'.X n) := by
    intro n
    exact inferInstanceAs (Projective
      (((DerivedBar.barTotal k B Z).extend ComplexShape.embeddingDownNat).X n))
  have := augmentation_total_quasiIso res Z'
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map
    (leftTotalMap res.augmentation Z' res.data.degrees
      (intervalDegrees_strictMono res.data.lower res.data.upper))))

instance augmentationComparisonOnChains_isIso :
    IsIso (augmentationComparisonOnChains res i₀ hi₀) := by
  unfold augmentationComparisonOnChains
  infer_instance

/-- 施加 chainToIntegerDerived 后，利用实际的有界右投射双模解消
定义的原生 D(B-Mod) 张量积，与 DerivedBar 中实际的局部化张量积
自然同构。两端的外部模作用均予保留。 -/
def nativeBarIso :
    DerivedBar.chainToIntegerDerived B ⋙ res.data.derived ≅
      DerivedBar.derivedTensor k B (barModule (X := X)) ⋙ DerivedBar.chainToIntegerDerived B :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedBar.chainQ B)
    (DerivedBar.chainQuasiIso B) (DerivedCategory (ModuleCat.{u} B))).preimageIso
      (asIso (augmentationComparisonOnChains res i₀ hi₀))

/-- 这一同构恰好使用原增广所诱导的映射。 -/
theorem nativeBarIso_hom : (nativeBarIso res i₀ hi₀).hom = augmentationComparison res i₀ hi₀ := rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
