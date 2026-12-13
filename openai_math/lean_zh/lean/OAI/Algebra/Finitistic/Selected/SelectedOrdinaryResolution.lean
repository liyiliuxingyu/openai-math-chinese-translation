import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryAlgebra
import OAI.Algebra.Finitistic.Ordinary.OrdinaryXDerivedTensor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedOrdinaryResolution
open SelectedOrdinaryAlgebra

/-- 原构造中固定使用的那个 D-双模解消 Q_X。 -/
abbrev complex := OrdinarySimulation.XResolution.complex SelectedRectification.bimodule a length
abbrev target := OrdinarySimulation.XResolution.ordinaryXObject SelectedRectification.bimodule a length
abbrev augmentation := OrdinarySimulation.XResolution.augmentationToX
  SelectedRectification.bimodule a length

theorem augmentation_quasiIso : QuasiIso augmentation :=
  OrdinarySimulation.XResolution.augmentationToX_quasiIso SelectedRectification.bimodule a length

theorem right_projective (n : ℤ) : Module.Projective Dᵐᵒᵖ
    (BimoduleCoefficients ℂ D D (complex.X n)) :=
  OrdinarySimulation.XResolution.right_projective SelectedRectification.bimodule a length n

theorem bounded (n : ℤ) (hn : n < -(length : ℤ) ∨ 0 < n) : IsZero (complex.X n) :=
  OrdinarySimulation.XResolution.vanishes SelectedRectification.bimodule a length n hn

local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 利用有界且在右侧投射的 Q_X 作张量积，并保留左 D-作用。 -/
abbrev derived := OrdinarySimulation.XResolution.derivedTensor SelectedRectification.bimodule a length
abbrev comparison := OrdinarySimulation.XResolution.derivedTensorComparison
  SelectedRectification.bimodule a length
end LittleFinitistic.SelectedOrdinaryResolution

end

end OAI
