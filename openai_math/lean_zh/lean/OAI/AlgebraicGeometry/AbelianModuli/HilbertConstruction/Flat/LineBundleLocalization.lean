import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Localized.TensorComparison
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.BundleSectionBaseChange
import Mathlib.RingTheory.Flat.Localization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛的局部化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LineBundleLocalization

noncomputable section

/-! 将仿射基概形的系数环局部化会使线丛的整体截面相应地局部化。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S X Y P : Scheme.{u}} [IsAffine S] [IsAffine Y] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem localized_lineBundle_section_pullback
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (H : IsPullback a b f g) (L : Line.Bundles.LineBundle X) (T : Submonoid Γ(S, ⊤))
    [IsLocalization T (Affine.TensorSectionComparison.morphismGlobalAlgebra g)] :
    IsLocalizedModule T
      ((Coefficient.PullbackSectionMap.coefficientPullbackSectionPresheafMap a f.appTop.hom L.sheaf).app (.op ⊤)).hom := by
  have : Module.Flat Γ(S, ⊤) (Affine.TensorSectionComparison.morphismGlobalAlgebra g) :=
    IsLocalization.flat (Affine.TensorSectionComparison.morphismGlobalAlgebra g) T
  apply Localized.TensorComparison.isLocalizedModule_of_tensor_comparison (B := Affine.TensorSectionComparison.morphismGlobalAlgebra g) T
    ((Coefficient.PullbackSectionMap.coefficientPullbackSectionPresheafMap a f.appTop.hom L.sheaf).app (.op ⊤)).hom
    ((Cartesian.ModuleTensorComparison.baseChangeModuleTensorComparison H L.sheaf).app (.op ⊤)).hom
  · exact BundleSectionBaseChange.flat_lineBundleTensorComparison_bijective H L
  · exact Cartesian.ModuleTensorComparison.baseChangeModuleTensorComparison_one H L.sheaf ⊤

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LineBundleLocalization
