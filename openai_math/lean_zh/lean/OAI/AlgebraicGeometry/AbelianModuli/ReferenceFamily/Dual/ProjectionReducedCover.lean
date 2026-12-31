import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.InfinitesimalTranslation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 投影的约化覆盖 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProjectionReducedCover

noncomputable section

/-! 原对偶数乘积投影的约化覆盖就是原覆盖本身。
由此，平移标架的系数和线丛的对数上闭链
定义在同一批实际开集上。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

variable (X : Over Foundations.Scheme.ProjectiveSpace.complexBase)

theorem dualProjectionReducedOpen (U : X.left.Opens) :
    (RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left ⁻¹ᵁ ((snd (LieRanks.dualNumberTest ℂ) X).left ⁻¹ᵁ U) = U := by
  have h := congrArg Over.Hom.left (ReductionOpens.dualBaseChangeReduction_projection X)
  change ((RepresentationTheory.Theta.Geometric.Dual.BaseChangeReduction.dualBaseChangeReduction X).left ≫ (snd (LieRanks.dualNumberTest ℂ) X).left) ⁻¹ᵁ U = U
  exact congrArg (fun f : X.left ⟶ X.left => f ⁻¹ᵁ U) h

theorem dualProjectionReducedCover {I : Type} (U : I → X.left.Opens) :
    CechCoefficient.dualReducedCechCover X (fun i => (snd (LieRanks.dualNumberTest ℂ) X).left ⁻¹ᵁ U i) = U := by
  funext i
  exact dualProjectionReducedOpen X (U i)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProjectionReducedCover
