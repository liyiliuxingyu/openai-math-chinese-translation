import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.Scalars
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标量作用下的截面取值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ScalarSectionValues

noncomputable section

/-! 实际正则截面在标量拉回下的取值使用
对偶数系数环上原有的标量自同态。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

theorem dualGlobalSectionValue_scalar {X : Scheme.{0}} (c : ℂ)
    (p : Spec (.of (DualNumber ℂ)) ⟶ X) (s : Γ(X, ⊤)) :
    RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue ((LieRanks.dualNumberScalar ℂ c).left ≫ p) s =
      LieRanks.dualNumberScale ℂ c (RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue p s) :=
  (RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue_pullback (LieRanks.dualNumberScalar ℂ c).left p s).trans
    (RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue_spec (LieRanks.dualNumberScale ℂ c).toRingHom (p.appTop s))

theorem dualConstantPoint_scalar_section (X : Over Foundations.Scheme.ProjectiveSpace.complexBase) (c : ℂ) (p : ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X)
    (s : Γ((LieRanks.dualNumberTest ℂ ⊗ X).left, ⊤)) :
    RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue (RepresentationTheory.Theta.Geometric.Dual.AffineBaseChangeChart.dualConstantPoint X p).left ((Scalars.dualFamilyScalar X c).left.appTop s) =
      LieRanks.dualNumberScale ℂ c (RepresentationTheory.Theta.Geometric.Dual.SectionEvaluation.dualGlobalSectionValue (RepresentationTheory.Theta.Geometric.Dual.AffineBaseChangeChart.dualConstantPoint X p).left s) :=
  (SectionValueTransport.dualSectionValue_transport (RepresentationTheory.Theta.Geometric.Dual.AffineBaseChangeChart.dualConstantPoint X p).left (Scalars.dualFamilyScalar X c).left
    ((LieRanks.dualNumberScalar ℂ c).left ≫ (RepresentationTheory.Theta.Geometric.Dual.AffineBaseChangeChart.dualConstantPoint X p).left)
    (congrArg (fun f : LieRanks.dualNumberTest ℂ ⟶ LieRanks.dualNumberTest ℂ ⊗ X => f.left) (Scalars.dualConstantPoint_scalar X c p)) s).trans
      (dualGlobalSectionValue_scalar c (RepresentationTheory.Theta.Geometric.Dual.AffineBaseChangeChart.dualConstantPoint X p).left s)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ScalarSectionValues
