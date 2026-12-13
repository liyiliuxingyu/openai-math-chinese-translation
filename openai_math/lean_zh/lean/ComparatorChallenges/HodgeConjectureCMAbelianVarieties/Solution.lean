import OAI.AlgebraicGeometry.HodgeConjecture.MainSubmission
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 具有复乘的阿贝尔簇的 Hodge 猜想 -/

namespace HodgeCM

open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open CategoryTheory AlgebraicGeometry OAI.AlgebraicGeometry.ComplexPoint

/-- 具有复乘的阿贝尔簇上的有理 Hodge 类都是代数的。 -/
theorem hodge_conjecture_for_cm_abelian_varieties
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] [GrpObj X]
    (hCM : OAI.AlgebraicGeometry.ComplexMultiplication.Definitions.HasComplexMultiplication X) (p : ℕ) :
    Hdg^p(X; ℚ) ≤ OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p :=
  OAI.AlgebraicGeometry.HodgeConjecture.MainSolution.hodge_conjecture_for_cm_abelian_varieties X hCM p

end HodgeCM
