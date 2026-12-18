import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.LineBundleEulerPolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Ampleness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 欧拉多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 原典范图像丛的多项式性，其中射影模型及由截面生成的因子由已证的丰沛性构造。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_eulerPolynomial_exists
    {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K))) :
    ∃ P : Polynomial ℚ, ∀ m : ℕ,
      P.eval (m : ℚ) = (CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.abelian.scheme.hom
        (A.graphBundle.tensorPower m).sheaf : ℚ) := by
  obtain ⟨E⟩ := A.graphBundle_isAmple_overAlgClosed.exists_powerProjectiveEmbedding
    A.abelian.scheme.hom
  exact E.lineBundle_eulerPolynomial A.abelian.scheme.hom A.graphBundle

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
