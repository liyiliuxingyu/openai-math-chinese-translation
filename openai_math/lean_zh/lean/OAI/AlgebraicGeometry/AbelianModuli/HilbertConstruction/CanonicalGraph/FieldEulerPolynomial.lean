import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.LineBundleEulerPolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.FieldProjectivity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 域上的欧拉多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 利用已证的图像丛丰沛性的下降，在每个域上都能得到原图像丛的欧拉示性数序列所对应的多项式。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_eulerPolynomial_exists_overField
    {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K))) :
    ∃ P : Polynomial ℚ, ∀ m : ℕ,
      P.eval (m : ℚ) = (CohomologyEulerCharacteristic.coefficientEulerCharacteristic A.abelian.scheme.hom
        (A.graphBundle.tensorPower m).sheaf : ℚ) := by
  obtain ⟨E⟩ := A.graphBundle_isAmple_overField.exists_powerProjectiveEmbedding
    A.abelian.scheme.hom
  exact E.lineBundle_eulerPolynomial A.abelian.scheme.hom A.graphBundle

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
