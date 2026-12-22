import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.FieldProjectivity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 剩余域纤维上的丰沛性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ResidueFiberAmpleness.PolarizedAbelianWithLevel

noncomputable section

/-! 极化阿贝尔族的典范图像丛在原基底的
每个剩余域纤维上都是丰沛的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem graphBundle_isAmple_residueFiber
    {S : Scheme.{u}} {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (x : S) :
    (A.graphBundle.pullback (A.abelian.scheme.hom.fiberι x)).IsAmple :=
  (A.pullback (S.fromSpecResidueField x)).graphBundle_isAmple_overField.of_iso
    (A.graphBundle_baseChangeIso (S.fromSpecResidueField x))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ResidueFiberAmpleness.PolarizedAbelianWithLevel
