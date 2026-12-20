import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.ParameterScheme
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.Presentation.NativeHilbertAbelianLift

noncomputable section

/-! 使用原泛 Hilbert 族作为闭子族的具体嵌入，
给出该族的射影表示。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable (S : Scheme.{u}) (n : ℕ) (H : Polynomial ℚ)

def presentation : Projective.ProjectivePresentations.ProjectivePresentation (Hilbert.ParameterScheme.hilbertUniversalFamily S n H).family.scheme :=
  ⟨n, (Hilbert.ParameterScheme.hilbertUniversalFamily S n H).family.inclusion, inferInstance⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.Presentation.NativeHilbertAbelianLift
