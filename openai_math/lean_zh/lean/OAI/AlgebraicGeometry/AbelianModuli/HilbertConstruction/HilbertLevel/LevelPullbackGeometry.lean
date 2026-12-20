import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.HilbertLevel.PullbackParameter
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.QuasiProjectiveFiberProducts
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 层结构拉回的几何 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.HilbertLevel.LevelPullbackGeometry.HilbertLevelPullback

noncomputable section

/-! 将有界满层结构 Hilbert 参数拉回到一张
拟射影坐标图上，所得参数具有实际的拟射影表示。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

variable (S : Scheme.{u}) [IsNoetherian S] (n : ℕ) (P : Polynomial ℚ)
    (g : ℕ) (Pm Pi : Polynomial ℚ) (N : ℕ) [NeZero N]
    (Z : Over S) (c : Z ⟶ Hilbert.ParameterScheme.hilbertParameterScheme S n P)

def quasiProjective (Q : Projective.ProjectivePresentations.QuasiProjectivePresentation Z) :
    Projective.ProjectivePresentations.QuasiProjectivePresentation (PullbackParameter.HilbertLevelPullback.parameter S n P g Pm Pi N Z c) := by
  letI : IsSeparated (Hilbert.ParameterScheme.hilbertParameterScheme S n P).hom :=
    (Hilbert.ParameterScheme.hilbertParameterQuasiProjectivePresentation S n P).separated
  exact Q.fiberProduct (FixedDimension.LevelParameters.fixedDimensionHilbertFullLevelQuasiProjectivePresentation S n P g Pm Pi N)
    c (PullbackParameter.HilbertLevelPullback.forget S n P g Pm Pi N)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.HilbertLevel.LevelPullbackGeometry.HilbertLevelPullback
