import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Multiplication.DiagonalPullback
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.DiagonalComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 非分歧性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构使以其水平数为倍数的倍乘态射在每个基底上都非分歧。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits

universe u

variable {S : Scheme.{u}} {g n : ℕ} (A : Abelian.Schemes.AbelianScheme g S)

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_formallyUnramified (level : A.FullLevel n) :
    FormallyUnramified (A.multiplication n).left := by
  have H := (A.multiplicationDifference_isPullback n).map (Over.forget S)
  have hz : IsOpenImmersion (A.torsionZeroSection n).left :=
    A.torsionZeroSection_isOpenImmersion level
  have : IsOpenImmersion (pullback.diagonal (A.multiplication n)).left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) H hz
  exact HilbertConstruction.Over.DiagonalComparison.formallyUnramified_of_overDiagonal (A.multiplication n)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
