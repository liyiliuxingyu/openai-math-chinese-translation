import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EqualDimensionEtaleSchemes
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.Finite
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平展性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构对应的倍乘态射在任意基底上都是有限平展的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g n : ℕ} (A : Abelian.Schemes.AbelianScheme g S)

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_etale (level : A.FullLevel n) : Etale (A.multiplication n).left := by
  have := A.fullLevel_multiplication_formallyUnramified level
  have : SmoothOfRelativeDimension g ((A.multiplication n).left ≫ A.scheme.hom) := by
    rw [(A.multiplication n).w]
    infer_instance
  exact EqualDimensionEtaleSchemes.etale_of_smooth_equal_dimension (A.multiplication n).left A.scheme.hom g

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
