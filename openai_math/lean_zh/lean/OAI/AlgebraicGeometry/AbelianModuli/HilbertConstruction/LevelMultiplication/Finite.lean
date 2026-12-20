import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.Unramified
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.UnramifiedQuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构对应的倍乘态射是有限的，无须假设有极化。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {g n : ℕ} (A : Abelian.Schemes.AbelianScheme g S)

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_isFinite (level : A.FullLevel n) :
    IsFinite (A.multiplication n).left := by
  have := A.fullLevel_multiplication_formallyUnramified level
  have := UnramifiedQuasiFinite.locallyQuasiFinite_of_unramified (A.multiplication n).left
  exact IsFinite.of_isProper_of_locallyQuasiFinite (A.multiplication n).left

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
