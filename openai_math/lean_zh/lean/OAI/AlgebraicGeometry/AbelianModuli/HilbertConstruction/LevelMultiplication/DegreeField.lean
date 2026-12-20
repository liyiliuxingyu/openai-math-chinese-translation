import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.FieldSurjectivity
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域上的次数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在域上，满水平结构对应的倍乘态射的次数等于其挠子概形的秩。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {K : Type u} [Field K] {g n : ℕ}
variable (A : Abelian.Schemes.AbelianScheme g (Spec (.of K)))

theorem Abelian.Schemes.AbelianScheme.fullLevel_multiplication_finrank_overField (level : A.FullLevel n)
    (x : A.scheme.left) (k : Spec (.of K)) :
    (A.multiplication n).left.finrank x = (A.torsionScheme n).hom.finrank k := by
  have := A.connected_overField
  have := A.fullLevel_multiplication_etale level
  have := A.fullLevel_multiplication_isFinite level
  exact ((A.multiplication n).left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace
    x (η[A.scheme].left k)).trans
    (Scheme.Hom.finrank_pullback_snd (A.multiplication n).left η[A.scheme].left k).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
