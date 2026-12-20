import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.UniversalBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 分类的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.ClassificationTransport

noncomputable section

/-! 用等式改写环境参数时，由相对族给出的唯一分类保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem hilbertClassifier_existsUnique_of_eq
    {S : Scheme.{u}} {T M M' : Over S} {n : ℕ} {P : Polynomial ℚ}
    (hM : M = M') (U : RelativeProjective.Families.RelativeProjectiveHilbertFamily M'.left n P)
    (F : RelativeProjective.Families.RelativeProjectiveHilbertFamily T.left n P)
    (h : ∃! g : T ⟶ M', U.pullback g.left = F) :
    ∃! g : T ⟶ M,
      (Eq.mpr (congrArg (fun Z : Over S => RelativeProjective.Families.RelativeProjectiveHilbertFamily Z.left n P) hM) U).pullback g.left = F := by
  subst M'
  exact h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Hilbert.ClassificationTransport
