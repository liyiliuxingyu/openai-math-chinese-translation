import Mathlib.AlgebraicGeometry.Pullbacks
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 性质的比较 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.PropertyComparison

noncomputable section

/-! 在基变换下稳定的态射性质可等价地在任一具体笛卡儿模型上或在范畴拉回上检验。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem property_cartesian_iff_pullback (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {X Y S T : Scheme.{u}} (q : Y ⟶ X) (p : Y ⟶ T) (f : X ⟶ S) (c : T ⟶ S)
    (h : IsPullback q p f c) : P p ↔ P (pullback.snd f c) := by
  constructor
  · intro hp
    have hi : IsPullback h.isoPullback.inv (pullback.snd f c) p (𝟙 T) :=
      IsPullback.of_horiz_isIso ⟨h.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
    exact MorphismProperty.of_isPullback (P := P) hi hp
  · intro hp
    have hi : IsPullback h.isoPullback.hom p (pullback.snd f c) (𝟙 T) :=
      IsPullback.of_horiz_isIso ⟨h.isoPullback_hom_snd.trans (Category.comp_id _).symm⟩
    exact MorphismProperty.of_isPullback (P := P) hi hp

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.PropertyComparison
