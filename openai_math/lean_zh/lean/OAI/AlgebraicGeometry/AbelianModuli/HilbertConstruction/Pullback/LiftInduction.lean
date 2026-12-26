import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 提升的归纳 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.LiftInduction

/-! 对取值于拉回方块的态射对作依赖归纳。 -/

open _root_.CategoryTheory

universe u v

theorem pullbackLift_induction
    {C : Type u} [Category.{v} C] {W A B Z T : C}
    {l : W ⟶ A} {r : W ⟶ B} {p : A ⟶ Z} {q : B ⟶ Z}
    (H : IsPullback l r p q)
    (Q : ∀ (a : T ⟶ A) (b : T ⟶ B), a ≫ p = b ≫ q → Prop)
    (hQ : ∀ (c : T ⟶ W) (h : (c ≫ l) ≫ p = (c ≫ r) ≫ q),
      Q (c ≫ l) (c ≫ r) h)
    (a : T ⟶ A) (b : T ⟶ B) (h : a ≫ p = b ≫ q) : Q a b h := by
  obtain ⟨c, ha, hb⟩ : ∃ c : T ⟶ W, c ≫ l = a ∧ c ≫ r = b :=
    ⟨H.lift a b h, H.lift_fst a b h, H.lift_snd a b h⟩
  subst a
  subst b
  exact hQ c h

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Pullback.LiftInduction
