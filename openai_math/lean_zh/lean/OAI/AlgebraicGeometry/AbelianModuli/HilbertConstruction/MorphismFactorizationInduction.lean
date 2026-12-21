import Mathlib.CategoryTheory.Category.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 态射分解归纳 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MorphismFactorizationInduction

/-! 在特化到具体的族之前，先沿与恒等态射的复合及公共
分解转移谓词。 -/

open _root_.CategoryTheory
universe u v

theorem morphismPredicate_of_comp_id
    {C : Type u} [Category.{v} C] {A B : C}
    (Q : (A ⟶ B) → Prop) (a : A ⟶ B) (h : Q (a ≫ 𝟙 B)) : Q a := by
  simpa only [Category.comp_id] using h

theorem tripleMorphismFactorization_induction
    {C : Type u} [Category.{v} C] {T W A B D : C}
    (a₀ : W ⟶ A) (b₀ : W ⟶ B) (c₀ : W ⟶ D)
    (Q : (T ⟶ A) → (T ⟶ B) → (T ⟶ D) → Prop)
    (hQ : ∀ t : T ⟶ W, Q (t ≫ a₀) (t ≫ b₀) (t ≫ c₀))
    (a : T ⟶ A) (b : T ⟶ B) (c : T ⟶ D)
    (h : ∃ t : T ⟶ W, t ≫ a₀ = a ∧ t ≫ b₀ = b ∧ t ≫ c₀ = c) : Q a b c := by
  obtain ⟨t, ha, hb, hc⟩ := h
  subst a
  subst b
  subst c
  exact hQ t

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MorphismFactorizationInduction
