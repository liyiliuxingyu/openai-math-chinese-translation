import Mathlib.CategoryTheory.Yoneda
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 表示对象上的同构点 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentingIsoPoints

noncomputable section

/-! 两个表示对象之间的典范同构保持每个被表示的点。 -/

open _root_.CategoryTheory

universe u v

theorem representingIso_homEquiv {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v}
    {X Y : C} (e : F.RepresentableBy X) (d : F.RepresentableBy Y) {T : C} (p : T ⟶ X) :
    d.homEquiv (p ≫ (e.uniqueUpToIso d).hom) = e.homEquiv p := by
  have h : (e.uniqueUpToIso d).hom = d.homEquiv.symm (e.homEquiv (𝟙 X)) := rfl
  rw [h, d.homEquiv_comp, Equiv.apply_symm_apply]
  exact (e.homEquiv_eq p).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentingIsoPoints
