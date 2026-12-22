import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.PointFaithfulness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 对偶映射的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 固定原来两个族之间的同构后，Poincaré 相容性在任意基底上都唯一确定其对偶映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

theorem Dual.Data.DualAbelianData.dualMap_eq_of_poincare_and_familyIso
    {S : Scheme.{u}} {g : ℕ} {B : Abelian.Schemes.AbelianScheme g S}
    (E : Dual.Data.DualAbelianData B) {A C : Over S} (e : A ≅ B.scheme) (d q : C ⟶ E.abelian.scheme)
    (h : Line.Bundles.LineBundle.pullbackClass (d ⊗ₘ e.hom).left (Line.Bundles.LineBundle.classOf E.poincare) =
      Line.Bundles.LineBundle.pullbackClass (q ⊗ₘ e.hom).left (Line.Bundles.LineBundle.classOf E.poincare)) : d = q := by
  let l := 𝟙 C ⊗ₘ e.inv
  have hd : l ≫ (d ⊗ₘ e.hom) = d ⊗ₘ 𝟙 B.scheme := by
    dsimp only [l]
    rw [tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id]
  have hq : l ≫ (q ⊗ₘ e.hom) = q ⊗ₘ 𝟙 B.scheme := by
    dsimp only [l]
    rw [tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id]
  have H := congrArg (Line.Bundles.LineBundle.pullbackClass l.left) h
  rw [← Line.Bundles.LineBundle.pullbackClass_comp, ← Line.Bundles.LineBundle.pullbackClass_comp,
    ← Over.comp_left, ← Over.comp_left, hd, hq] at H
  exact E.hom_eq_of_poincarePullbackClass d q H

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
