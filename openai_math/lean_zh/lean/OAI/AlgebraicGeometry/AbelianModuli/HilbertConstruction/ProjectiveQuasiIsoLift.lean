import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投射复形沿拟同构的提升 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 从 K-投射复形出发的映射可以沿拟同构提升，精确到一个具体的上链同伦。
由此可以比较各有限投射模型，
无须选取从 Čech 复形出发的收缩映射。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.HomologicalComplex DerivedCategory

universe u v

open _root_.CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] HasDerivedCategory.standard in
theorem ProjectiveBasic.CochainComplex.IsKProjective.exists_lift_through_quasiIso
    {K L M : CochainComplex C ℤ} [ProjectiveBasic.CochainComplex.IsKProjective K]
    (p : L ⟶ M) [QuasiIso p] (f : K ⟶ M) :
    ∃ g : K ⟶ L, Nonempty (Homotopy (g ≫ p) f) := by
  obtain ⟨a, ha⟩ := (ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective
    ((quotientCompQhIso C).hom.app K ≫ Q.map f ≫ inv (Q.map p) ≫
      (quotientCompQhIso C).inv.app L)
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective a
  refine ⟨g, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (ProjectiveBasic.CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj M)).injective
  simp only [Functor.map_comp, hg, ha]
  simp only [Category.assoc, ← quotientCompQhIso_inv_naturality p,
    IsIso.inv_hom_id_assoc]
  rw [quotientCompQhIso_inv_naturality f, Iso.hom_inv_id_app_assoc]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
