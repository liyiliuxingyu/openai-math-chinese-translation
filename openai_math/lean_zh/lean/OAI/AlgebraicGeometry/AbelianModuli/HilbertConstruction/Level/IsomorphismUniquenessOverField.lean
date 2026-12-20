import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityOverField
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 域上同构的唯一性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.IsomorphismUniquenessOverField

noncomputable section

/-! 只要水平数至少为三，域上保持满水平结构的极化同构便具有唯一性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
variable (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))

theorem polarizedIsomorphisms_subsingleton_overField (hN : 3 ≤ N) :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A B) := by
  refine ⟨fun e d => ?_⟩
  have h := congrArg (fun f : Moduli.Isomorphisms.LevelPreservingIso A A => f.abelian.hom)
    ((e.trans d.symm).eq_refl_overField A hN)
  have he : e.abelian.hom ≫ d.abelian.inv = 𝟙 A.abelian.scheme := h
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e d
  apply (cancel_mono d.abelian.inv).mp
  exact he.trans d.abelian.hom_inv_id.symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.IsomorphismUniquenessOverField
