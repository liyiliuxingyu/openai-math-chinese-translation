import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 源端覆盖与有限性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FiniteSourceCover

noncomputable section

/-! 若固有态射与一个到其源概形的满射复合后有限，则该固有态射有限。它的有限纤维是复合态射的实际纤维的像。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem proper_isFinite_of_surjective_precomp {W X Y : Scheme.{u}}
    (p : W ⟶ X) (f : X ⟶ Y) [Surjective p] [IsProper f] [IsFinite (p ≫ f)] : IsFinite f := by
  have hf (y : Y) : (f ⁻¹' {y}).Finite := by
    apply (((p ≫ f).finite_preimage (Set.finite_singleton y)).image p).subset
    intro x hx
    obtain ⟨w, rfl⟩ := p.surjective x
    exact ⟨w, hx, rfl⟩
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f hf
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FiniteSourceCover
