import Mathlib.AlgebraicGeometry.Morphisms.Smooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标准光滑坐标片的基本开集 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothBasicOpens

noncomputable section

/-! 将标准光滑仿射坐标片限制到其基底的一个基本开集上，相对维数保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem standardSmooth_basicOpen_appLE {X S : Scheme.{u}} (p : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ p ⁻¹ᵁ U) (d : ℕ)
    (h : RingHom.IsStandardSmoothOfRelativeDimension d (p.appLE U V e).hom) (r : Γ(S, U)) :
    RingHom.IsStandardSmoothOfRelativeDimension d
      (p.appLE (S.basicOpen r) (X.basicOpen (p.appLE U V e r))
        (by simp [Scheme.Hom.appLE])).hom := by
  have := hU.isLocalization_basicOpen r
  have := hV.isLocalization_basicOpen (p.appLE U V e r)
  rw [hU.appLE_eq_away_map p hV]
  exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves d).away _ _ _ _ h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothBasicOpens
