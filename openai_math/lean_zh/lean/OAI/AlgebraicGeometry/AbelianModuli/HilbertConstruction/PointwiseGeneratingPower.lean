import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.GeneratingPower
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由逐点条件得到的生成幂 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 由逐点存在的不消失的正次幂截面，可在同一个正次幂中得到有限生成族。这也包括空概形的情形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Line.Bundles.LineBundle.exists_generating_power_of_pointwise
    {X : Scheme.{u}} [CompactSpace X] (L : Line.Bundles.LineBundle X)
    (h : ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (s : Line.Bundles.structureModule X ⟶ (L.tensorPower n).sheaf),
      x ∈ Ample.LineBundles.sectionNonvanishing s) :
    ∃ (d : ℕ) (_ : 0 < d) (n : ℕ)
      (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ (L.tensorPower d).sheaf)),
      ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i) := by
  obtain ⟨k, n, hn, s, hs⟩ := L.finite_powerSection_cover_of_pointwise h
  obtain ⟨d, hd, t, ht⟩ := L.common_generating_power_of_finite_cover n hn s hs
  refine ⟨d, hd, k, Fin.cases 0 t, fun x => ?_⟩
  obtain ⟨i, hi⟩ := ht x
  exact ⟨i.succ, hi⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
