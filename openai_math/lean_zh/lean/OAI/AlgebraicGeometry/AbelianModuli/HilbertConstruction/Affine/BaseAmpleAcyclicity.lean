import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineCohomologyVanishing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射基底上丰沛线丛高次幂的无环性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.BaseAmpleAcyclicity

noncomputable section

/-! 在任意诺特仿射概形基底上，丰沛线丛的充分高次张量幂对于由 Ext 定义的上同调是无环的。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem ample_lineBundle_eventually_acyclic_affine
    {X S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    (f : X ⟶ S) [IsProper f] (L : Line.Bundles.LineBundle X) (hL : L.IsAmple) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ q : ℕ,
      Subsingleton (Zariski.Cohomology.ZariskiCohomology.H (L.tensorPower n).sheaf (q + 1)) := by
  obtain ⟨B, hB⟩ := Ample.LineCohomologyVanishing.ample_lineBundle_eventually_vanish (f ≫ S.toSpecΓ) L hL
  exact ⟨B, fun n hn q ↦ ModuleCat.subsingleton_of_isZero (hB n hn q)⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.BaseAmpleAcyclicity
