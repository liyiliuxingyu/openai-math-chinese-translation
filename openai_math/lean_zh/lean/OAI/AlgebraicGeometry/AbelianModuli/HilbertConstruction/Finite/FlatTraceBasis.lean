import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FlatAffineLocalFrame
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 平坦迹的基 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FlatTraceBasis

noncomputable section

/-! 若有限平坦态射具有常秩，则使该态射有一组大小为此秩的基的各个仿射开集构成一组拓扑基。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace
universe u

abbrev FiniteFlatTraceOpen {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) :=
  {U : X.Opens // IsAffineOpen U ∧
    Nonempty (@Module.Basis (Fin n) Γ(X, U) Γ(Y, f ⁻¹ᵁ U) _ _ (f.app U).hom.toModule)}

theorem finiteFlatTraceOpen_isBasis {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [IsFinite f] [Flat f] {n : ℕ} (hn : ∀ x, f.finrank x = n) :
    Opens.IsBasis (Set.range (Subtype.val : FiniteFlatTraceOpen f n → X.Opens)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  obtain ⟨V, hxV, hVU, hV, hb⟩ := FlatAffineLocalFrame.finiteFlat_exists_affineLocalBasis f hn hU x hxU
  exact ⟨V, ⟨⟨V, hV, hb⟩, rfl⟩, hxV, hVU.trans hUW⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FlatTraceBasis
