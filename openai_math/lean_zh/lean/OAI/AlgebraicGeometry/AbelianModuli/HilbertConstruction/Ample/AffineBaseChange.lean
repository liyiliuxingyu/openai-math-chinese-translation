import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.AffinePullback
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在仿射基上，丰沛丛经任意基变换后仍相对丰沛。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X X' S T : Scheme.{u}} [IsAffine S]

theorem Line.Bundles.LineBundle.IsAmple.relativelyAmple_after_baseChange {L : Line.Bundles.LineBundle X}
    (hL : L.IsAmple) {a : X' ⟶ X} {p : X ⟶ S} {q : X' ⟶ T} {b : T ⟶ S}
    (H : IsPullback a q p b) : (L.pullback a).IsRelativelyAmple q := by
  intro U hU
  have : IsAffine U.toScheme := hU
  have H' : IsPullback ((q ⁻¹ᵁ U).ι ≫ a) (q ∣_ U) p (U.ι ≫ b) :=
    (isPullback_morphismRestrict q U).flip.paste_horiz H
  have : IsAffineHom ((q ⁻¹ᵁ U).ι ≫ a) :=
    MorphismProperty.of_isPullback H'.flip (inferInstance : IsAffineHom (U.ι ≫ b))
  exact (hL.pullback_of_isAffineHom ((q ⁻¹ᵁ U).ι ≫ a)).of_iso
    ((Scheme.Modules.pullbackComp (q ⁻¹ᵁ U).ι a).symm.app L.sheaf)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
