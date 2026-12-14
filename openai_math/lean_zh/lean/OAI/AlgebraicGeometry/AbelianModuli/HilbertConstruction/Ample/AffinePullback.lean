import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.NonvanishingBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.BaseChangeUniversality
import Mathlib.AlgebraicGeometry.Morphisms.Affine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 仿射拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 仿射拉回保持实际代数线丛的丰沛性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L : Line.Bundles.LineBundle Y}

theorem Line.Bundles.LineBundle.IsAmple.pullback_of_isAffineHom (hL : L.IsAmple) (f : X ⟶ Y)
    [IsAffineHom f] : (L.pullback f).IsAmple := by
  have hX : IsCompact (Set.univ : Set X) := by
    simpa only [Set.preimage_univ] using
      (QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ hL.1)
  refine ⟨hX, fun x => ?_⟩
  obtain ⟨n, hn, P, hP, s, hx, hs⟩ := hL.2 (f x)
  refine ⟨n, hn, P.pullback f, hP.pullback_lineBundle f, Ample.LineBundles.pullbackSection f s, ?_, ?_⟩
  · change x ∈ Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)
    rw [LineBundle.NonvanishingBaseChange.sectionNonvanishing_lineBundle_baseChange f P s]
    exact hx
  · change IsAffineOpen (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s))
    rw [LineBundle.NonvanishingBaseChange.sectionNonvanishing_lineBundle_baseChange f P s]
    exact hs.preimage f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
