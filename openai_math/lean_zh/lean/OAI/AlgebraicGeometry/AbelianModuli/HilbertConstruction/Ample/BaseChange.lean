import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.TensorRestriction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing
import Mathlib.AlgebraicGeometry.Morphisms.Affine
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 基变换 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 沿概形同构作基变换不改变丰沛性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L : Line.Bundles.LineBundle Y}

/-- 沿同构的拉回保持丰沛性。 -/
theorem Line.Bundles.LineBundle.IsAmple.pullback_of_isIso (hL : L.IsAmple) (f : X ⟶ Y) [IsIso f] :
    (L.pullback f).IsAmple := by
  refine ⟨f.homeomorph.isCompact_preimage.mpr hL.1, fun x => ?_⟩
  obtain ⟨n, hn, P, hP, s, hxs, hs⟩ := hL.2 (f x)
  refine ⟨n, hn, P.pullback f, hP.pullback_of_isOpenImmersion f,
    Ample.LineBundles.pullbackSection f s, ?_, ?_⟩
  · change x ∈ @Ample.LineBundles.sectionNonvanishing X ((Scheme.Modules.pullback f).obj P.sheaf)
      (Ample.LineBundles.pullbackSection f s)
    rw [Section.Nonvanishing.sectionNonvanishing_pullback]
    exact hxs
  · change IsAffineOpen (@Ample.LineBundles.sectionNonvanishing X ((Scheme.Modules.pullback f).obj P.sheaf)
      (Ample.LineBundles.pullbackSection f s))
    rw [Section.Nonvanishing.sectionNonvanishing_pullback]
    exact hs.preimage f

/-- 沿同构的拉回也反映丰沛性。 -/
theorem Line.Bundles.LineBundle.isAmple_pullback_iff_of_isIso (f : X ⟶ Y) [IsIso f] :
    (L.pullback f).IsAmple ↔ L.IsAmple := by
  constructor
  · intro h
    exact (h.pullback_of_isIso (inv f)).of_iso
      ((Scheme.Modules.pullbackComp (inv f) f).app L.sheaf ≪≫
        (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f)).app L.sheaf ≪≫
          (Scheme.Modules.pullbackId Y).app L.sheaf)
  · intro h
    exact h.pullback_of_isIso f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
