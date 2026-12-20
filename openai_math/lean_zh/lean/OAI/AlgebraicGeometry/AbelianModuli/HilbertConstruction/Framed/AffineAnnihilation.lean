import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.TransitionCoordinates
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射情形的零化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineAnnihilation

noncomputable section

/-!
在带标架的仿射坐标图上，在 `D(s)` 上为零的差经
反复乘以 `s` 后为零。这是粘合幂次截面的延拓时，
在交叠部分作局部零化的步骤。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L : X.Modules}

theorem frameCoordinate_injective (e : Line.Bundles.structureModule X ⟶ L) [IsIso e] :
    Function.Injective (fun t : Line.Bundles.structureModule X ⟶ L => Frame.Coordinates.frameCoordinate e t) := by
  intro s t h
  have he : Frame.Coordinates.frameCoordinateEnd e s = Frame.Coordinates.frameCoordinateEnd e t :=
    Global.Sections.structureModuleEndValue_injective X h
  exact (Frame.Coordinates.frameCoordinateEnd_frame e s).symm.trans
    ((congrArg (fun z : End (Line.Bundles.structureModule X) => z ≫ e) he).trans (Frame.Coordinates.frameCoordinateEnd_frame e t))

theorem frameCoordinate_eq_zero_iff (e : Line.Bundles.structureModule X ⟶ L) [IsIso e]
    (t : Line.Bundles.structureModule X ⟶ L) : Frame.Coordinates.frameCoordinate e t = 0 ↔ t = 0 :=
  ⟨fun h => frameCoordinate_injective e (h.trans (ZeroSections.frameCoordinate_zero e).symm),
    fun h => h ▸ ZeroSections.frameCoordinate_zero e⟩

/-- 在具有整体线丛标架的仿射概形上，若分子在 `D(s)` 上为零，
则乘以 `s` 的适当次幂后为零。 -/
theorem framed_affine_power_annihilation [IsAffine X]
    (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e] (n : ℕ)
    (t : Line.Bundles.structureModule X ⟶ TensorPower.PowerSheaf.tensorPowerModule L n)
    (ht : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t = 0) :
    ∃ m : ℕ, t ≫ Power.SectionTransitions.powerSectionTransition s n m = 0 := by
  let D := Ample.LineBundles.sectionNonvanishing s
  let b := Frame.Coordinates.frameCoordinate (TensorPower.Maps.tensorPowerSection e n) t
  let c := Frame.Coordinates.frameCoordinate e s
  let a := D.ι.appTop.hom
  let := a.toAlgebra
  have : IsLocalization.Away c Γ(D.toScheme, ⊤) := AffineLocalization.framed_nonvanishing_localization e s
  have hb : a b = 0 :=
    (Frame.FrameRestriction.frameCoordinate_pullback D.ι (TensorPower.Maps.tensorPowerSection e n) t).symm.trans
      ((congrArg (fun z : Line.Bundles.structureModule D.toScheme ⟶
          (Scheme.Modules.pullback D.ι).obj (TensorPower.PowerSheaf.tensorPowerModule L n) =>
        Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection D.ι (TensorPower.Maps.tensorPowerSection e n)) z) ht).trans
          (ZeroSections.frameCoordinate_zero (Ample.LineBundles.pullbackSection D.ι (TensorPower.Maps.tensorPowerSection e n))))
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers c) Γ(D.toScheme, ⊤) b).mp hb
  refine ⟨m, (frameCoordinate_eq_zero_iff (TensorPower.Maps.tensorPowerSection e (n + m)) _).mp ?_⟩
  exact (Power.TransitionCoordinates.frameCoordinate_powerSectionTransition_frame e s n m t).trans
    ((mul_comm b (c ^ m)).trans hm)

/-- 在具有整体线丛标架的仿射概形上，若两个局部分子在 `D(s)` 上相等，
则将两者的次数同时适当提高后，它们处处相等。 -/
theorem framed_affine_power_equality [IsAffine X]
    (e s : Line.Bundles.structureModule X ⟶ L) [IsIso e] (n : ℕ)
    (t t' : Line.Bundles.structureModule X ⟶ TensorPower.PowerSheaf.tensorPowerModule L n)
    (ht : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t =
      Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t') :
    ∃ m : ℕ, t ≫ Power.SectionTransitions.powerSectionTransition s n m = t' ≫ Power.SectionTransitions.powerSectionTransition s n m := by
  have hsub : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι (t - t') =
      Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t - Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t' := by
    simp only [Ample.LineBundles.pullbackSection, Functor.map_sub, Preadditive.comp_sub]
  obtain ⟨m, hm⟩ := framed_affine_power_annihilation e s n (t - t')
    (hsub.trans (by rw [ht, sub_self]))
  exact ⟨m, sub_eq_zero.mp ((Preadditive.sub_comp t t' _).symm.trans hm)⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineAnnihilation
