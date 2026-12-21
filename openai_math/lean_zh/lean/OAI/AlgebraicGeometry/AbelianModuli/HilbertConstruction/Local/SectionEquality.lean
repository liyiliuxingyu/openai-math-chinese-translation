import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageSectionMaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CoordinatesOnOpenSubschemes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的相等性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.SectionEquality

noncomputable section

/-! 用局部截面作为普通层的截面时所取的值，表述局部截面的相等性和消失性。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {M : Y.Modules}

theorem pullbackSectionImageEquiv_zero (f : X ⟶ Y) [IsOpenImmersion f] :
    SectionsOnOpenImages.pullbackSectionImageEquiv f M 0 = 0 := by
  change Global.Sections.moduleSectionHomEquiv (M.restrict f)
    ((SectionsOnOpenImages.pullbackImageSourceIso f).hom ≫ 0 ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv) = 0
  simp only [zero_comp, comp_zero, Global.Sections.moduleSectionHomEquiv_apply]
  rfl

/-- 拉回截面为零当且仅当它在像开集上的值为零。 -/
theorem pullbackSection_eq_zero_iff_image (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ M) :
    Ample.LineBundles.pullbackSection f s = 0 ↔ s.app (f ''ᵁ ⊤) (1 : Γ(Y, f ''ᵁ ⊤)) = 0 := by
  rw [← (SectionsOnOpenImages.pullbackSectionImageEquiv f M).injective.eq_iff,
    SectionsOnOpenImages.pullbackSectionImageEquiv_pullback, pullbackSectionImageEquiv_zero]

/-- 在开子概形上消失，就是在该开集上的截面值为零。 -/
theorem pullbackSection_eq_zero_iff_on_open (U : Y.Opens)
    (s : Line.Bundles.structureModule Y ⟶ M) :
    Ample.LineBundles.pullbackSection U.ι s = 0 ↔ s.app U (1 : Γ(Y, U)) = 0 := by
  have h := pullbackSection_eq_zero_iff_image U.ι s
  exact h.trans (congrArg (fun V : Y.Opens => s.app V (1 : Γ(Y, V)) = 0)
    U.ι_image_top).to_iff

/-- 可通过普通截面值判断两个典范拉回是否相等。 -/
theorem pullbackSection_eq_iff_on_open (U : Y.Opens)
    (s t : Line.Bundles.structureModule Y ⟶ M) :
    Ample.LineBundles.pullbackSection U.ι s = Ample.LineBundles.pullbackSection U.ι t ↔
      s.app U (1 : Γ(Y, U)) = t.app U (1 : Γ(Y, U)) := by
  rw [← (SectionsOnOpenImages.pullbackSectionImageEquiv U.ι M).injective.eq_iff,
    SectionsOnOpenImages.pullbackSectionImageEquiv_pullback, SectionsOnOpenImages.pullbackSectionImageEquiv_pullback]
  exact (congrArg (fun V : Y.Opens => s.app V (1 : Γ(Y, V)) = t.app V (1 : Γ(Y, V)))
    U.ι_image_top).to_iff

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.SectionEquality
