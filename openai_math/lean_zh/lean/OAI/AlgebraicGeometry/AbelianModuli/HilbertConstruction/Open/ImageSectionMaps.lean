import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SectionsOnOpenImages
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameTransport
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 像开集上的截面映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageSectionMaps

noncomputable section

/-!
把拉回的截面规范化为显式限制。规范化保持
局部比值，并且与原模层之间的映射可交换。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}

/-- 用显式限制层来表示典范拉回截面。 -/
def normalizedPullbackSection
    (t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M) :
    Line.Bundles.structureModule X ⟶ M.restrict f :=
  (SectionsOnOpenImages.pullbackImageSourceIso f).hom ≫ t ≫ ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv

theorem pullbackSectionImageEquiv_eq
    (t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M) :
    SectionsOnOpenImages.pullbackSectionImageEquiv f M t = Global.Sections.moduleSectionHomEquiv (M.restrict f) (normalizedPullbackSection f t) :=
  rfl

theorem normalizedPullbackSection_pullback (s : Line.Bundles.structureModule Y ⟶ M) :
    normalizedPullbackSection f (Ample.LineBundles.pullbackSection f s) = Section.SectionRestriction.restrictSection f s := by
  apply (Global.Sections.moduleSectionHomEquiv (M.restrict f)).injective
  exact (SectionsOnOpenImages.pullbackSectionImageEquiv_pullback f M s).trans (Section.SectionRestriction.restrictSection_app_one f s ⊤).symm

/-- 再作任意拉回后，规范化仍保持比值。 -/
theorem normalizedPullbackSection_ratio (h : Z ⟶ X)
    (s t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M)
    [hs : IsIso (Ample.LineBundles.pullbackSection h s)] :
    letI : IsIso (Ample.LineBundles.pullbackSection h (normalizedPullbackSection f s)) :=
      @Section.FrameTransport.pullbackSection_frameTransport_isIso Z X h _ _ (SectionsOnOpenImages.pullbackImageSourceIso f)
        ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm s hs
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection h (normalizedPullbackSection f s))
      (Ample.LineBundles.pullbackSection h (normalizedPullbackSection f t)) =
        Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection h s) (Ample.LineBundles.pullbackSection h t) :=
  @Section.FrameTransport.frameCoordinate_pullback_frameTransport Z X h _ _ (SectionsOnOpenImages.pullbackImageSourceIso f)
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm s t hs

/-- 原模层之间的映射与规范化可交换。 -/
theorem normalizedPullbackSection_postcomp
    (t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M) (a : M ⟶ N) :
    normalizedPullbackSection f (t ≫ (Scheme.Modules.pullback f).map a) =
      normalizedPullbackSection f t ≫ (Scheme.Modules.restrictFunctor f).map a := by
  let E := Scheme.Modules.restrictFunctorIsoPullback f
  let E₀ : M.restrict f ≅ (Scheme.Modules.pullback f).obj M := E.app M
  let E₁ : N.restrict f ≅ (Scheme.Modules.pullback f).obj N := E.app N
  have hn : (Scheme.Modules.restrictFunctor f).map a ≫ E₁.hom =
      E₀.hom ≫ (Scheme.Modules.pullback f).map a := E.hom.naturality a
  have ha : (Scheme.Modules.pullback f).map a ≫ E₁.inv = E₀.inv ≫ (Scheme.Modules.restrictFunctor f).map a := by
    calc
      _ = E₀.inv ≫ (E₀.hom ≫ (Scheme.Modules.pullback f).map a) ≫ E₁.inv := by
        simp only [Category.assoc, E₀.inv_hom_id_assoc]
      _ = E₀.inv ≫ ((Scheme.Modules.restrictFunctor f).map a ≫ E₁.hom) ≫ E₁.inv :=
        congrArg (fun z => E₀.inv ≫ z ≫ E₁.inv) hn.symm
      _ = E₀.inv ≫ (Scheme.Modules.restrictFunctor f).map a := by
        rw [Category.assoc, E₁.hom_inv_id, Category.comp_id]
  change (SectionsOnOpenImages.pullbackImageSourceIso f).hom ≫ (t ≫ (Scheme.Modules.pullback f).map a) ≫ E₁.inv =
    ((SectionsOnOpenImages.pullbackImageSourceIso f).hom ≫ t ≫ E₀.inv) ≫ (Scheme.Modules.restrictFunctor f).map a
  simp only [Category.assoc]
  rw [ha]

/-- 对像开集上的截面，应用模映射就是应用通常的分量映射。 -/
theorem pullbackSectionImageEquiv_postcomp
    (t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M) (a : M ⟶ N) :
    SectionsOnOpenImages.pullbackSectionImageEquiv f N (t ≫ (Scheme.Modules.pullback f).map a) =
      a.app (f ''ᵁ ⊤) (SectionsOnOpenImages.pullbackSectionImageEquiv f M t) :=
  congrArg (Global.Sections.moduleSectionHomEquiv (N.restrict f)) (normalizedPullbackSection_postcomp f t a)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageSectionMaps
