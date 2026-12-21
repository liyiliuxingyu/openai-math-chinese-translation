import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.PullbackCoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 非消失轨迹的限制映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NonvanishingRestrictionMap

noncomputable section

/-! 截面的非消失子概形之间的实际限制映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Modules}

/-- 将开浸入限制到一个截面的非消失轨迹。 -/
def sectionNonvanishingMap (s : Line.Bundles.structureModule Y ⟶ L) :
    (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).toScheme ⟶ (Ample.LineBundles.sectionNonvanishing s).toScheme :=
  (X.isoOfEq (Section.Nonvanishing.sectionNonvanishing_pullback f s)).hom ≫ (f ∣_ Ample.LineBundles.sectionNonvanishing s)

instance sectionNonvanishingMap_openImmersion (s : Line.Bundles.structureModule Y ⟶ L) :
    IsOpenImmersion (sectionNonvanishingMap f s) := by
  change IsOpenImmersion ((X.isoOfEq (Section.Nonvanishing.sectionNonvanishing_pullback f s)).hom ≫
    (f ∣_ Ample.LineBundles.sectionNonvanishing s))
  infer_instance

theorem sectionNonvanishingMap_ι (s : Line.Bundles.structureModule Y ⟶ L) :
    sectionNonvanishingMap f s ≫ (Ample.LineBundles.sectionNonvanishing s).ι =
      (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι ≫ f := by
  simp only [sectionNonvanishingMap, Category.assoc, morphismRestrict_ι]
  rw [← Category.assoc, Scheme.isoOfEq_hom_ι]

/-- 非消失轨迹的限制方块是拉回方块。 -/
theorem sectionNonvanishingMap_isPullback (s : Line.Bundles.structureModule Y ⟶ L) :
    IsPullback (sectionNonvanishingMap f s) (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι
      (Ample.LineBundles.sectionNonvanishing s).ι f := by
  apply IsOpenImmersion.isPullback
  · exact (sectionNonvanishingMap_ι f s).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact (Section.Nonvanishing.sectionNonvanishing_pullback f s).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NonvanishingRestrictionMap
