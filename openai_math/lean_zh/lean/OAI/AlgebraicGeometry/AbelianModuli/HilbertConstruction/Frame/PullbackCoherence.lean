import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.Comparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拉回的协调性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.PullbackCoherence

noncomputable section

/-! 取比与逐次拉回及从非零开集作限制相容。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

/-- 模拉回函子的复合所对应的结构模标架。 -/
def structureModuleIteratedPullbackIso (f : Y ⟶ Z) (h : X ⟶ Y) :
    (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj (Line.Bundles.structureModule Z)) ≅
      Line.Bundles.structureModule X :=
  (Scheme.Modules.pullback h).mapIso (Line.Bundles.structureModulePullbackIso f) ≪≫ Line.Bundles.structureModulePullbackIso h

theorem section_iteratedPullback (f : Y ⟶ Z) (h : X ⟶ Y) {L : Z.Modules}
    (s : Line.Bundles.structureModule Z ⟶ L) :
    (structureModuleIteratedPullbackIso f h).inv ≫
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback f).map s) =
        Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f s) := by
  simp only [structureModuleIteratedPullbackIso, Iso.trans_inv, Functor.mapIso_inv,
    Ample.LineBundles.pullbackSection, Functor.map_comp, Category.assoc]

/-- 逐次拉回和沿复合映射拉回后取正则比，结果相同。 -/
theorem frameCoordinate_pullbackComp (f : Y ⟶ Z) (h : X ⟶ Y) {L : Z.Modules}
    (s t : Line.Bundles.structureModule Z ⟶ L)
    [IsIso (Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f s))] [IsIso (Ample.LineBundles.pullbackSection (h ≫ f) s)] :
    Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection (h ≫ f) s) (Ample.LineBundles.pullbackSection (h ≫ f) t) =
      Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f s)) (Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f t)) := by
  have hs : (structureModuleIteratedPullbackIso f h).inv ≫
      (Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback h).map s =
      Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f s) := section_iteratedPullback f h s
  have ht : (structureModuleIteratedPullbackIso f h).inv ≫
      (Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback h).map t =
      Ample.LineBundles.pullbackSection h (Ample.LineBundles.pullbackSection f t) := section_iteratedPullback f h t
  have : IsIso ((structureModuleIteratedPullbackIso f h).inv ≫
      (Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback h).map s) := hs.symm ▸ inferInstance
  have : IsIso ((Line.Bundles.structureModulePullbackIso (h ≫ f)).inv ≫ (Scheme.Modules.pullback (h ≫ f)).map s) :=
    inferInstanceAs (IsIso (Ample.LineBundles.pullbackSection (h ≫ f) s))
  have he := Comparison.frameCoordinate_functorComparison
    (Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback h) (Scheme.Modules.pullback (h ≫ f))
    (Scheme.Modules.pullbackComp h f) (structureModuleIteratedPullbackIso f h)
    (Line.Bundles.structureModulePullbackIso (h ≫ f)) s t
  exact he.trans (FrameRestriction.frameCoordinate_congr hs ht)

/-- 相等的底映射给出相等的拉回截面的正则比。 -/
theorem frameCoordinate_pullbackCongr {f h : X ⟶ Y} (he : f = h) {L : Y.Modules}
    (s t : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection f s)] [IsIso (Ample.LineBundles.pullbackSection h s)] :
    Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t) =
      Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection h s) (Ample.LineBundles.pullbackSection h t) := by
  subst h
  rfl

/-- 沿任意取值于一个截面的非零开集的映射拉回后，该截面仍为标架。 -/
instance pullbackSection_through_nonvanishing_isIso {L : Y.Modules}
    (s : Line.Bundles.structureModule Y ⟶ L) (h : X ⟶ (Ample.LineBundles.sectionNonvanishing s).toScheme) :
    IsIso (Ample.LineBundles.pullbackSection (h ≫ (Ample.LineBundles.sectionNonvanishing s).ι) s) :=
  (Section.Nonvanishing.isIso_pullbackSection_comp_iff (Ample.LineBundles.sectionNonvanishing s).ι h s).mp inferInstance

/-- 把典范截面之比限制到非零开集的一个开子集上，
等于将各截面直接拉回到该开子集上再取比。 -/
theorem sectionRatio_restrict {L : Y.Modules} (s t : Line.Bundles.structureModule Y ⟶ L)
    (h : X ⟶ (Ample.LineBundles.sectionNonvanishing s).toScheme) [IsOpenImmersion h] :
    h.appTop (Section.Frames.sectionRatio s t) = Coordinates.frameCoordinate
      (Ample.LineBundles.pullbackSection (h ≫ (Ample.LineBundles.sectionNonvanishing s).ι) s)
      (Ample.LineBundles.pullbackSection (h ≫ (Ample.LineBundles.sectionNonvanishing s).ι) t) := by
  exact (congrArg (fun a => h.appTop a) (Coordinates.sectionRatio_eq_frameCoordinate s t)).trans
    ((FrameRestriction.frameCoordinate_pullback h (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι s)
      (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t)).symm.trans
        (frameCoordinate_pullbackComp (Ample.LineBundles.sectionNonvanishing s).ι h s t).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.PullbackCoherence
