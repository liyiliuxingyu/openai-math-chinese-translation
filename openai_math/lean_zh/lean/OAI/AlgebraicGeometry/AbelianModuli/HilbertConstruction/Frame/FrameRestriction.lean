import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictionScalars
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标架的限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.FrameRestriction

noncomputable section

/-! 在标架下取正则坐标与限制到开子概形可交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : X.Modules}

theorem frameCoordinate_congr {s s' t t' : Line.Bundles.structureModule X ⟶ L} [IsIso s] [IsIso s']
    (hs : s = s') (ht : t = t') : Coordinates.frameCoordinate s t = Coordinates.frameCoordinate s' t' := by
  subst s'
  subst t'
  rfl

/-- 通过同构变换目标层，保持标架下的坐标不变。 -/
theorem frameCoordinate_targetIso (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] (h : L ≅ M) :
    Coordinates.frameCoordinate (s ≫ h.hom) (t ≫ h.hom) = Coordinates.frameCoordinate s t := by
  have he : Coordinates.frameCoordinateEnd (s ≫ h.hom) (t ≫ h.hom) = Coordinates.frameCoordinateEnd s t := by
    apply (cancel_mono (s ≫ h.hom)).mp
    rw [Coordinates.frameCoordinateEnd_frame]
    simp only [Coordinates.frameCoordinateEnd, Category.assoc, IsIso.inv_hom_id_assoc]
  exact congrArg (Coordinates.structureModuleEndValue X) he

/-- 限制后，在限制所得结构模的任一标架下计算，得到的都是
正则坐标的通常限制。 -/
theorem frameCoordinate_restrict (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Modules}
    (s t : Line.Bundles.structureModule Y ⟶ L) [IsIso s]
    (e : (Line.Bundles.structureModule Y).restrict f ≅ Line.Bundles.structureModule X) :
    Coordinates.frameCoordinate (e.inv ≫ (Scheme.Modules.restrictFunctor f).map s)
      (e.inv ≫ (Scheme.Modules.restrictFunctor f).map t) = f.appTop (Coordinates.frameCoordinate s t) := by
  have he : Coordinates.frameCoordinateEnd (e.inv ≫ (Scheme.Modules.restrictFunctor f).map s)
      (e.inv ≫ (Scheme.Modules.restrictFunctor f).map t) =
      e.inv ≫ (Scheme.Modules.restrictFunctor f).map (Coordinates.frameCoordinateEnd s t) ≫ e.hom := by
    apply (cancel_mono (e.inv ≫ (Scheme.Modules.restrictFunctor f).map s)).mp
    rw [Coordinates.frameCoordinateEnd_frame]
    simp only [Coordinates.frameCoordinateEnd, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp, IsIso.inv_hom_id, Category.comp_id]
  exact (congrArg (Coordinates.structureModuleEndValue X) he).trans
    (RestrictionScalars.structureModuleEndValue_restrict f (Coordinates.frameCoordinateEnd s t) e)

/-- 经过相应的模比较同构后，限制与典范拉回给出同一截面。 -/
theorem section_restrict_to_pullback (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Modules}
    (s : Line.Bundles.structureModule Y ⟶ L) :
    (((Scheme.Modules.restrictFunctorIsoPullback f).app (Line.Bundles.structureModule Y) ≪≫
        Line.Bundles.structureModulePullbackIso f).inv ≫ (Scheme.Modules.restrictFunctor f).map s) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app L).hom = Ample.LineBundles.pullbackSection f s := by
  change ((Line.Bundles.structureModulePullbackIso f).inv ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app (Line.Bundles.structureModule Y)).inv ≫
        (Scheme.Modules.restrictFunctor f).map s) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app L).hom = _
  simp only [Category.assoc]
  have hn : (Scheme.Modules.restrictFunctor f).map s ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app L).hom =
      ((Scheme.Modules.restrictFunctorIsoPullback f).app (Line.Bundles.structureModule Y)).hom ≫
        (Scheme.Modules.pullback f).map s := (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality s
  exact (congrArg (fun z : (Line.Bundles.structureModule Y).restrict f ⟶ (Scheme.Modules.pullback f).obj L =>
      (Line.Bundles.structureModulePullbackIso f).inv ≫
        ((Scheme.Modules.restrictFunctorIsoPullback f).app (Line.Bundles.structureModule Y)).inv ≫ z) hn).trans
    (by simp only [Iso.inv_hom_id_assoc, Ample.LineBundles.pullbackSection])

/-- 标架下的正则坐标作为正则函数拉回到开子概形上。 -/
theorem frameCoordinate_pullback (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Modules}
    (s t : Line.Bundles.structureModule Y ⟶ L) [IsIso s] :
    Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t) = f.appTop (Coordinates.frameCoordinate s t) := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback f).app (Line.Bundles.structureModule Y) ≪≫
    Line.Bundles.structureModulePullbackIso f
  have he := frameCoordinate_targetIso (e.inv ≫ (Scheme.Modules.restrictFunctor f).map s)
    (e.inv ≫ (Scheme.Modules.restrictFunctor f).map t) ((Scheme.Modules.restrictFunctorIsoPullback f).app L)
  have hs : (e.inv ≫ (Scheme.Modules.restrictFunctor f).map s) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app L).hom = Ample.LineBundles.pullbackSection f s :=
    section_restrict_to_pullback f s
  have ht : (e.inv ≫ (Scheme.Modules.restrictFunctor f).map t) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app L).hom = Ample.LineBundles.pullbackSection f t :=
    section_restrict_to_pullback f t
  exact (frameCoordinate_congr hs ht).symm.trans (he.trans (frameCoordinate_restrict f s t e))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.FrameRestriction
