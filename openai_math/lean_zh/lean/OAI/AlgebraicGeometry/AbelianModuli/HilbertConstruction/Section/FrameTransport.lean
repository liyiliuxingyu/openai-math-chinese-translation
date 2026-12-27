import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.Comparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标架间的传递 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameTransport

noncomputable section

/-!
借助源标架和目标标架传递截面，在沿任意概形态射拉回后
也可如此。这种同时传递保持比值不变。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {L M : Y.Modules}

/-- 借助典范的单位对象比较同构拉回结构模的自同构。 -/
def pullbackStructureAutomorphism (a : Line.Bundles.structureModule Y ≅ Line.Bundles.structureModule Y) :
    Line.Bundles.structureModule X ≅ Line.Bundles.structureModule X :=
  (Line.Bundles.structureModulePullbackIso f).symm ≪≫ (Scheme.Modules.pullback f).mapIso a ≪≫
    Line.Bundles.structureModulePullbackIso f

/-- 拉回在标架间传递的截面，得到的就是在拉回标架间传递的拉回截面。 -/
theorem pullbackSection_frameTransport (a : Line.Bundles.structureModule Y ≅ Line.Bundles.structureModule Y)
    (e : L ≅ M) (s : Line.Bundles.structureModule Y ⟶ L) :
    Ample.LineBundles.pullbackSection f (a.hom ≫ s ≫ e.hom) =
      (pullbackStructureAutomorphism f a).hom ≫ Ample.LineBundles.pullbackSection f s ≫
        ((Scheme.Modules.pullback f).mapIso e).hom := by
  change (Line.Bundles.structureModulePullbackIso f).inv ≫
      (Scheme.Modules.pullback f).map (a.hom ≫ s ≫ e.hom) =
    ((Line.Bundles.structureModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a.hom ≫
      (Line.Bundles.structureModulePullbackIso f).hom) ≫
      ((Line.Bundles.structureModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s) ≫
        (Scheme.Modules.pullback f).map e.hom
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem pullbackSection_frameTransport_isIso (a : Line.Bundles.structureModule Y ≅ Line.Bundles.structureModule Y)
    (e : L ≅ M) (s : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection f s)] :
    IsIso (Ample.LineBundles.pullbackSection f (a.hom ≫ s ≫ e.hom)) := by
  rw [pullbackSection_frameTransport]
  infer_instance

/-- 源标架和目标标架的传递保持局部比值。 -/
theorem frameCoordinate_pullback_frameTransport (a : Line.Bundles.structureModule Y ≅ Line.Bundles.structureModule Y)
    (e : L ≅ M) (s t : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection f s)] :
    letI := pullbackSection_frameTransport_isIso f a e s
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f (a.hom ≫ s ≫ e.hom))
      (Ample.LineBundles.pullbackSection f (a.hom ≫ t ≫ e.hom)) =
        Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t) := by
  have hs := pullbackSection_frameTransport f a e s
  have ht := pullbackSection_frameTransport f a e t
  have hsi := pullbackSection_frameTransport_isIso f a e s
  have hc := @Frame.FrameRestriction.frameCoordinate_congr X ((Scheme.Modules.pullback f).obj M)
    _ _ _ _ hsi inferInstance hs ht
  exact hc.trans
    ((Frame.FrameRestriction.frameCoordinate_targetIso ((pullbackStructureAutomorphism f a).hom ≫ Ample.LineBundles.pullbackSection f s)
      ((pullbackStructureAutomorphism f a).hom ≫ Ample.LineBundles.pullbackSection f t)
      ((Scheme.Modules.pullback f).mapIso e)).trans
        (Frame.Comparison.frameCoordinate_sourceIso (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t)
          (pullbackStructureAutomorphism f a)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameTransport
