import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.FrameTransport
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ZeroSections
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 截面的限制 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.SectionRestriction

noncomputable section

/-!
具体的开限制函子给出的截面、相应的分量公式，
以及与典范拉回构造的比较。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : Y.Modules}

/-- 用开浸入的显式结构模标架限制截面。 -/
def restrictSection (f : X ⟶ Y) [IsOpenImmersion f] (s : Line.Bundles.structureModule Y ⟶ L) :
    Line.Bundles.structureModule X ⟶ L.restrict f :=
  (Scheme.Modules.restrictUnitIso f).inv ≫ (Scheme.Modules.restrictFunctor f).map s

theorem restrictSection_app (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) (U : X.Opens) (r : Γ(X, U)) :
    (restrictSection f s).app U r = s.app (f ''ᵁ U) ((f.appIso U).inv r) := rfl

theorem restrictSection_app_one (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) (U : X.Opens) :
    (restrictSection f s).app U (1 : Γ(X, U)) = s.app (f ''ᵁ U) (1 : Γ(Y, f ''ᵁ U)) :=
  (restrictSection_app f s U 1).trans
    (congrArg (fun r : Γ(Y, f ''ᵁ U) => s.app (f ''ᵁ U) r) (map_one (f.appIso U).inv.hom))

theorem restrictSection_postcomp (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) (a : L ⟶ M) :
    restrictSection f (s ≫ a) = restrictSection f s ≫ (Scheme.Modules.restrictFunctor f).map a := by
  exact (congrArg (fun z : (Line.Bundles.structureModule Y).restrict f ⟶ M.restrict f =>
    (Scheme.Modules.restrictUnitIso f).inv ≫ z) ((Scheme.Modules.restrictFunctor f).map_comp s a)).trans
      (Category.assoc _ _ _).symm

/-- 改变结构模标架不改变截面的非消失开集。 -/
theorem sectionNonvanishing_sourceIso (a : Line.Bundles.structureModule Y ≅ Line.Bundles.structureModule Y)
    (s : Line.Bundles.structureModule Y ⟶ L) : Ample.LineBundles.sectionNonvanishing (a.hom ≫ s) = Ample.LineBundles.sectionNonvanishing s := by
  unfold Ample.LineBundles.sectionNonvanishing
  apply congrArg sSup
  ext U
  change IsIso (Ample.LineBundles.pullbackSection U.ι (a.hom ≫ s)) ↔ IsIso (Ample.LineBundles.pullbackSection U.ι s)
  rw [Nonvanishing.isIso_pullbackSection_iff, Nonvanishing.isIso_pullbackSection_iff, Functor.map_comp, isIso_comp_left_iff]

/-- 显式限制将截面的非消失轨迹拉回。 -/
theorem sectionNonvanishing_restrictSection (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) : Ample.LineBundles.sectionNonvanishing (restrictSection f s) =
      f ⁻¹ᵁ Ample.LineBundles.sectionNonvanishing s := by
  let e := Scheme.Modules.restrictFunctorIsoPullback f
  let a := (Line.Bundles.structureModulePullbackIso f).symm ≪≫ e.symm.app (Line.Bundles.structureModule Y) ≪≫
    Scheme.Modules.restrictUnitIso f
  have h : (a.hom ≫ restrictSection f s) ≫ (e.app L).hom = Ample.LineBundles.pullbackSection f s :=
    Frame.Comparison.framedSection_functorComparison (Scheme.Modules.restrictFunctor f) (Scheme.Modules.pullback f)
      e (Scheme.Modules.restrictUnitIso f) (Line.Bundles.structureModulePullbackIso f) s
  have hd : Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s) = Ample.LineBundles.sectionNonvanishing (restrictSection f s) :=
    (congrArg (fun t => Ample.LineBundles.sectionNonvanishing t) h).symm.trans
      ((Ample.Powers.sectionNonvanishing_comp_iso (a.hom ≫ restrictSection f s) (e.app L)).trans
        (sectionNonvanishing_sourceIso a (restrictSection f s)))
  exact hd.symm.trans (Nonvanishing.sectionNonvanishing_pullback f s)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.SectionRestriction
