import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.ImageFunctions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 非消失轨迹间映射对函数的作用 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NonvanishingMapFunctions

noncomputable section

/-!
非消失子概形间的映射对函数具有通常的限制公式。
由此，坐标卡延拓的系数可以等同于原非消失开集上
同一个固定函数的各个限制。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Modules}

theorem sectionNonvanishingMap_eq_resLE (s : Line.Bundles.structureModule Y ⟶ L) :
    NonvanishingRestrictionMap.sectionNonvanishingMap f s = f.resLE (Ample.LineBundles.sectionNonvanishing s)
      (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)) (Section.Nonvanishing.sectionNonvanishing_pullback f s).le := by
  apply (cancel_mono (Ample.LineBundles.sectionNonvanishing s).ι).mp
  exact (NonvanishingRestrictionMap.sectionNonvanishingMap_ι f s).trans
    (Scheme.Hom.resLE_comp_ι f (Section.Nonvanishing.sectionNonvanishing_pullback f s).le).symm

/-- 利用源和目标开子概形各自典范的全空间同构，将其上的函数规范化。 -/
theorem sectionNonvanishingMap_appTop (s : Line.Bundles.structureModule Y ⟶ L) :
    (NonvanishingRestrictionMap.sectionNonvanishingMap f s).appTop ≫ (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).topIso.hom =
      (Ample.LineBundles.sectionNonvanishing s).topIso.hom ≫ f.appLE (Ample.LineBundles.sectionNonvanishing s)
        (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)) (Section.Nonvanishing.sectionNonvanishing_pullback f s).le := by
  let D := Ample.LineBundles.sectionNonvanishing s
  let V := Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)
  have hg : (NonvanishingRestrictionMap.sectionNonvanishingMap f s).appTop =
      D.topIso.hom ≫ f.appLE D V (Section.Nonvanishing.sectionNonvanishing_pullback f s).le ≫ V.topIso.inv :=
    (congrArg (fun g => g.appTop) (sectionNonvanishingMap_eq_resLE f s)).trans
      (Scheme.Hom.resLE_app_top f (Section.Nonvanishing.sectionNonvanishing_pullback f s).le)
  exact (congrArg (fun a => a ≫ V.topIso.hom) hg).trans
    (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)

/-- 拉回所得非消失开集的像包含在原非消失开集中。 -/
theorem sectionNonvanishing_image_le (s : Line.Bundles.structureModule Y ⟶ L) :
    f ''ᵁ Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s) ≤ Ample.LineBundles.sectionNonvanishing s := by
  rw [Section.Nonvanishing.sectionNonvanishing_pullback, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_le_right

/-- 用坐标卡表示原来 `D(s)` 上的函数，所得结果正是
将该函数通常地限制到坐标卡在 `D(s)` 中的像。 -/
theorem sectionNonvanishingMap_imageFunction (s : Line.Bundles.structureModule Y ⟶ L)
    (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    (f.appIso (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s))).inv
      ((Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).topIso.hom ((NonvanishingRestrictionMap.sectionNonvanishingMap f s).appTop r)) =
        Y.presheaf.map (homOfLE (sectionNonvanishing_image_le f s)).op
          ((Ample.LineBundles.sectionNonvanishing s).topIso.hom r) := by
  let D := Ample.LineBundles.sectionNonvanishing s
  let V := Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)
  have h₀ := ConcreteCategory.congr_hom (sectionNonvanishingMap_appTop f s) r
  have h₁ : f.appLE D V (Section.Nonvanishing.sectionNonvanishing_pullback f s).le ≫ (f.appIso V).inv =
      Y.presheaf.map (homOfLE (sectionNonvanishing_image_le f s)).op :=
    f.appLE_appIso_inv (Section.Nonvanishing.sectionNonvanishing_pullback f s).le
  exact (congrArg (fun a : Γ(X, V) => (f.appIso V).inv a) h₀).trans
    (ConcreteCategory.congr_hom h₁ (D.topIso.hom r))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.NonvanishingMapFunctions
