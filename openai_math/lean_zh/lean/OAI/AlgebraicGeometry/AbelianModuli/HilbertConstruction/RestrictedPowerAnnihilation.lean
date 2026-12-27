import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.MultiplicationRestriction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Framed.AffineAnnihilation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 限制后的幂的零化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictedPowerAnnihilation

noncomputable section

/-!
利用整体过渡映射的相容性，证明取值于原张量幂的限制和拉回中的
分子在仿射情形下的零化性。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L : Y.Modules}

theorem pullbackSection_sub (f : X ⟶ Y) (s t : Line.Bundles.structureModule Y ⟶ L) :
    Ample.LineBundles.pullbackSection f (s - t) = Ample.LineBundles.pullbackSection f s - Ample.LineBundles.pullbackSection f t :=
  (congrArg (fun a : (Scheme.Modules.pullback f).obj (Line.Bundles.structureModule Y) ⟶
      (Scheme.Modules.pullback f).obj L => (Line.Bundles.structureModulePullbackIso f).inv ≫ a)
    ((Scheme.Modules.pullback f).map_sub (f := s) (g := t))).trans (Preadditive.comp_sub _ _ _)

variable (f : X ⟶ Y) [IsOpenImmersion f] [IsAffine X]

/-- 对原幂层的限制中的分子之差，借助仿射标架施行跨度足够大的
整体过渡映射即可使其为零。 -/
theorem restricted_power_annihilation (e : Line.Bundles.structureModule X ⟶ L.restrict f) [IsIso e]
    (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ)
    (t : Line.Bundles.structureModule X ⟶ (TensorPower.PowerSheaf.tensorPowerModule L n).restrict f)
    (ht : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Section.SectionRestriction.restrictSection f s)).ι t = 0) :
    ∃ m : ℕ, t ≫ (Scheme.Modules.restrictFunctor f).map (Power.SectionTransitions.powerSectionTransition s n m) = 0 := by
  let D := Ample.LineBundles.sectionNonvanishing (Section.SectionRestriction.restrictSection f s)
  let E := TensorPower.RestrictionMaps.tensorPowerRestrictIso f L n
  let t₀ := t ≫ E.inv
  have ht₀ : Ample.LineBundles.pullbackSection D.ι t₀ = 0 :=
    (Power.SectionTransitions.pullbackSection_postcomp D.ι t E.inv).trans (by rw [ht, zero_comp])
  obtain ⟨m, hm⟩ := Framed.AffineAnnihilation.framed_affine_power_annihilation e (Section.SectionRestriction.restrictSection f s) n t₀ ht₀
  refine ⟨m, ?_⟩
  calc
    t ≫ (Scheme.Modules.restrictFunctor f).map (Power.SectionTransitions.powerSectionTransition s n m) =
        t₀ ≫ (E.hom ≫ (Scheme.Modules.restrictFunctor f).map (Power.SectionTransitions.powerSectionTransition s n m)) := by
      simp only [t₀, Category.assoc, Iso.inv_hom_id_assoc]
    _ = t₀ ≫ (Power.SectionTransitions.powerSectionTransition (Section.SectionRestriction.restrictSection f s) n m ≫
        (TensorPower.RestrictionMaps.tensorPowerRestrictIso f L (n + m)).hom) :=
      congrArg (fun a => t₀ ≫ a) (Power.MultiplicationRestriction.tensorPowerRestrictIso_transition f s n m)
    _ = (t₀ ≫ Power.SectionTransitions.powerSectionTransition (Section.SectionRestriction.restrictSection f s) n m) ≫
        (TensorPower.RestrictionMaps.tensorPowerRestrictIso f L (n + m)).hom := (Category.assoc _ _ _).symm
    _ = 0 := by rw [hm, zero_comp]

/-- 在仿射图延拓构造中使用的典范拉回层上，
零化结论同样成立。 -/
theorem affine_chart_power_annihilation
    (e : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj L) [IsIso e]
    (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ)
    (t : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj (TensorPower.PowerSheaf.tensorPowerModule L n))
    (ht : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι t = 0) :
    ∃ m : ℕ, t ≫ (Scheme.Modules.pullback f).map (Power.SectionTransitions.powerSectionTransition s n m) = 0 := by
  let E := Scheme.Modules.restrictFunctorIsoPullback f
  let e₀ : Line.Bundles.structureModule X ⟶ L.restrict f := e ≫ (E.app L).inv
  have : IsIso e₀ := inferInstanceAs (IsIso (e ≫ (E.app L).inv))
  let t₀ := t ≫ (E.app (TensorPower.PowerSheaf.tensorPowerModule L n)).inv
  have hD : Ample.LineBundles.sectionNonvanishing (Section.SectionRestriction.restrictSection f s) = Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s) :=
    (Section.SectionRestriction.sectionNonvanishing_restrictSection f s).trans (Section.Nonvanishing.sectionNonvanishing_pullback f s).symm
  have ht' : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Section.SectionRestriction.restrictSection f s)).ι t = 0 := by
    rw [hD]
    exact ht
  have ht₀ : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Section.SectionRestriction.restrictSection f s)).ι t₀ = 0 :=
    (Power.SectionTransitions.pullbackSection_postcomp _ t (E.app (TensorPower.PowerSheaf.tensorPowerModule L n)).inv).trans (by rw [ht', zero_comp])
  obtain ⟨m, hm⟩ := restricted_power_annihilation f e₀ s n t₀ ht₀
  refine ⟨m, ?_⟩
  calc
    t ≫ (Scheme.Modules.pullback f).map (Power.SectionTransitions.powerSectionTransition s n m) =
        t₀ ≫ ((E.app (TensorPower.PowerSheaf.tensorPowerModule L n)).hom ≫
          (Scheme.Modules.pullback f).map (Power.SectionTransitions.powerSectionTransition s n m)) := by
      simp only [t₀, Category.assoc, Iso.inv_hom_id_assoc]
    _ = t₀ ≫ ((Scheme.Modules.restrictFunctor f).map (Power.SectionTransitions.powerSectionTransition s n m) ≫
        (E.app (TensorPower.PowerSheaf.tensorPowerModule L (n + m))).hom) :=
      congrArg (fun a => t₀ ≫ a) (E.hom.naturality (Power.SectionTransitions.powerSectionTransition s n m)).symm
    _ = (t₀ ≫ (Scheme.Modules.restrictFunctor f).map (Power.SectionTransitions.powerSectionTransition s n m)) ≫
        (E.app (TensorPower.PowerSheaf.tensorPowerModule L (n + m))).hom := (Category.assoc _ _ _).symm
    _ = 0 := by rw [hm, zero_comp]

/-- 若两个分子在该图与 `D(s)` 的交集上一致，则施行适当的整体次数过渡后，
它们在整个图上一致。 -/
theorem affine_chart_power_equality
    (e : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj L) [IsIso e]
    (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ)
    (t t' : Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj (TensorPower.PowerSheaf.tensorPowerModule L n))
    (ht : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι t =
      Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι t') :
    ∃ m : ℕ, t ≫ (Scheme.Modules.pullback f).map (Power.SectionTransitions.powerSectionTransition s n m) =
      t' ≫ (Scheme.Modules.pullback f).map (Power.SectionTransitions.powerSectionTransition s n m) := by
  have hsub : Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι (t - t') =
      Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι t -
        Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing (Ample.LineBundles.pullbackSection f s)).ι t' :=
    pullbackSection_sub _ t t'
  obtain ⟨m, hm⟩ := affine_chart_power_annihilation f e s n (t - t')
    (hsub.trans (by rw [ht, sub_self]))
  exact ⟨m, sub_eq_zero.mp ((Preadditive.sub_comp t t' _).symm.trans hm)⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RestrictedPowerAnnihilation
