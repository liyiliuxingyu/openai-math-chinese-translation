import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Units
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.LineBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量幂的非消失轨迹 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.PowerLocus

noncomputable section

/-! 线丛截面的非消失开集在取任意正次张量幂时保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : Y.Modules}

/-- 典范的限制比较同构可以双向传递可逆性。 -/
theorem isIso_tensorPowerMap_restrict_iff (f : X ⟶ Y) [IsOpenImmersion f]
    (a : L ⟶ M) (n : ℕ) :
    IsIso (TensorPower.Maps.tensorPowerMap ((Scheme.Modules.restrictFunctor f).map a) n) ↔
      IsIso ((Scheme.Modules.restrictFunctor f).map (TensorPower.Maps.tensorPowerMap a n)) := by
  have h := congrArg (fun z => IsIso z) (TensorPower.RestrictionMaps.tensorPowerRestrictIso_naturality (n := n) f a)
  simpa only [isIso_comp_right_iff, isIso_comp_left_iff] using h.to_iff

/-- 截面标架可限制到任意更小的开子概形。 -/
theorem pullbackSection_isIso_of_le {U V : Y.Opens} (h : V ≤ U)
    (s : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection U.ι s)] :
    IsIso (Ample.LineBundles.pullbackSection V.ι s) := by
  have ht : IsIso (Ample.LineBundles.pullbackSection (Y.homOfLE h ≫ U.ι) s) :=
    (Nonvanishing.isIso_pullbackSection_comp_iff U.ι (Y.homOfLE h) s).mp inferInstance
  exact (congrArg (fun a : V.toScheme ⟶ Y => IsIso (Ample.LineBundles.pullbackSection a s))
    (Y.homOfLE_ι h)).mp ht

/-- 若截面的某个正次幂构成标架，则在其线丛已平凡化的每个开集上，
该截面本身也必定构成标架。 -/
theorem section_isIso_of_tensorPowerSection {L : Line.Bundles.LineBundle Y}
    (s : Line.Bundles.structureModule Y ⟶ L.sheaf) (n : ℕ) (hn : 0 < n) (U : Y.Opens)
    (e : (Scheme.Modules.pullback U.ι).obj L.sheaf ≅ Line.Bundles.structureModule U.toScheme)
    [IsIso (Ample.LineBundles.pullbackSection U.ι (TensorPower.Maps.tensorPowerSection s n))] :
    IsIso (Ample.LineBundles.pullbackSection U.ι s) := by
  have hsp : IsIso ((Scheme.Modules.pullback U.ι).map (TensorPower.Maps.tensorPowerSection s n)) :=
    (Nonvanishing.isIso_pullbackSection_iff U.ι _).mp inferInstance
  have hp : IsIso ((Scheme.Modules.pullback U.ι).map (TensorPower.Maps.tensorPowerMap s n)) := by
    simpa only [TensorPower.Maps.tensorPowerSection, Functor.map_comp, isIso_comp_left_iff] using hsp
  have hr : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (TensorPower.Maps.tensorPowerMap s n)) :=
    (Power.Nonvanishing.isIso_restrict_map_iff U.ι _).mpr hp
  have : IsIso (TensorPower.Maps.tensorPowerMap ((Scheme.Modules.restrictFunctor U.ι).map s) n) :=
    (isIso_tensorPowerMap_restrict_iff U.ι s n).mpr hr
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map s) :=
    TensorPower.Units.isIso_of_tensorPowerMap_of_frames _ n hn
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app (Line.Bundles.structureModule Y) ≪≫
        Line.Bundles.structureModulePullbackIso U.ι)
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.sheaf ≪≫ e)
  exact (Nonvanishing.isIso_pullbackSection_iff U.ι s).mpr ((Power.Nonvanishing.isIso_restrict_map_iff U.ι s).mp this)

/-- 线丛截面的正次幂与原截面的非消失开集完全相同。 -/
theorem sectionNonvanishing_tensorPowerSection {L : Line.Bundles.LineBundle Y}
    (s : Line.Bundles.structureModule Y ⟶ L.sheaf) (n : ℕ) (hn : 0 < n) :
    Ample.LineBundles.sectionNonvanishing (TensorPower.Maps.tensorPowerSection s n) = Ample.LineBundles.sectionNonvanishing s := by
  apply le_antisymm
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := TopologicalSpace.Opens.mem_sSup.mp hx
    change Y.Opens at U
    have : IsIso (Ample.LineBundles.pullbackSection U.ι (TensorPower.Maps.tensorPowerSection s n)) := hU
    obtain ⟨V, hxV, ⟨e⟩⟩ := L.locallyTrivial x
    have : IsIso (Ample.LineBundles.pullbackSection (U ⊓ V).ι (TensorPower.Maps.tensorPowerSection s n)) :=
      pullbackSection_isIso_of_le inf_le_left (TensorPower.Maps.tensorPowerSection s n)
    have hs : IsIso (Ample.LineBundles.pullbackSection (U ⊓ V).ι s) :=
      section_isIso_of_tensorPowerSection s n hn (U ⊓ V) (L.frameRestrict inf_le_right e)
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨U ⊓ V, hs, ⟨hxU, hxV⟩⟩
  · exact Power.Nonvanishing.sectionNonvanishing_le_tensorPowerSection s n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.PowerLocus
