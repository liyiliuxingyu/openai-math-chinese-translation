import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.RestrictionMaps
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Nonvanishing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 非消失性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing

noncomputable section

/-! 一个截面若在局部给出线丛的标架，也在那里给出其各个张量幂的标架。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : Y.Modules}

/-- 限制函子与拉回函子给出相同的局部可逆性条件。 -/
theorem isIso_restrict_map_iff (f : X ⟶ Y) [IsOpenImmersion f] (a : L ⟶ M) :
    IsIso ((Scheme.Modules.restrictFunctor f).map a) ↔
      IsIso ((Scheme.Modules.pullback f).map a) := by
  have h := congrArg (fun z => IsIso z) ((Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality a)
  simpa only [isIso_comp_right_iff, isIso_comp_left_iff] using h.to_iff

/-- 模态射的局部可逆性蕴含其张量幂的局部可逆性。 -/
theorem tensorPowerMap_pullback_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    (a : L ⟶ M) (n : ℕ) [IsIso ((Scheme.Modules.pullback f).map a)] :
    IsIso ((Scheme.Modules.pullback f).map (TensorPower.Maps.tensorPowerMap a n)) := by
  have : IsIso ((Scheme.Modules.restrictFunctor f).map a) :=
    (isIso_restrict_map_iff f a).mpr inferInstance
  exact (isIso_restrict_map_iff f (TensorPower.Maps.tensorPowerMap a n)).mp (TensorPower.RestrictionMaps.tensorPowerMap_restrict_isIso f a)

/-- 开子概形上的标架取幂后成为同一开子概形上的标架。 -/
theorem tensorPowerSection_pullback_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ) [IsIso (Ample.LineBundles.pullbackSection f s)] :
    IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n)) := by
  have : IsIso ((Scheme.Modules.pullback f).map s) :=
    (Section.Nonvanishing.isIso_pullbackSection_iff f s).mp inferInstance
  have : IsIso ((Scheme.Modules.pullback f).map (TensorPower.Maps.tensorPowerMap s n)) :=
    tensorPowerMap_pullback_isIso f s n
  apply (Section.Nonvanishing.isIso_pullbackSection_iff f (TensorPower.Maps.tensorPowerSection s n)).mpr
  simp only [TensorPower.Maps.tensorPowerSection, Functor.map_comp]
  infer_instance

/-- 截面取张量幂后，在它原来生成线丛的每一点处仍生成相应的张量幂。 -/
theorem sectionNonvanishing_le_tensorPowerSection (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ) :
    Ample.LineBundles.sectionNonvanishing s ≤ Ample.LineBundles.sectionNonvanishing (TensorPower.Maps.tensorPowerSection s n) := by
  apply sSup_le
  intro U hU
  have : IsIso (Ample.LineBundles.pullbackSection U.ι s) := hU
  apply le_sSup
  exact tensorPowerSection_pullback_isIso U.ι s n

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing
