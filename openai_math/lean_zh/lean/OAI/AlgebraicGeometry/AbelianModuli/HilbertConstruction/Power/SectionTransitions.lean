import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.PowerMultiplication
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.Nonvanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.FrameRestriction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的过渡映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.SectionTransitions

noncomputable section

/-!
反复乘以一个截面及在其非消失开集上
保持比值的性质。过渡映射是全局幂层之间的态射。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L M : Y.Modules}

theorem pullbackSection_postcomp (f : X ⟶ Y) (s : Line.Bundles.structureModule Y ⟶ L) (a : L ⟶ M) :
    Ample.LineBundles.pullbackSection f (s ≫ a) = Ample.LineBundles.pullbackSection f s ≫ (Scheme.Modules.pullback f).map a := by
  simp only [Ample.LineBundles.pullbackSection, Functor.map_comp, Category.assoc]

/-- 将一个局部标架映到另一个局部标架的模映射在该开集上可逆。 -/
theorem pullback_map_isIso_of_frames (f : X ⟶ Y)
    (s : Line.Bundles.structureModule Y ⟶ L) (s' : Line.Bundles.structureModule Y ⟶ M) (a : L ⟶ M)
    (ha : s ≫ a = s') [IsIso (Ample.LineBundles.pullbackSection f s)] [IsIso (Ample.LineBundles.pullbackSection f s')] :
    IsIso ((Scheme.Modules.pullback f).map a) := by
  have he : Ample.LineBundles.pullbackSection f s ≫ (Scheme.Modules.pullback f).map a = Ample.LineBundles.pullbackSection f s' :=
    (pullbackSection_postcomp f s a).symm.trans (congrArg (Ample.LineBundles.pullbackSection f) ha)
  have : IsIso (Ample.LineBundles.pullbackSection f s ≫ (Scheme.Modules.pullback f).map a) := he.symm ▸ inferInstance
  exact (isIso_comp_left_iff _ _).mp this

/-- 将分母标架映到新标架的映射保持所有截面之比。 -/
theorem frameCoordinate_pullback_postcomp (f : X ⟶ Y)
    (s : Line.Bundles.structureModule Y ⟶ L) (s' : Line.Bundles.structureModule Y ⟶ M) (a : L ⟶ M)
    (ha : s ≫ a = s') (t : Line.Bundles.structureModule Y ⟶ L)
    [IsIso (Ample.LineBundles.pullbackSection f s)] [IsIso (Ample.LineBundles.pullbackSection f s')] :
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f s') (Ample.LineBundles.pullbackSection f (t ≫ a)) =
      Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t) := by
  have hi : IsIso ((Scheme.Modules.pullback f).map a) := pullback_map_isIso_of_frames f s s' a ha
  have he : Ample.LineBundles.pullbackSection f s ≫ (Scheme.Modules.pullback f).map a = Ample.LineBundles.pullbackSection f s' :=
    (pullbackSection_postcomp f s a).symm.trans (congrArg (Ample.LineBundles.pullbackSection f) ha)
  have ht := (pullbackSection_postcomp f t a).symm
  exact (Frame.FrameRestriction.frameCoordinate_congr he ht).symm.trans
    (Frame.FrameRestriction.frameCoordinate_targetIso (Ample.LineBundles.pullbackSection f s) (Ample.LineBundles.pullbackSection f t)
      (asIso ((Scheme.Modules.pullback f).map a)))

/-- 迭代乘法使幂的次数增加指定的数值。 -/
def powerSectionTransition (s : Line.Bundles.structureModule Y ⟶ L) (n : ℕ) :
    (m : ℕ) → (TensorPower.PowerSheaf.tensorPowerModule L n ⟶ TensorPower.PowerSheaf.tensorPowerModule L (n + m))
  | 0 => 𝟙 _
  | m + 1 => powerSectionTransition s n m ≫ Section.PowerMultiplication.multiplyPowerBySection s (n + m)

theorem tensorPowerSection_transition (s : Line.Bundles.structureModule Y ⟶ L) (n m : ℕ) :
    TensorPower.Maps.tensorPowerSection s n ≫ SectionTransitions.powerSectionTransition s n m = TensorPower.Maps.tensorPowerSection s (n + m) := by
  induction m with
  | zero => simp only [SectionTransitions.powerSectionTransition, Nat.add_zero, Category.comp_id]
  | succ m ih =>
    change TensorPower.Maps.tensorPowerSection s n ≫ (SectionTransitions.powerSectionTransition s n m ≫ Section.PowerMultiplication.multiplyPowerBySection s (n + m)) = _
    rw [← Category.assoc, ih, Section.PowerMultiplication.tensorPowerSection_multiply]
    rfl

/-- 在原截面构成标架之处，次数间的过渡映射均可逆。 -/
theorem powerSectionTransition_pullback_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection f s)] (n m : ℕ) :
    IsIso ((Scheme.Modules.pullback f).map (SectionTransitions.powerSectionTransition s n m)) := by
  have : IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n)) := Nonvanishing.tensorPowerSection_pullback_isIso f s n
  have : IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s (n + m))) :=
    Nonvanishing.tensorPowerSection_pullback_isIso f s (n + m)
  exact pullback_map_isIso_of_frames f _ _ _ (tensorPowerSection_transition s n m)

/-- 将分子乘以 `s` 以提高次数，在非消失开集上它与
`s` 的相应次幂之比保持不变。 -/
theorem frameCoordinate_powerSectionTransition (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Line.Bundles.structureModule Y ⟶ L) [IsIso (Ample.LineBundles.pullbackSection f s)] (n m : ℕ)
    (t : Line.Bundles.structureModule Y ⟶ TensorPower.PowerSheaf.tensorPowerModule L n) :
    letI := Nonvanishing.tensorPowerSection_pullback_isIso f s n
    letI := Nonvanishing.tensorPowerSection_pullback_isIso f s (n + m)
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s (n + m)))
      (Ample.LineBundles.pullbackSection f (t ≫ SectionTransitions.powerSectionTransition s n m)) =
        Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n)) (Ample.LineBundles.pullbackSection f t) := by
  have : IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n)) := Nonvanishing.tensorPowerSection_pullback_isIso f s n
  have : IsIso (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s (n + m))) :=
    Nonvanishing.tensorPowerSection_pullback_isIso f s (n + m)
  exact frameCoordinate_pullback_postcomp f _ _ _ (tensorPowerSection_transition s n m) t

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.SectionTransitions
