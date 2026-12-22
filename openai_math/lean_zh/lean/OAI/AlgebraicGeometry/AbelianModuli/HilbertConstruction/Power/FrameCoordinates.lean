import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.FrameRestriction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TensorPower.Units
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 标架坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.FrameCoordinates

noncomputable section

/-! 张量幂在线丛标架下的坐标。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {L : X.Modules}

/-- 将截面乘以标量自同态后取幂，所乘的标量自同态
也相应地取同次幂。 -/
theorem tensorPowerSection_scalar (a : End (Line.Bundles.structureModule X))
    (s : Line.Bundles.structureModule X ⟶ L) (n : ℕ) :
    TensorPower.Maps.tensorPowerSection (a ≫ s) n = (a ^ n) ≫ TensorPower.Maps.tensorPowerSection s n := by
  simp only [TensorPower.Maps.tensorPowerSection, TensorPower.Maps.tensorPowerMap_comp]
  rw [← TensorPower.Units.tensorPowerMap_unit_conjugation a n]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- 幂的坐标自同态等于原坐标自同态
的相应次幂。 -/
theorem frameCoordinateEnd_tensorPowerSection (s t : Line.Bundles.structureModule X ⟶ L)
    [IsIso s] (n : ℕ) :
    Frame.Coordinates.frameCoordinateEnd (TensorPower.Maps.tensorPowerSection s n) (TensorPower.Maps.tensorPowerSection t n) =
      (Frame.Coordinates.frameCoordinateEnd s t) ^ n := by
  have he : ((Frame.Coordinates.frameCoordinateEnd s t) ^ n) ≫ TensorPower.Maps.tensorPowerSection s n = TensorPower.Maps.tensorPowerSection t n :=
    (tensorPowerSection_scalar (Frame.Coordinates.frameCoordinateEnd s t) s n).symm.trans
      (congrArg (fun a => TensorPower.Maps.tensorPowerSection a n) (Frame.Coordinates.frameCoordinateEnd_frame s t))
  apply (cancel_mono (TensorPower.Maps.tensorPowerSection s n)).mp
  exact (Frame.Coordinates.frameCoordinateEnd_frame (TensorPower.Maps.tensorPowerSection s n) (TensorPower.Maps.tensorPowerSection t n)).trans he.symm

/-- 正则函数的通常幂是对应截面的张量幂
在诱导标架下的坐标。 -/
theorem frameCoordinate_tensorPowerSection (s t : Line.Bundles.structureModule X ⟶ L)
    [IsIso s] (n : ℕ) :
    Frame.Coordinates.frameCoordinate (TensorPower.Maps.tensorPowerSection s n) (TensorPower.Maps.tensorPowerSection t n) =
      (Frame.Coordinates.frameCoordinate s t) ^ n :=
  (congrArg (Frame.Coordinates.structureModuleEndValue X) (frameCoordinateEnd_tensorPowerSection s t n)).trans
    (map_pow (Frame.Coordinates.structureModuleEndValue X) (Frame.Coordinates.frameCoordinateEnd s t) n)

/-- 幂的坐标公式与到任意开子概形的限制相容。 -/
theorem frameCoordinate_tensorPowerSection_pullback (f : Y ⟶ X) [IsOpenImmersion f]
    (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] (n : ℕ) :
    Frame.Coordinates.frameCoordinate (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection s n))
      (Ample.LineBundles.pullbackSection f (TensorPower.Maps.tensorPowerSection t n)) = (f.appTop (Frame.Coordinates.frameCoordinate s t)) ^ n := by
  exact (Frame.FrameRestriction.frameCoordinate_pullback f (TensorPower.Maps.tensorPowerSection s n) (TensorPower.Maps.tensorPowerSection t n)).trans
    ((congrArg f.appTop (frameCoordinate_tensorPowerSection s t n)).trans
      (map_pow f.appTop.hom (Frame.Coordinates.frameCoordinate s t) n))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Power.FrameCoordinates
