import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Frames
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.Coordinates

noncomputable section

/-! 线丛标架下的正则坐标及其标架变换恒等式。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {L : X.Modules}

/-- 把结构模自同态送到其整体标量的映射是环同态。 -/
def structureModuleEndValue (X : Scheme.{u}) : End (Line.Bundles.structureModule X) →+* Γ(X, ⊤) where
  toFun a := a.app ⊤ (1 : Γ(X, ⊤))
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b :=
    (TensorPower.Units.structureModuleEnd_app a ⊤ (show Γ(X, ⊤) from b.app ⊤ (1 : Γ(X, ⊤)))).trans
      (mul_comm (show Γ(X, ⊤) from b.app ⊤ (1 : Γ(X, ⊤)))
        (show Γ(X, ⊤) from a.app ⊤ (1 : Γ(X, ⊤))))

/-- 将截面用整体标架表示所得到的自同态。 -/
def frameCoordinateEnd (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] : End (Line.Bundles.structureModule X) :=
  t ≫ inv s

/-- 给出截面在一个标架下的坐标的整体正则函数。 -/
def frameCoordinate (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] : Γ(X, ⊤) :=
  structureModuleEndValue X (frameCoordinateEnd s t)

theorem frameCoordinateEnd_frame (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] :
    frameCoordinateEnd s t ≫ s = t := by
  simp only [frameCoordinateEnd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

@[simp]
theorem frameCoordinate_self (s : Line.Bundles.structureModule X ⟶ L) [IsIso s] : frameCoordinate s s = 1 := by
  change structureModuleEndValue X (s ≫ inv s) = 1
  rw [IsIso.hom_inv_id]
  exact map_one (structureModuleEndValue X)

/-- 两个标架之间的转移函数是单位。 -/
theorem frameCoordinate_isUnit (s t : Line.Bundles.structureModule X ⟶ L) [IsIso s] [IsIso t] :
    IsUnit (frameCoordinate s t) := by
  have : IsIso (frameCoordinateEnd s t) := by dsimp [frameCoordinateEnd]; infer_instance
  exact ((isUnit_iff_isIso (frameCoordinateEnd s t)).mpr this).map (structureModuleEndValue X)

/-- 变换标架时，每个坐标都乘以同一个转移函数。 -/
theorem frameCoordinate_change (s t r : Line.Bundles.structureModule X ⟶ L) [IsIso s] [IsIso t] :
    frameCoordinate s r = frameCoordinate s t * frameCoordinate t r := by
  have he : frameCoordinateEnd s r = frameCoordinateEnd s t * frameCoordinateEnd t r := by
    change r ≫ inv s = (r ≫ inv t) ≫ (t ≫ inv s)
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  exact (congrArg (structureModuleEndValue X) he).trans (map_mul (structureModuleEndValue X) _ _)

/-- 截面之比的构造给出的正是以其分母为典范标架时的正则坐标。 -/
theorem sectionRatio_eq_frameCoordinate (s t : Line.Bundles.structureModule X ⟶ L) :
    Section.Frames.sectionRatio s t = frameCoordinate
      (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι s)
      (Ample.LineBundles.pullbackSection (Ample.LineBundles.sectionNonvanishing s).ι t) := by
  simp only [Section.Frames.sectionRatio, frameCoordinate, structureModuleEndValue,
    Section.Frames.sectionRatioEnd, frameCoordinateEnd, Section.Frames.sectionFrameIso, asIso_inv]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Frame.Coordinates
