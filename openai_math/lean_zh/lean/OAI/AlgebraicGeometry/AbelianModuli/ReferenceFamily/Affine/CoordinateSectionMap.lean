import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.OverMorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标与截面映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.CoordinateSectionMap

noncomputable section

/-! 仿射概形映射对应的坐标代数同态
就是原来整体截面上的拉回。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [CommRing k] {X Y : Over (Spec (.of k))}
    [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y)

theorem affineCoordinateMap_toRingHom : (HilbertConstruction.Affine.OverMorphisms.affineOverMap k f).toRingHom = f.left.appTop.hom := by
  have hs : Spec.map (CommRingCat.ofHom (HilbertConstruction.Affine.OverMorphisms.affineOverMap k f).toRingHom) = Spec.map f.left.appTop := by
    calc
      _ = X.left.isoSpec.inv ≫ f.left ≫ Y.left.isoSpec.hom := HilbertConstruction.Affine.OverMorphisms.affineOverMap_spec k f
      _ = _ := by
        rw [← Scheme.isoSpec_hom_naturality f.left]
        simp only [Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)

theorem affineCoordinateMap_apply (a : HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k Y) :
    HilbertConstruction.Affine.OverMorphisms.affineOverMap k f a = f.left.appTop a :=
  RingHom.congr_fun (affineCoordinateMap_toRingHom k f) a

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.CoordinateSectionMap
