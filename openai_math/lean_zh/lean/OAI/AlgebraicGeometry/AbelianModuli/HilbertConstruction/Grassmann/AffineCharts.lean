import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.ChartRepresentability
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射坐标图 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.AffineCharts

noncomputable section

/-! 参数化有限自由 Grassmann 商坐标图的具体仿射概形。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] (k l : ℕ)

/-- 一张 Grassmann 坐标图的矩阵坐标的仿射概形。 -/
def grassmannAffineChart : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (Opposite.op (ChartRepresentability.grassmannChartCoordinateAlgebra R k l))

instance grassmannAffineChart_isAffine : IsAffine (grassmannAffineChart R k l).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin k × Fin l) R))))

/-- 该坐标图在其系数环上光滑。 -/
theorem grassmannAffineChart_smooth : Smooth (grassmannAffineChart R k l).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom
    (algebraMap R (MvPolynomial (Fin k × Fin l) R))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr
    (show Algebra.Smooth R (MvPolynomial (Fin k × Fin l) R) from ⟨inferInstance, inferInstance⟩)

/-- 从仿射测试概形到该坐标图的映射恰好分类商坐标图中的点。 -/
def grassmannAffineChartHomEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (Opposite.op A) ⟶ grassmannAffineChart R k l) ≃
      Charts.GrassmannChart A (Fin l → A) k :=
  (algSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv.symm.trans
    ((opEquiv _ _).trans (ChartRepresentability.grassmannChartCorepresentable R k l).homEquiv)

/-- 坐标图中给定的商确定到实际仿射坐标图概形的唯一映射。 -/
theorem grassmannAffineChart_existsUnique_map (A : CommAlgCat.{u} R)
    (c : Charts.GrassmannChart A (Fin l → A) k) :
    ∃! f : (algSpec (CommRingCat.of R)).obj (Opposite.op A) ⟶ grassmannAffineChart R k l,
      grassmannAffineChartHomEquiv R k l A f = c := by
  let e := grassmannAffineChartHomEquiv R k l A
  refine ⟨e.symm c, e.apply_symm_apply c, ?_⟩
  intro f hf
  exact e.injective (hf.trans (e.apply_symm_apply c).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.AffineCharts
