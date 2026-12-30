import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.OverAlgebraIsomorphism
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Smooth.AffineDualProduct
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AffineProduct.Coordinates

noncomputable section

/-! 仿射纤维的实际乘积在完整的对偶数基底上有张量积坐标。
重构代数自同构时，保留了这些乘积的概形自同构
所对应的具体映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k : Type) [CommRing k] (X : Over (Spec (.of k))) [IsAffine X.left]

local instance affineProductCoordinates_tensorCommRing :
    CommRing (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) :=
  Algebra.TensorProduct.instCommRing (R := k) (A := DualNumber k) (B := HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X)

def affineProductCoordinates :
    (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj X ≅
      EtaleSplittingAt.EtaleSplitting.affineOver (DualNumber k) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) := by
  let A := HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X
  let a : X ≅ EtaleSplittingAt.EtaleSplitting.affineOver k A := HilbertConstruction.Affine.OverChartPoints.affineOverIso k X
  exact (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).mapIso a ≪≫
    (EtaleSplittingAt.EtaleSplitting.affineBaseChangeIso k A (DualNumber k)).symm

variable (e : (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj X ≅
  (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj X)

def affineProductCoordinateAutomorphism :=
  (affineProductCoordinates k X).symm ≪≫ e ≪≫ affineProductCoordinates k X

def affineProductAutomorphismAlgebra :=
  Affine.OverAlgebraIsomorphism.affineOverIsoAlgebraEquiv (DualNumber k)
    (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X)
    (affineProductCoordinateAutomorphism k X e)

theorem affineProductAutomorphismAlgebra_spec :
    Spec.map (CommRingCat.ofHom (affineProductAutomorphismAlgebra k X e).toRingHom) =
      (affineProductCoordinateAutomorphism k X e).hom.left :=
  Affine.OverAlgebraIsomorphism.affineOverIsoAlgebraEquiv_spec (DualNumber k)
    (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X)
    (affineProductCoordinateAutomorphism k X e)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AffineProduct.Coordinates
