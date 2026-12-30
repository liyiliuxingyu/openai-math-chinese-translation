import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AffineProduct.Coordinates
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.OverAlgebraIsomorphism
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Tensor.AutomorphismFiberIdentity
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FunctorFixedAutomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 代数自同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AffineProduct.AlgebraAutomorphisms

noncomputable section

/-! 实际的张量积代数自同构给出原仿射概形乘积的自同构。
重构恰好恢复原来的代数映射，
保持约化的自同构在概形的实际特殊纤维上为恒等映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

variable (k : Type) [Field k] (X : Over (Spec (.of k))) [IsAffine X.left]

local instance affineProductAlgebraAutomorphisms_tensorCommRing :
    CommRing (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) :=
  Algebra.TensorProduct.instCommRing (R := k) (A := DualNumber k) (B := HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X)

variable (e : (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) ≃ₐ[DualNumber k]
  (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X))

def affineProductAlgebraAutomorphism :
    (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj X ≅ (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj X :=
  Coordinates.affineProductCoordinates k X ≪≫
    EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) e ≪≫
      (Coordinates.affineProductCoordinates k X).symm

theorem affineProductAlgebraAutomorphism_coordinates :
    Coordinates.affineProductCoordinateAutomorphism k X (affineProductAlgebraAutomorphism k X e) =
      EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) e := by
  apply Iso.ext
  simp only [Coordinates.affineProductCoordinateAutomorphism, affineProductAlgebraAutomorphism,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem affineProductAlgebraAutomorphism_algebra :
    Coordinates.affineProductAutomorphismAlgebra k X (affineProductAlgebraAutomorphism k X e) = e := by
  unfold Coordinates.affineProductAutomorphismAlgebra
  rw [affineProductAlgebraAutomorphism_coordinates]
  exact Affine.OverAlgebraIsomorphism.affineOverIsoAlgebraEquiv_affineAlgIso (DualNumber k)
    (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) e

theorem affineProductAlgebraAutomorphism_fiberIdentity
    (he : ∀ u, Dual.TensorReduction.dualTensorReduction k (HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) (e u) =
      Dual.TensorReduction.dualTensorReduction k (HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) u) :
    (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map (affineProductAlgebraAutomorphism k X e).hom = 𝟙 _ :=
  FunctorFixedAutomorphisms.functor_map_conjugate_identity (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)) (Coordinates.affineProductCoordinates k X).symm
    (EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[k] HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) e)
    (Tensor.AutomorphismFiberIdentity.tensorAlgebraAutomorphism_fiberIdentity k (HilbertConstruction.Affine.OverChartPoints.affineOverAlgebra k X) e he)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.AffineProduct.AlgebraAutomorphisms
