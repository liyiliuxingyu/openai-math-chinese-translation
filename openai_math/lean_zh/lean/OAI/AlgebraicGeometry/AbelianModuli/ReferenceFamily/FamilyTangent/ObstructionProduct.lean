import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.NormalizedProduct
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.PrimitiveCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 障碍与乘积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.ObstructionProduct

noncomputable section

/-! 所构造的复线性基底切向障碍取零值时，得到一个实际的整体乘积，
它在实际特殊纤维上已经归一化。
这里不预设整体平凡化或下降数据。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (X : Over (Spec (.of R))) [Smooth X.hom] [IsSeparated X.hom]
    [IsIntegral (TangentBasePoint.fixedFamilyFiber ℂ R X).left] [Smooth (TangentBasePoint.fixedFamilyFiber ℂ R X).hom]
    [GrpObj (TangentBasePoint.fixedFamilyFiber ℂ R X)] (U : X.left.AffineOpenCover)

local instance familyProductH1_complexModule :
    Module ℂ (SheafCohomology.AffineH.Projective.H (HilbertConstruction.Line.Bundles.structureModule (TangentBasePoint.fixedFamilyFiber ℂ R X).left) 1) :=
  StructureComplexScalars.structureH1ComplexModule (TangentBasePoint.fixedFamilyFiber ℂ R X)

theorem familyBaseTangentObstruction_zero_product (d : Derivation ℂ R ℂ)
    (h : Family.BaseTangentObstruction.familyBaseTangentObstruction R X U d = 0) :
    ∃ e : TangentBasePoint.tangentFamily ℂ R X d ≅ (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection ℂ)).obj
      ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction ℂ)).obj (TangentBasePoint.tangentFamily ℂ R X d)),
      NormalizedDual.OpenProductData.NormalizesDualProductFiber ℂ e := by
  obtain ⟨a, ha⟩ := Primitives.familyTangentDerivationPrimitive_of_obstruction_zero R X U d h
  exact ⟨NormalizedProduct.familyTangentNormalizedProduct R X U d a ha,
    NormalizedProduct.familyTangentNormalizedProduct_normalized R X U d a ha⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.ObstructionProduct
