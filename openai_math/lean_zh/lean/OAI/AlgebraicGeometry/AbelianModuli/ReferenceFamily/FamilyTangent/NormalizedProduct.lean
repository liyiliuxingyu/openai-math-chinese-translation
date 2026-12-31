import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.GlobalProduct
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Product.IsoReidentifiedFiber
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 归一化乘积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.NormalizedProduct

noncomputable section

/-! 通过粘合构造的乘积可以在切向族自身的实际特殊纤维上
归一化。这里使用已经证明的函子性纤维比较，
并保留一个实际的整体同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra R ℂ] [IsScalarTower ℂ R ℂ]
    (X : Over (Spec (.of R))) [Smooth X.hom] [IsSeparated X.hom]
    (U : X.left.AffineOpenCover) (d : Derivation ℂ R ℂ)
    (a : Primitives.fixedFamilyDerivationGauges R X U) (ha : Primitives.IsFamilyTangentDerivationPrimitive R X U d a)

attribute [local irreducible] GlobalProduct.familyTangentGlobalProduct Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso

def familyTangentNormalizedProduct : TangentBasePoint.tangentFamily ℂ R X d ≅
    (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection ℂ)).obj
      ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction ℂ)).obj (TangentBasePoint.tangentFamily ℂ R X d)) :=
  Product.IsoReidentifiedFiber.productIsoCanonicalFiber (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection ℂ))
    (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction ℂ)) (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso ℂ)
    (TangentBasePoint.tangentFamily ℂ R X d) (TangentBasePoint.fixedFamilyFiber ℂ R X) (GlobalProduct.familyTangentGlobalProduct R X U d a ha)

theorem familyTangentNormalizedProduct_normalized :
    NormalizedDual.OpenProductData.NormalizesDualProductFiber ℂ (familyTangentNormalizedProduct R X U d a ha) :=
  Product.IsoReidentifiedFiber.productIsoCanonicalFiber_normalized (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection ℂ))
    (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction ℂ)) (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso ℂ)
    (TangentBasePoint.tangentFamily ℂ R X d) (TangentBasePoint.fixedFamilyFiber ℂ R X) (GlobalProduct.familyTangentGlobalProduct R X U d a ha)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FamilyTangent.NormalizedProduct
