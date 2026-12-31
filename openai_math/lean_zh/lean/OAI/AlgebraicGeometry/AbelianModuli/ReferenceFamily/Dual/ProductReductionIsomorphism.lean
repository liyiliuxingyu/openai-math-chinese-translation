import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.NormalizedProduct.ReductionIso
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Normalized.SmoothAffineDualProduct
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 乘积的约化同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductReductionIsomorphism

/-! 一个到实际乘积的映射若具有指定的典范归一化，
则在实际特殊纤维上诱导同构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local irreducible] Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso

theorem dualProductMap_reduction_isIso (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k))))
    (f : X ⟶ (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X))
    (hf : (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f ≫
      (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k).hom.app ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X) = 𝟙 _) :
    IsIso ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f) :=
  NormalizedProduct.ReductionIso.normalizedProductMap_reduction_isIso (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k))
    (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)) (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k) (X := X) f hf

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductReductionIsomorphism
