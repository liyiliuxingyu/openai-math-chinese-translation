import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.IsoReduced
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductReductionIsomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 乘积同构的存在性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductIsoExistence

noncomputable section

/-! 若一个实际的归一化映射具有开局部坐标图，则在基底上
存在一个同构，其映射正是原来的映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local irreducible] Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso

theorem exists_dualProductIso_of_normalized_openCharts (k : Type) [Field k]
    (X : Over (Spec (.of (DualNumber k))))
    (f : X ⟶ (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X))
    (hf : (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map f ≫
      (Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso k).hom.app ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X) = 𝟙 _)
    (U : X.left.OpenCover) (hU : ∀ i : U.I₀, IsOpenImmersion (U.f i ≫ f.left)) :
    ∃ e : X ≅ (Over.pullback (Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X),
      e.hom = f := by
  have hred := ProductReductionIsomorphism.dualProductMap_reduction_isIso k X f hf
  exact ⟨IsoReduced.dualProductIsoWithReducedIso k X f hred U hU, IsoReduced.dualProductIsoWithReducedIso_hom k X f hred U hU⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductIsoExistence
