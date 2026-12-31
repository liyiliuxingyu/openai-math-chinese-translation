import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGlobalProduct
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Global.ProductTransitionPrimitive
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 乘积的原上链判据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductPrimitiveCriterion

noncomputable section

/-! 对偶数上的光滑分离族是归一化乘积，当且仅当
其实际的仿射过渡上闭链有一条具体的原上链。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local irreducible] Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso DualOpen.CommonTransitions.affineChartProductOnOpen

theorem normalizedDualProduct_iff_transitionPrimitive (k : Type) [Field k]
    (X : Over (Spec (.of (DualNumber k)))) [Smooth X.hom] [IsSeparated X.hom]
    (U : X.left.AffineOpenCover) :
    (∃ e : X ≅ (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction k)).obj X),
      NormalizedDual.OpenProductData.NormalizesDualProductFiber k e) ↔
      ∃ a : ChartGauge.dualChartGaugeParameters k X U, ChartGaugePrimitive.IsDualChartGaugePrimitive k X U a := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨Global.ProductTransitionPrimitive.globalProductGaugeParameters k X U e he, Global.ProductTransitionPrimitive.globalProductGaugeParameters_primitive k X U e he⟩
  · rintro ⟨a, ha⟩
    obtain ⟨e, he, _⟩ := ChartGaugeGlobalProduct.exists_dualChartGaugeGlobalProduct k X U a ha
    exact ⟨e, he⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ProductPrimitiveCriterion
