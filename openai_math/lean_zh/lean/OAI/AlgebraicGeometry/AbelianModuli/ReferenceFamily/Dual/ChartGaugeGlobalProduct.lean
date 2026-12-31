import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGluedFiber
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGluedOpen
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.NormalizedDual.ProductIsoExistence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 由坐标图规范变换得到的整体乘积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGlobalProduct

noncomputable section

/-! 对所构造的仿射过渡上闭链，给定一条具体的原上链，就能在原来的
对偶数基底上得到实际的整体乘积同构。它在实际的特殊纤维上
已归一化，并且保留了经黏合得到的那个确切的映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local irreducible] Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso DualOpen.CommonTransitions.affineChartProductOnOpen

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k)))) [Smooth X.hom] [IsSeparated X.hom]
    (U : X.left.AffineOpenCover) (a : ChartGauge.dualChartGaugeParameters k X U) (ha : ChartGaugePrimitive.IsDualChartGaugePrimitive k X U a)

theorem exists_dualChartGaugeGlobalProduct :
    type_of% (NormalizedDual.ProductIsoExistence.exists_normalized_dualProductIso_of_openCharts k X (ChartGaugeGluing.dualChartGaugeGluedMap k X U a ha)
      (ChartGaugeGluedFiber.dualChartGaugeGluedMap_normalized k X U a ha) (LiteralAffineCover.dualFamilyLiteralAffineCover k X U)
      (ChartGaugeGluedOpen.dualChartGaugeGluedMap_chart_open k X U a ha)) :=
  NormalizedDual.ProductIsoExistence.exists_normalized_dualProductIso_of_openCharts k X (ChartGaugeGluing.dualChartGaugeGluedMap k X U a ha)
    (ChartGaugeGluedFiber.dualChartGaugeGluedMap_normalized k X U a ha) (LiteralAffineCover.dualFamilyLiteralAffineCover k X U)
    (ChartGaugeGluedOpen.dualChartGaugeGluedMap_chart_open k X U a ha)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGlobalProduct
