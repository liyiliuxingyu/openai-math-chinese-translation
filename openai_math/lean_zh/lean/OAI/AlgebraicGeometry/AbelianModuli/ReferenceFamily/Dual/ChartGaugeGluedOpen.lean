import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeLocalOpen
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标图规范变换黏合后的开浸入 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGluedOpen

noncomputable section

/-! 黏合得到的实际映射在每张原仿射坐标图上都是开浸入，
因为其限制就是此前构造的局部坐标图映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k)))) [Smooth X.hom] [IsSeparated X.hom]
    (U : X.left.AffineOpenCover) (a : ChartGauge.dualChartGaugeParameters k X U) (ha : ChartGaugePrimitive.IsDualChartGaugePrimitive k X U a)

theorem dualChartGaugeGluedMap_chart_open (i : U.I₀) :
    IsOpenImmersion ((LiteralAffineCover.dualFamilyLiteralAffineCover k X U).f i ≫ (ChartGaugeGluing.dualChartGaugeGluedMap k X U a ha).left) := by
  have h : (LiteralAffineCover.dualFamilyLiteralAffineCover k X U).f i ≫ (ChartGaugeGluing.dualChartGaugeGluedMap k X U a ha).left =
      (ChartGaugeLocalMaps.dualChartGaugeLocalMap k X U a i).left :=
    congrArg Over.Hom.left (ChartGaugeGluing.dualChartGaugeGluedMap_fac k X U a ha i)
  exact h.symm ▸ ChartGaugeLocalOpen.dualChartGaugeLocalMap_open k X U a i

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeGluedOpen
