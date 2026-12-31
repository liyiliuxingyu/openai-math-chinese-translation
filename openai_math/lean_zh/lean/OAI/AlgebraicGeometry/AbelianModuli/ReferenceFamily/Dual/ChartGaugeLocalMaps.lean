import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugePrimitive
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.LiteralAffineCover
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标图规范变换的局部映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeLocalMaps

noncomputable section

/-! 调整过的坐标图给出到整体特殊纤维所决定的乘积族的实际映射。
它们的限制由原来那些较小的仿射开集上同一批经过调整的
坐标图控制。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] CommonOpenFiber.dualCommonOpenFiber CommonOpenFiber.dualAffineCommonOpenFiber CommonOpenCoefficientRestriction.dualAffineCommonOpenMap
attribute [local implicit_reducible] ChartGauge.dualFamilyChartAffineOpen ChartGauge.dualChartGaugeParameters
attribute [local irreducible] DualOpen.CommonTransitions.affineChartProductOnOpen Normalized.SmoothAffineDualProduct.dualProductSpecialFiberIso

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k)))) [Smooth X.hom]
    (U : X.left.AffineOpenCover) (a : ChartGauge.dualChartGaugeParameters k X U)

def dualChartGaugeLocalMap (i : U.I₀) :
    OpenChart.dualFamilyOpenObject k X (ChartGauge.dualFamilyChartAffineOpen k X U i).1 ⟶
      (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection k)).obj ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction k)).obj X) :=
  (ChartGauge.dualChartGaugeOnOpen k X U a (ChartGauge.dualFamilyChartAffineOpen k X U i) i le_rfl).hom ≫
    (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection k)).map
      ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction k)).map
        (OpenChart.dualFamilyOpenInclusion k X (ChartGauge.dualFamilyChartAffineOpen k X U i).1))

theorem dualChartGaugeLocalMap_restrict (V : X.left.affineOpens) (i : U.I₀)
    (hi : V.1 ≤ (U.f i).opensRange) :
    OpenChart.dualFamilyOpenMap k X (show V.1 ≤ (ChartGauge.dualFamilyChartAffineOpen k X U i).1 from hi) ≫
        dualChartGaugeLocalMap k X U a i =
      (ChartGauge.dualChartGaugeOnOpen k X U a V i hi).hom ≫
        (Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection k)).map
          ((Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction k)).map (OpenChart.dualFamilyOpenInclusion k X V.1)) := by
  let P := Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseReduction k) ⋙ Over.pullback (ReferenceFamily.Smooth.AffineDualProduct.dualBaseProjection k)
  let W := ChartGauge.dualFamilyChartAffineOpen k X U i
  let j := OpenChart.dualFamilyOpenMap k X (show V.1 ≤ W.1 from hi)
  have hc : (ChartGauge.dualChartGaugeOnOpen k X U a V i hi).hom ≫ P.map j =
      j ≫ (ChartGauge.dualChartGaugeOnOpen k X U a W i le_rfl).hom :=
    ChartGauge.dualChartGaugeOnOpen_restriction k X U a hi i le_rfl
  change j ≫ ((ChartGauge.dualChartGaugeOnOpen k X U a W i le_rfl).hom ≫ P.map (OpenChart.dualFamilyOpenInclusion k X W.1)) = _
  calc
    j ≫ ((ChartGauge.dualChartGaugeOnOpen k X U a W i le_rfl).hom ≫ P.map (OpenChart.dualFamilyOpenInclusion k X W.1)) =
        ((ChartGauge.dualChartGaugeOnOpen k X U a V i hi).hom ≫ P.map j) ≫ P.map (OpenChart.dualFamilyOpenInclusion k X W.1) := by
      rw [hc, Category.assoc]
    _ = (ChartGauge.dualChartGaugeOnOpen k X U a V i hi).hom ≫ P.map (j ≫ OpenChart.dualFamilyOpenInclusion k X W.1) := by
      rw [P.map_comp, Category.assoc]
    _ = (ChartGauge.dualChartGaugeOnOpen k X U a V i hi).hom ≫ P.map (OpenChart.dualFamilyOpenInclusion k X V.1) := by
      rw [OpenChart.dualFamilyOpenMap_inclusion]

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ChartGaugeLocalMaps
