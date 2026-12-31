import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.LiteralAffineCover
import Mathlib.AlgebraicGeometry.Gluing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 用约化覆盖判定态射相等 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ReducedCoverHomExt

noncomputable section

/-! 无须依赖任何乘积比较，实际的约化仿射覆盖
即可检测系数域上的态射是否相等。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k)))) (U : X.left.AffineOpenCover)

theorem dualReducedLiteralCover_hom_ext {Y : Over (Spec (.of k))}
    (f g : (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X ⟶ Y)
    (h : ∀ i : U.I₀,
      (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map
          (OpenChart.dualFamilyOpenInclusion k X (ChartGauge.dualFamilyChartAffineOpen k X U i).1) ≫ f =
        (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map
          (OpenChart.dualFamilyOpenInclusion k X (ChartGauge.dualFamilyChartAffineOpen k X U i).1) ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply (LiteralAffineCover.dualFamilyReducedAffineCover k X U).hom_ext
  intro i
  exact congrArg Over.Hom.left (h i)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.ReducedCoverHomExt
