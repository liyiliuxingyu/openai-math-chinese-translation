import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.AffineDerivationPresheaf
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.OpenConormalCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 余法坐标中的包含映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualAffine.ConormalInclusions

noncomputable section

/-! 实际仿射开子概形的系数概形嵌入实际的特殊纤维。
这些包含映射与已有的系数限制映射
彼此交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] Dual.CommonOpenFiber.dualCommonOpenFiber Dual.CommonOpenFiber.dualAffineCommonOpenFiber

variable (k : Type) [Field k] (X : Over (Spec (.of (DualNumber k))))

abbrev dualFamilySpecialFiberObject : Over (Spec (.of k)) :=
  (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X

def dualAffineCommonOpenInclusion (V : X.left.affineOpens) :
    Dual.CommonOpenFiber.dualAffineCommonOpenFiber k X V ⟶ (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).obj X :=
  (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map (Dual.OpenChart.dualFamilyOpenInclusion k X V.1)

instance dualAffineCommonOpenInclusion_open (V : X.left.affineOpens) :
    IsOpenImmersion (dualAffineCommonOpenInclusion k X V).left := by
  have := Dual.OpenChart.dualFamilyOpenInclusion_open k X V.1
  exact OverPullbackCartesianMap.overPullback_map_open (Smooth.AffineDualProduct.dualBaseReduction k) (Dual.OpenChart.dualFamilyOpenInclusion k X V.1)

theorem dualAffineCommonOpenInclusion_natural {V W : X.left.affineOpens} (h : V.1 ≤ W.1) :
    Dual.CommonOpenCoefficientRestriction.dualAffineCommonOpenMap k X h ≫ dualAffineCommonOpenInclusion k X W =
      dualAffineCommonOpenInclusion k X V := by
  change (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map (Dual.OpenChart.dualFamilyOpenMap k X h) ≫
      (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map (Dual.OpenChart.dualFamilyOpenInclusion k X W.1) =
    (Over.pullback (Smooth.AffineDualProduct.dualBaseReduction k)).map (Dual.OpenChart.dualFamilyOpenInclusion k X V.1)
  rw [← CategoryTheory.Functor.map_comp, Dual.OpenChart.dualFamilyOpenMap_inclusion]

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.DualAffine.ConormalInclusions
