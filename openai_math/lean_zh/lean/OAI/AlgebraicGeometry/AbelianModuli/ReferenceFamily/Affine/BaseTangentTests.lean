import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.TangentBasePoint
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 基底的切向测试 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.BaseTangentTests

noncomputable section

/-! 将实际切向量视为系数域上的测试映射。
零向量对应常值约化，测试映射的相等性
可以检测原导子的相等性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable (k : Type) [Field k]

def affineDualConstant : EtaleSplittingAt.EtaleSplitting.affineOver k (DualNumber k) ⟶ EtaleSplittingAt.EtaleSplitting.affineOver k (DualNumber k) :=
  Over.homMk (Smooth.AffineDualProduct.dualBaseProjection k ≫ Smooth.AffineDualProduct.dualBaseReduction k) (by
    change (Smooth.AffineDualProduct.dualBaseProjection k ≫ Smooth.AffineDualProduct.dualBaseReduction k) ≫ Smooth.AffineDualProduct.dualBaseProjection k = Smooth.AffineDualProduct.dualBaseProjection k
    rw [Category.assoc, Normalized.SmoothAffineDualProduct.dualBaseReduction_projection, Category.comp_id])

variable (R : Type) [CommRing R] [Algebra k R] [Algebra R k] [IsScalarTower k R k]

def affineBaseTangentTest (d : Derivation k R k) : EtaleSplittingAt.EtaleSplitting.affineOver k (DualNumber k) ⟶ EtaleSplittingAt.EtaleSplitting.affineOver k R :=
  Over.homMk (TangentBasePoint.tangentBasePoint k R d) (TangentBasePoint.tangentBasePoint_overField k R d)

theorem affineBaseTangentTest_injective : Function.Injective (affineBaseTangentTest k R) := by
  intro d e h
  exact TangentBasePoint.tangentBasePoint_injective k R (congrArg Over.Hom.left h)

theorem affineBaseTangentTest_zero_constant (d : Derivation k R k) :
    affineBaseTangentTest k R 0 = affineDualConstant k ≫ affineBaseTangentTest k R d := by
  apply Over.OverMorphism.ext
  exact (TangentBasePoint.tangentBasePoint_zero_constant k R d).trans (Category.assoc _ _ _).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.BaseTangentTests
