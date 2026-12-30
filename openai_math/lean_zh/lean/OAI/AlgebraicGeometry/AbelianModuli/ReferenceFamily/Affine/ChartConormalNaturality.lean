import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.ChartCoefficientNaturality
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Constructed.ConormalCoefficientSquare
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 坐标片上余法比较的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.ChartConormalNaturality

noncomputable section

/-! 实际仿射坐标片上从导子到余法对象的比较与系数同态
可交换，其中包括在复点处求值。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k : Type) [Field k] (B C C' : Type) [CommRing B] [CommRing C] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k C'] [Algebra B C] [Algebra B C']
    [IsScalarTower k B C] [IsScalarTower k B C'] (q : C →ₐ[B] C')
    (A : Over (Spec (.of k))) [GrpObj A] [Smooth A.hom]
    (i : EtaleSplittingAt.EtaleSplitting.affineOver k B ⟶ A) [IsOpenImmersion i.left]

theorem affineChartCoefficientConormalEquiv_natural (d : Derivation k B C) (z : Constructed.IdentityConormal.constructedIdentityConormal k A) :
    ChartCoefficientConormal.affineChartCoefficientConormalEquiv k B C' A i (Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q d) z =
      q (ChartCoefficientConormal.affineChartCoefficientConormalEquiv k B C A i d z) := by
  let c := IntrinsicCoefficientPoint.openAffineLiftReference k C A (ChartCoefficientConormal.affineChartCoefficientPoint k B C A i)
  let c' := IntrinsicCoefficientPoint.openAffineLiftReference k C' A (ChartCoefficientConormal.affineChartCoefficientPoint k B C' A i)
  let f := (ChartCoefficientConormal.affineChartCoefficientLiftDerivationEquiv k B C A i).symm d
  let f' := (ChartCoefficientConormal.affineChartCoefficientLiftDerivationEquiv k B C' A i).symm (Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q d)
  have hr : Dual.CoefficientSchemeTests.dualCoefficientOrigin k C ≫ f.val = Dual.CoefficientSchemeTests.dualCoefficientOrigin k C ≫ c :=
    f.property.trans (IntrinsicCoefficientPoint.openAffineLiftReference_reduction k C A (ChartCoefficientConormal.affineChartCoefficientPoint k B C A i)).symm
  have hr' : Dual.CoefficientSchemeTests.dualCoefficientOrigin k C' ≫ f'.val = Dual.CoefficientSchemeTests.dualCoefficientOrigin k C' ≫ c' :=
    f'.property.trans (IntrinsicCoefficientPoint.openAffineLiftReference_reduction k C' A (ChartCoefficientConormal.affineChartCoefficientPoint k B C' A i)).symm
  exact Constructed.ConormalCoefficientSquare.constructedIdentityLiftConormalEquiv_square k A C C' (q.restrictScalars k) c c' ⟨f.val, hr⟩ ⟨f'.val, hr'⟩
    (ChartCoefficientNaturality.affineChartCoefficientReference_natural k B C C' q A i)
    (ChartCoefficientNaturality.affineChartCoefficientLiftDerivationEquiv_natural k B C C' q A i d) z

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.ChartConormalNaturality
