import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.MapConstantReduction
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualLiftReduction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 对偶数上常值提升的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualConstantLiftPullback

noncomputable section

/-! 固定一个以基底为值的点，将其实际仿射提升分别沿形变后的
对偶数系数映射和相应的普通系数映射拉回，结果相同。
这个等式保留了原来的概形提升。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k B C D : Type) [CommRing k] [CommRing B] [CommRing C] [CommRing D]
    [Algebra k B] [Algebra k C] [Algebra k D] [Algebra B C] [IsScalarTower k B C]
    [Algebra B k] [IsScalarTower k B k] [IsScalarTower B k C]
    (q : C →ₐ[k] D) (f : DualNumber C →ₐ[k] DualNumber D)
    (hred : ∀ u, (f u).fst = q u.fst) (heps : f DualNumber.eps = DualNumber.eps)

include hred heps

omit [IsScalarTower k B k] in
theorem affineDualConstantLift_deformed
    (u : {u : EtaleSplittingAt.EtaleSplitting.affineOver k (DualNumber C) ⟶ EtaleSplittingAt.EtaleSplitting.affineOver k B //
      Dual.CoefficientSchemeTests.dualCoefficientOrigin k C ≫ u = AlgebraAutomorphismNaturality.affineOverAlgHom k B C (IsScalarTower.toAlgHom k B C)}) :
    AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber D) f ≫ u.val =
      AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber D) (Dual.NumberCoefficients.dualNumberAlgMap q) ≫ u.val := by
  let a := OverMorphismAlgebra.affineOverMorphismAlgebra k (DualNumber C) B u.val
  have ha (b : B) : (a b).fst = algebraMap k C (algebraMap B k b) := by
    have hu := AlgHom.congr_fun
      ((DualLiftReduction.affineDualLift_reduction_iff k B C (IsScalarTower.toAlgHom k B C) u.val).mp u.property) b
    exact hu.trans (IsScalarTower.algebraMap_apply B k C b)
  have H : f.comp a = (Dual.NumberCoefficients.dualNumberAlgMap q).comp a :=
    AlgHom.ext (fun b => Dual.MapConstantReduction.dualMap_constantReduction q f hred heps (a b) (algebraMap B k b) (ha b))
  rw [← OverMorphismAlgebra.affineOverMorphismAlgebra_recovery k (DualNumber C) B u.val,
    OverMorphismAlgebra.affineOverAlgHom_comp, OverMorphismAlgebra.affineOverAlgHom_comp]
  exact congrArg (AlgebraAutomorphismNaturality.affineOverAlgHom k B (DualNumber D)) H

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualConstantLiftPullback
