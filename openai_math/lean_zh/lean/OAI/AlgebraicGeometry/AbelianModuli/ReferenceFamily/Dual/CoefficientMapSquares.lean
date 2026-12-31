import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.CoefficientSchemeTests
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.OverMorphismAlgebra
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.NumberCoefficients
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 系数映射方块 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.CoefficientMapSquares

noncomputable section

/-! 在系数变换下，对偶数测试概形间的具体映射
与其约化和投影交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k C C' : Type) [CommRing k] [CommRing C] [CommRing C'] [Algebra k C] [Algebra k C']
    (q : C →ₐ[k] C')

theorem dualCoefficientOrigin_natural :
    CoefficientSchemeTests.dualCoefficientOrigin k C' ≫ Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (NumberCoefficients.dualNumberAlgMap q) =
      Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C C' q ≫ CoefficientSchemeTests.dualCoefficientOrigin k C := by
  change Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C') C' (TrivSqZeroExt.fstHom k C' C') ≫
      Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (NumberCoefficients.dualNumberAlgMap q) =
    Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C C' q ≫ Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) C (TrivSqZeroExt.fstHom k C C)
  rw [Affine.OverMorphismAlgebra.affineOverAlgHom_comp, Affine.OverMorphismAlgebra.affineOverAlgHom_comp]
  exact congrArg (Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) C') (AlgHom.ext (fun _ => rfl))

theorem dualCoefficientProjection_natural :
    Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (NumberCoefficients.dualNumberAlgMap q) ≫ CoefficientSchemeTests.dualCoefficientProjection k C =
      CoefficientSchemeTests.dualCoefficientProjection k C' ≫ Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C C' q := by
  change Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (NumberCoefficients.dualNumberAlgMap q) ≫
      Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C (DualNumber C) (TrivSqZeroExt.inlAlgHom k C C) =
    Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C' (DualNumber C') (TrivSqZeroExt.inlAlgHom k C' C') ≫ Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C C' q
  rw [Affine.OverMorphismAlgebra.affineOverAlgHom_comp, Affine.OverMorphismAlgebra.affineOverAlgHom_comp]
  apply congrArg (Affine.AlgebraAutomorphismNaturality.affineOverAlgHom k C (DualNumber C'))
  apply AlgHom.ext
  intro c
  apply TrivSqZeroExt.ext
  · rfl
  · exact map_zero q

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.CoefficientMapSquares
