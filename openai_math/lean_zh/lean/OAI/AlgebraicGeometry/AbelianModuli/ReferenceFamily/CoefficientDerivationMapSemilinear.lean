import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.CoefficientLiftNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 导子变换系数所得映射的半线性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientDerivationMapSemilinear

noncomputable section

/-! 实际导子上的系数变换既在原基底上线性，也关于指定的
环映射半线性。 -/

variable (k B C C' : Type) [CommRing k] [CommRing B] [CommRing C] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k C'] [Algebra B C] [Algebra B C']
    [IsScalarTower k B C] [IsScalarTower k B C'] (q : C →ₐ[B] C')

theorem coefficientDerivationMap_smul (c : C) (d : Derivation k B C) :
    Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q (c • d) = q c • Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q d := by
  apply Derivation.ext
  intro b
  change q (c * d b) = q c * q (d b)
  exact q.map_mul c (d b)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientDerivationMapSemilinear
