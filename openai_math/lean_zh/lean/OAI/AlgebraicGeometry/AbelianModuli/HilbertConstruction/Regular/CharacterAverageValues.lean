import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Regular.CharacterAverages
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 特征标平均的取值 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Regular.CharacterAverageValues

noncomputable section

/-! 正则特征标平均按有限加权平移公式作用于实际的函数。 -/
universe u v w
variable (K : Type u) [Field K] (G : Type v) [CommGroup G] [Fintype G]
    (R : Type w) [CommRing R] [Algebra K R]

theorem regularCharacterAverage_apply (χ : G →* Kˣ) (v : G → R) (b : G) :
    CharacterAverages.regularCharacterAverage K G R χ v b =
      algebraMap K R ((Fintype.card G : K)⁻¹) *
        ∑ a : G, algebraMap K R ((χ a : K)⁻¹) * v (b * a) := by
  simp only [CharacterAverages.regularCharacterAverage, CharacterWeightedOperators.characterAverageOperator, CharacterWeightedOperators.characterWeightedOperator,
    LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    TranslationRepresentation.regularTranslationRepresentation_apply]
  simp only [Algebra.smul_def]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Regular.CharacterAverageValues
