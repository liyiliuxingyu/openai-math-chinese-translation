import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverages
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 特征标平均公式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverageFormula

noncomputable section

/-! 层的内在平均可显式写成有限和，其中每一项都先作平移，再乘以相应的系数函数。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v
variable {K : Type u} [Field K] {X : Scheme.{u}} (c : K →+* Γ(X, ⊤)) (M : X.Modules)
    {G : Type v} [CommGroup G] [Fintype G]

theorem sheafCharacterAverage_formula (ρ : G →* End M) (χ : G →* Kˣ) :
    CharacterAverages.sheafCharacterAverage c M ρ χ =
      (∑ a : G, ρ a ≫ Global.ModuleScalars.globalModuleScalar M (c (χ a : K)⁻¹)) ≫
        Global.ModuleScalars.globalModuleScalar M (c (Fintype.card G : K)⁻¹) := by
  let : Algebra K (End M) := Module.SheafCoefficientAlgebra.moduleSheafCoefficientAlgebra c M
  change CharacterWeightedOperators.characterAverageOperator K G (End M) ρ χ = _
  simp only [CharacterWeightedOperators.characterAverageOperator, CharacterWeightedOperators.characterWeightedOperator, Algebra.smul_def]
  rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverageFormula
