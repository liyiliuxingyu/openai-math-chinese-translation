import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.SheafCoefficientAlgebra
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CharacterAverageIdempotents
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.CharacterAverageSum
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 特征标平均 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverages

noncomputable section

/-! 内在的特征标平均给出模层自同态，它们是两两正交的幂等元，且和为恒等态射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u v
variable {K : Type u} [Field K] {X : Scheme.{u}} (c : K →+* Γ(X, ⊤)) (M : X.Modules)
    {G : Type v} [CommGroup G] [Fintype G]

def sheafCharacterAverage (ρ : G →* End M) (χ : G →* Kˣ) : End M := by
  let : Algebra K (End M) := Module.SheafCoefficientAlgebra.moduleSheafCoefficientAlgebra c M
  exact CharacterWeightedOperators.characterAverageOperator K G (End M) ρ χ

theorem sheafCharacterAverage_idempotent (ρ : G →* End M) (χ : G →* Kˣ)
    (hG : (Fintype.card G : K) ≠ 0) :
    sheafCharacterAverage c M ρ χ ≫ sheafCharacterAverage c M ρ χ = sheafCharacterAverage c M ρ χ := by
  let : Algebra K (End M) := Module.SheafCoefficientAlgebra.moduleSheafCoefficientAlgebra c M
  exact CharacterAverageIdempotents.characterAverageOperator_idempotent K G (End M) ρ χ hG

theorem sheafCharacterAverage_orthogonal (ρ : G →* End M) (χ ψ : G →* Kˣ)
    (hG : (Fintype.card G : K) ≠ 0) (h : ψ ≠ χ) :
    sheafCharacterAverage c M ρ ψ ≫ sheafCharacterAverage c M ρ χ = 0 := by
  let : Algebra K (End M) := Module.SheafCoefficientAlgebra.moduleSheafCoefficientAlgebra c M
  exact CharacterAverageIdempotents.characterAverageOperator_orthogonal K G (End M) ρ χ ψ hG h

theorem sheafCharacterAverage_sum [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    [Fintype (G →* Kˣ)] (ρ : G →* End M) (hG : (Fintype.card G : K) ≠ 0) :
    ∑ χ : G →* Kˣ, sheafCharacterAverage c M ρ χ = 𝟙 M := by
  let : Algebra K (End M) := Module.SheafCoefficientAlgebra.moduleSheafCoefficientAlgebra c M
  exact Abelian.CharacterAverageSum.characterAverageOperator_sum K G (End M) ρ hG

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverages
