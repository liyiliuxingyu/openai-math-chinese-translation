import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.CharacterBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 特征标代数的基 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CharacterAlgebraBasis

noncomputable section

/-! 在系数域上的任意代数中，特征标仍构成一组基，即使该代数有零因子也如此。 -/
universe u v w
variable (K : Type u) [Field K] (G : Type v) [CommGroup G] [Fintype G]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)]
    (R : Type w) [CommRing R] [Algebra K R]

def finiteAbelianCharacterAlgebraBasis : Module.Basis (G →* Kˣ) R (G → R) := by
  classical
  exact ((Finite.CharacterBasis.finiteAbelianCharacterBasis K G).baseChange R).map (TensorProduct.piScalarRight K R R G)

@[simp]
theorem finiteAbelianCharacterAlgebraBasis_apply (χ : G →* Kˣ) (g : G) :
    finiteAbelianCharacterAlgebraBasis K G R χ g = algebraMap K R (χ g : K) := by
  classical
  simp only [finiteAbelianCharacterAlgebraBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Finite.CharacterBasis.finiteAbelianCharacterBasis_apply, Algebra.smul_def, mul_one]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CharacterAlgebraBasis
