import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultiplicationCharacter.AffineRankOne
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.OfAffineRankOne
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际的倍乘特征标层是线丛。其仿射截面从已证得的常值挠子特征标基下降而来，下降所得的秩一模给出局部标架。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) (level : A.FullLevel N)

def Abelian.Schemes.AbelianScheme.multiplicationCharacterLineBundle
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) (hN : (N : K) ≠ 0) :
    Line.Bundles.LineBundle A.scheme.left := by
  have := A.multiplicationCharacterSheaf_quasicoherent level χ
  exact LineBundle.OfAffineRankOne.lineBundleOfAffineRankOne (A.multiplicationCharacterSheaf level χ)
    (A.multiplicationCharacter_affine_rankOne level χ hN)

theorem Abelian.Schemes.AbelianScheme.multiplicationCharacterLineBundle_sheaf
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) (hN : (N : K) ≠ 0) :
    (A.multiplicationCharacterLineBundle level χ hN).sheaf = A.multiplicationCharacterSheaf level χ := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
