import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.StructureRepresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CharacterAverages
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TameCharacters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 投影算子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在配有系数域映射的概形上，构造作用于倍乘态射的推前上的实际驯特征标投影。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {S : Scheme.{u}} {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g S) (c : K →+* Γ(A.scheme.left, ⊤)) (level : A.FullLevel N)

def Abelian.Schemes.AbelianScheme.fullLevelMultiplicationProjector
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) :
    End (A.multiplicationStructurePushforward N) :=
  Sheaf.CharacterAverages.sheafCharacterAverage c (A.multiplicationStructurePushforward N)
    (A.fullLevelStructureRepresentation level) χ

theorem Abelian.Schemes.AbelianScheme.fullLevelMultiplicationProjector_idempotent
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ)
    (hN : (N : K) ≠ 0) :
    A.fullLevelMultiplicationProjector c level χ ≫ A.fullLevelMultiplicationProjector c level χ =
      A.fullLevelMultiplicationProjector c level χ :=
  Sheaf.CharacterAverages.sheafCharacterAverage_idempotent c _ _ χ (TameCharacters.fullLevelCharacter_order_nonzero K g N hN)

theorem Abelian.Schemes.AbelianScheme.fullLevelMultiplicationProjector_orthogonal
    (χ ψ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ)
    (hN : (N : K) ≠ 0) (h : ψ ≠ χ) :
    A.fullLevelMultiplicationProjector c level ψ ≫ A.fullLevelMultiplicationProjector c level χ = 0 :=
  Sheaf.CharacterAverages.sheafCharacterAverage_orthogonal c _ _ χ ψ (TameCharacters.fullLevelCharacter_order_nonzero K g N hN) h

theorem Abelian.Schemes.AbelianScheme.fullLevelMultiplicationProjector_sum [IsAlgClosed K]
    [Fintype (ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ)]
    (hN : (N : K) ≠ 0) :
    ∑ χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ,
      A.fullLevelMultiplicationProjector c level χ = 𝟙 (A.multiplicationStructurePushforward N) := by
  have hG := TameCharacters.fullLevelCharacter_order_nonzero K g N hN
  have := TameCharacters.tameFiniteAbelian_hasEnoughRoots K _ hG
  exact Sheaf.CharacterAverages.sheafCharacterAverage_sum c _ _ hG

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
