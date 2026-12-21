import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.MultiplicationCharacter.Sheaves
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafQuasicoherence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.Finite
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 拟凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构下实际的倍乘映射的推前及其特征标层均为拟凝聚层。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem Abelian.Schemes.AbelianScheme.multiplicationStructurePushforward_quasicoherent {S : Scheme.{u}} {g N : ℕ}
    (A : Abelian.Schemes.AbelianScheme g S) (level : A.FullLevel N) :
    (A.multiplicationStructurePushforward N).IsQuasicoherent := by
  have := A.fullLevel_multiplication_isFinite level
  have : (Line.Bundles.structureModule A.scheme.left).IsQuasicoherent :=
    (Line.Bundles.LineBundle.trivial A.scheme.left).isQuasicoherent
  exact Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent (A.multiplication N).left
    (Line.Bundles.structureModule A.scheme.left)

theorem Abelian.Schemes.AbelianScheme.multiplicationCharacterSheaf_quasicoherent {K : Type u} [Field K] {g N : ℕ} [NeZero N]
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of K))) (level : A.FullLevel N)
    (χ : ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N)) →* Kˣ) :
    (A.multiplicationCharacterSheaf level χ).IsQuasicoherent := by
  have := A.multiplicationStructurePushforward_quasicoherent level
  exact IdempotentSheafQuasicoherence.idempotentSheafSummand_quasicoherent _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
