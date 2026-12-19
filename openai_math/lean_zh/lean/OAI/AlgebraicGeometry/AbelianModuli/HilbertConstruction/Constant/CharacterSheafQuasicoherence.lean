import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSheafSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IdempotentSheafQuasicoherence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.Image
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ConstantScheme
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.Quasicoherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 特征标层的拟凝聚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSheafQuasicoherence

noncomputable section

/-! 常挠子的实际正向像及其全部特征标直和项都是拟凝聚的。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem constantStructurePushforward_quasicoherent (S : Scheme.{u}) (G : Type u) [Finite G] :
    (StructureRepresentation.constantStructurePushforward S G).IsQuasicoherent := by
  have : (Line.Bundles.structureModule (ConstantScheme.Iff.constantScheme S G).left).IsQuasicoherent :=
    (Line.Bundles.LineBundle.trivial (ConstantScheme.Iff.constantScheme S G).left).isQuasicoherent
  exact Quasicoherent.Image.quasiCompact_separated_directImage_quasicoherent (ConstantScheme.Iff.constantScheme S G).hom _

theorem constantCharacterSheaf_quasicoherent {K : Type u} [Field K] {S : Scheme.{u}}
    (c : K →+* Γ(S, ⊤)) (G : Type u) [CommGroup G] [Fintype G] (χ : G →* Kˣ) :
    (CharacterSheafSections.constantCharacterSheaf c G χ).IsQuasicoherent := by
  have := constantStructurePushforward_quasicoherent S G
  exact IdempotentSheafQuasicoherence.idempotentSheafSummand_quasicoherent _

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.CharacterSheafQuasicoherence
