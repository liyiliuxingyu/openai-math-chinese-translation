import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.MorphismStructureBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.TorsorStructureComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 结构的基变换同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 满水平结构下实际的倍乘基变换可逆，其与常值挠子之间的结构层比较映射是同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {S : Scheme.{u}} {g N : ℕ} (A : Abelian.Schemes.AbelianScheme g S) (level : A.FullLevel N)

include level

theorem Abelian.Schemes.AbelianScheme.multiplicationSelfBaseChangeMap_isIso : IsIso (A.multiplicationSelfBaseChangeMap N) := by
  have := A.fullLevel_multiplication_isFinite level
  exact Affine.MorphismStructureBaseChange.affineMorphism_structureBaseChange_isIso
    (IsPullback.of_hasPullback (A.multiplication N).left (A.multiplication N).left).flip

theorem Abelian.Schemes.AbelianScheme.fullLevelStructureComparison_isIso : IsIso (A.fullLevelStructureComparison level) := by
  have : IsIso (A.multiplicationSelfBaseChangeFunctorMap N) :=
    A.multiplicationSelfBaseChangeMap_isIso level
  dsimp only [Abelian.Schemes.AbelianScheme.fullLevelStructureComparison]
  infer_instance

def Abelian.Schemes.AbelianScheme.fullLevelStructureComparisonIso :
    (Scheme.Modules.pullback (A.multiplication N).left).obj
        (A.multiplicationStructurePushforward N) ≅
      Constant.StructureRepresentation.constantStructurePushforward A.scheme.left
        (ULift.{u} (Multiplicative (Fin (2 * g) → ZMod N))) := by
  have := A.fullLevelStructureComparison_isIso level
  exact asIso (A.fullLevelStructureComparison level)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
