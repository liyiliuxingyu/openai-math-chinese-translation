import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.BinaryBiproductCoproduct
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quasicoherent.RestrictionFiniteType
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 二元双积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coherent.BinaryBiproduct

noncomputable section

/-! 利用宇宙层级相符的有限余积，证明二元双积保持拟凝聚性和有限型性质。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

def liftedTwoCoproductIsoBiprod {X : Scheme.{u}} (M N : X.Modules) :
    (∐ fun i : ULift.{u} (Fin 2) ↦ ![M, N] i.down) ≅ M ⊞ N :=
  Sigma.reindex Equiv.ulift ![M, N] ≪≫ BinaryBiproductCoproduct.finTwoCoproductIsoBiprod M N

theorem module_biprod_quasicoherent {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent := by
  have hq : (∐ fun i : ULift.{u} (Fin 2) ↦ ![M, N] i.down).IsQuasicoherent :=
    Quasicoherent.Coproducts.module_quasicoherent_coproduct _ (fun ⟨i⟩ ↦ by fin_cases i <;> dsimp <;> infer_instance)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (liftedTwoCoproductIsoBiprod M N) hq

theorem module_biprod_finiteType {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [M.IsFiniteType] [N.IsFiniteType] : (M ⊞ N).IsFiniteType := by
  have : (∐ fun i : ULift.{u} (Fin 2) ↦ ![M, N] i.down).IsQuasicoherent :=
    Quasicoherent.Coproducts.module_quasicoherent_coproduct _ (fun ⟨i⟩ ↦ by fin_cases i <;> dsimp <;> infer_instance)
  have : (∐ fun i : ULift.{u} (Fin 2) ↦ ![M, N] i.down).IsFiniteType :=
    Quasicoherent.FiniteCoproducts.module_finiteType_finite_coproduct _
      (fun ⟨i⟩ ↦ by fin_cases i <;> dsimp <;> infer_instance)
      (fun ⟨i⟩ ↦ by fin_cases i <;> dsimp <;> infer_instance)
  have : (M ⊞ N).IsQuasicoherent := module_biprod_quasicoherent M N
  exact Quasicoherent.RestrictionFiniteType.quasicoherent_finiteType_of_iso (liftedTwoCoproductIsoBiprod M N)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coherent.BinaryBiproduct
