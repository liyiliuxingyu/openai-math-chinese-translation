import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryAlgebra
import OAI.Algebra.Finitistic.Selection.FiniteSelectionFamily
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedOrdinaryModules
open SelectedFixedDiagram QuadraticEncoding SelectedOrdinaryAlgebra
open FiniteSelectionFamily

/-- 源模 M(Y) 支撑在 D 的第一块上，并膨胀为 A-模。 -/
def Inflated (Y : S.{0}) := (representation Y).Evaluation
instance (Y : S.{0}) : AddCommGroup (Inflated Y) :=
  inferInstanceAs (AddCommGroup (representation Y).Evaluation)
instance (Y : S.{0}) : Module ℂ (Inflated Y) :=
  inferInstanceAs (Module ℂ (representation Y).Evaluation)
instance (Y : S.{0}) : Module (B P) (Inflated Y) :=
  inferInstanceAs (Module (B P) (representation Y).Evaluation)
instance (Y : S.{0}) : IsScalarTower ℂ (B P) (Inflated Y) :=
  inferInstanceAs (IsScalarTower ℂ (B P) (representation Y).Evaluation)

abbrev firstProjection : D →+* B P := RingHom.fst _ _
abbrev augmentationRing : A →+* D := SelectedOrdinaryAlgebra.augmentation.toRingHom
instance (Y : S.{0}) : Module D (Inflated Y) := Module.compHom (Inflated Y) firstProjection
instance (Y : S.{0}) : Module A (Inflated Y) :=
  Module.compHom (Inflated Y) (firstProjection.comp augmentationRing)
instance (Y : S.{0}) : IsScalarTower ℂ D (Inflated Y) where
  smul_assoc c d x := by
    change (c • d.1) • x = c • (d.1 • x)
    exact smul_assoc c d.1 x
instance (Y : S.{0}) : IsScalarTower ℂ A (Inflated Y) where
  smul_assoc c a x := by
    change (c • a.fst.1) • x = c • (a.fst.1 • x)
    exact smul_assoc c a.fst.1 x
instance (Y : S.{0}) : FiniteDimensional ℂ (Inflated Y) :=
  inferInstanceAs (FiniteDimensional ℂ (representation Y).Evaluation)

instance (Y : S.{0}) : Module.Finite A (Inflated Y) :=
  Module.Finite.of_restrictScalars_finite ℂ A (Inflated Y)

abbrev module (Y : S.{0}) := ModuleCat.of A (Inflated Y)

/-- 此处的 D-作用正是第一块 B 原有的作用。 -/
theorem first_action (Y : S.{0}) (d : D) (n : Inflated Y) : d • n = d.1 • n := rfl
/-- 平方零理想的作用为零，符合 bar 计算的要求。 -/
theorem ideal_annihilates (Y : S.{0}) (x : X) (n : Inflated Y) :
    (TrivSqZeroExt.inr x : A) • n = 0 := by
  change (0 : B P) • n = 0
  exact zero_smul _ _
theorem base_action (Y : S.{0}) (d : D) (n : Inflated Y) :
    (TrivSqZeroExt.inl d : A) • n = d • n := rfl

/-- 膨胀后，原来的模为零的充要条件保持不变。 -/
theorem isZero_iff (Y : S.{0}) : IsZero (module Y) ↔ Subsingleton Y.val := by
  rw [← FiniteSelectionFamily.module_zero Y]
  change IsZero (ModuleCat.of A (Inflated Y)) ↔ IsZero (FiniteSelectionFamily.module Y)
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

/-- 在同一个固定代数 A 上具体构造的有限维模。剩下的同调论任务是
 确定这些模的投射维数所满足的界。 -/
abbrev testModule (m : ℕ) [NeZero m] := module (test m)

theorem test_nonzero (m : ℕ) [NeZero m] : ¬ IsZero (testModule m) := by
  intro h
  have hs := (isZero_iff (test m)).mp h
  have hn := selectionIterate_test_nontrivial m 0 (NeZero.pos m)
  exact @not_subsingleton _ hn hs
end LittleFinitistic.SelectedOrdinaryModules

end

end OAI
