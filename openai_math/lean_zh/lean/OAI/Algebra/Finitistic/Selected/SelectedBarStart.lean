import OAI.Algebra.Finitistic.Selected.SelectedFirstBlockFamily
import OAI.Algebra.Finitistic.Bar.IntegerStalk
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedBarStart
open SelectedOrdinaryAlgebra SelectedBaseIterates
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 通过具体的延拓同构和局部化同构可知，bar 迭代与通常的模拟
从第一块中同一个导出单项复形开始。 -/
def startIso (Y : FiniteSelectionFamily.S.{0}) :
    object Y 0 ≅ SelectedFirstBlockFamily.derived Y :=
  DerivedBar.IterateSupport.resolvedModelIso ℂ D X (input Y) 0 ≪≫
    DerivedBar.integerStalkIso D (input Y)

theorem start_zero (Y : FiniteSelectionFamily.S.{0}) :
    IsZero (object Y 0) ↔ Subsingleton Y.val :=
  (startIso Y).isZero_iff.trans (SelectedFirstBlockFamily.derived_zero Y)

/-- 所选的第一块单项复形族具有与原来完全相同的 H 迭代消没行为。 -/
theorem firstBlock_extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero (SelectedFirstBlockFamily.derived
      ((FiniteSelectionFamily.H^[j]) (FiniteSelectionFamily.test m)))) ∧
    IsZero (SelectedFirstBlockFamily.derived
      ((FiniteSelectionFamily.H^[m]) (FiniteSelectionFamily.test m))) := by
  simpa only [SelectedFirstBlockFamily.derived_zero, FiniteSelectionFamily.derived_zero] using
    FiniteSelectionFamily.extinction m
end LittleFinitistic.SelectedBarStart

end

end OAI
