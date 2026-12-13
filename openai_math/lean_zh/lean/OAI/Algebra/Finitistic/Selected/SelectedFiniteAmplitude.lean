import OAI.Algebra.Finitistic.Selected.SelectedBaseIterates
import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedFiniteAmplitude
open SelectedOrdinaryAlgebra SelectedBaseIterates
local instance : HasDerivedCategory.{1} (ModuleCat.{0} D) :=
  HasDerivedCategory.standard (ModuleCat.{0} D)

/-- 对每个具体的测试输入，X 的导出张量函子的每次迭代都有有限振幅。
每次迭代多出的两个次数不影响维数有限性的论证。 -/
theorem bounded (Y : FiniteSelectionFamily.S.{0}) (r : ℕ) :
    (object Y r).IsGE (-((r * (3 * length + 4) : ℕ) : ℤ)) ∧
    (object Y r).IsLE 0 := by
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using
    SelectedBaseIterates.bounded SelectedOrdinaryDimension.bound
      SelectedOrdinaryDimension.left_module Y r

/-- 可在一个显式给出的有限上同调次数区间内检测到非零的迭代对象。 -/
theorem nonzero_in_window (Y : FiniteSelectionFamily.S.{0}) (r : ℕ)
    (h : ¬ Limits.IsZero (object Y r)) :
    ∃ n : ℕ, n ≤ r * (3 * length + 4) ∧
      ¬ Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat D) (-(n : ℤ))).obj
        (object Y r)) := by
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using
    DerivedBar.IterateSupport.nonzero_in_finite_window ℂ D
      SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module X (input Y) r h

/-- 对具体迭代对象取解消后，应用任意加性的末端张量函子，都有统一的
有限同调次数界。这为后续关于剩余模和单模的检验提供依据。 -/
theorem terminal_exact {E : Type*} [Category E] [Abelian E]
    (F : ModuleCat.{0} D ⥤ E) [F.Additive]
    (Y : FiniteSelectionFamily.S.{0}) (r n : ℕ)
    (hn : (r+1) * (3 * length + 4) < n) :
    ((F.mapHomologicalComplex (.down ℕ)).obj
      (DerivedBar.barTotal ℂ D (DerivedBar.IterateSupport.resolvedModel ℂ D X (input Y) r))).ExactAt n := by
  apply DerivedBar.IterateSupport.iterated_additive_exact_above ℂ D F
    SelectedOrdinaryDimension.bound SelectedOrdinaryDimension.left_module X (input Y) r n
  simpa only [SelectedOrdinaryDimension.bound, Nat.add_assoc] using hn
end LittleFinitistic.SelectedFiniteAmplitude

end

end OAI
