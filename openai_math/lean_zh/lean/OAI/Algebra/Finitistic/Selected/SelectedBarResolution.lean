import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryModules
import OAI.Algebra.Finitistic.Bar.FiniteBarResolution
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedBarResolution
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

/-- 每个具体膨胀模的绝对 bar 投射解消。
这一解消可以在无穷多个次数上非零。 -/
def resolution (Y : FiniteSelectionFamily.S.{0}) : ProjectiveResolution (module Y) :=
  DerivedBar.projectiveResolution ℂ A (Inflated Y)

theorem finite_free (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    Module.Finite A ((resolution Y).complex.X n) ∧
      Module.Free A ((resolution Y).complex.X n) :=
  ⟨DerivedBar.projectiveResolution_finite ℂ A (Inflated Y) n,
    DerivedBar.projectiveResolution_free ℂ A (Inflated Y) n⟩
end LittleFinitistic.SelectedBarResolution

end

end OAI
