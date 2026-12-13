import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryModules
import OAI.Algebra.Finitistic.Dimension.PDDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedMinimalResolution
open SelectedOrdinaryAlgebra SelectedOrdinaryModules

abbrev finiteModule (Y : FiniteSelectionFamily.S.{0}) : PDMinimal.FiniteModule ℂ A :=
  PDMinimal.FiniteModule.of (Inflated Y)

/-- 为所构造的每个 A-模给出一个极小投射解消。 -/
def resolution (Y : FiniteSelectionFamily.S.{0}) : ProjectiveResolution (SelectedOrdinaryModules.module Y) :=
  PDMinimal.resolution (finiteModule Y)

/-- 所构造的 A-模的投射维数至多为 n，当且仅当
其极小投射解消的第 n+1 项为零。 -/
theorem dimension_iff (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    HasProjectiveDimensionLE (SelectedOrdinaryModules.module Y) n ↔
      Subsingleton (PDMinimal.term (finiteModule Y) (n+1)) :=
  PDMinimal.pdLE_iff_term_zero (finiteModule Y) n

/-- 所构造的极小解消的各项均为投射模。 -/
theorem projective (Y : FiniteSelectionFamily.S.{0}) (n : ℕ) :
    Projective ((resolution Y).complex.X n) := inferInstance
end LittleFinitistic.SelectedMinimalResolution

end

end OAI
