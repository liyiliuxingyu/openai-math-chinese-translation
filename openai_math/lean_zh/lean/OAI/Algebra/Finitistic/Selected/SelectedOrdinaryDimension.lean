import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryAlgebra
import OAI.Algebra.Finitistic.Ordinary.OrdinaryGlobalDimension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedOrdinaryDimension
open SelectedOrdinaryAlgebra SelectedFixedDiagram

/-- 仅由固定选择双模确定的固定数值界。 -/
abbrev bound : ℕ := 3 * length + 2

/-- 所构造的 D 的左、右整体维数均满足文稿中的界。 -/
theorem both_sides :
    (⨆ M : ModuleCat.{0} D, projectiveDimension M) ≤ bound ∧
    (⨆ M : ModuleCat.{0} Dᵐᵒᵖ, projectiveDimension M) ≤ bound :=
  OrdinarySimulation.source_ordinary_globalDimension_bound (QuadraticEncoding.composition P) length

theorem left_module (M : ModuleCat.{0} D) : HasProjectiveDimensionLE M bound := by
  apply (projectiveDimension_le_iff M bound).mp
  exact (le_iSup (fun N : ModuleCat.{0} D => projectiveDimension N) M).trans both_sides.1

theorem right_module (M : ModuleCat.{0} Dᵐᵒᵖ) : HasProjectiveDimensionLE M bound := by
  apply (projectiveDimension_le_iff M bound).mp
  exact (le_iSup (fun N : ModuleCat.{0} Dᵐᵒᵖ => projectiveDimension N) M).trans both_sides.2
end LittleFinitistic.SelectedOrdinaryDimension

end

end OAI
