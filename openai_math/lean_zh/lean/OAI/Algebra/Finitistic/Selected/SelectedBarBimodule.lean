import OAI.Algebra.Finitistic.Selected.SelectedOrdinaryResolution
import OAI.Algebra.Finitistic.Bimodule.BimoduleBarTensorComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedBarBimodule
open SelectedOrdinaryAlgebra

/-- 原生构造与 bar 构造的一般比较所用的 X 的作用表示。 -/
abbrev comparisonX := BimoduleBarComparison.Actions ℂ D SelectedOrdinaryResolution.target

/-- 精确恢复所构造的普通模 X 原有的右作用。 -/
def rightEquiv : comparisonX ≃ₗ[Dᵐᵒᵖ] X :=
  RetainedBimodule.rightEquiv ℂ D D X

/-- 同一对应也保持原有的外部左 D-作用。 -/
theorem left_action (d : D) (x : comparisonX) : rightEquiv (d • x) = d • rightEquiv x :=
  RetainedBimodule.rightEquiv_left ℂ D D X d x

def leftEquiv : comparisonX ≃ₗ[D] X where
  toFun := rightEquiv
  invFun := rightEquiv.symm
  left_inv := rightEquiv.left_inv
  right_inv := rightEquiv.right_inv
  map_add' := rightEquiv.map_add
  map_smul' := left_action

theorem right_action (d : Dᵐᵒᵖ) (x : comparisonX) :
    leftEquiv (d • x) = d • leftEquiv x := rightEquiv.map_smul d x
end LittleFinitistic.SelectedBarBimodule

end

end OAI
