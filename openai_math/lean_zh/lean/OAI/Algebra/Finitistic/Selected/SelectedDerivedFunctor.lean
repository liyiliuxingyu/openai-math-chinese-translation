import OAI.Algebra.Finitistic.Localization.NativeSingleEvaluation
import OAI.Algebra.Finitistic.Selected.SelectedWindow
import OAI.Algebra.Finitistic.Selected.SelectedIteration
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard HasExt.standard
namespace LittleFinitistic.SelectedDerivedFunctor
open SelectedFixedDiagram QuadraticEncoding FiniteSelectionFamily

/-- 在引入任何测试模之前选定的一个固定导出张量函子。 -/
def model : BimoduleTotal.BoundedProjective ℂ (B P) SelectedRectification.bimodule :=
  BimoduleTotal.nativeProjectiveModel SelectedRectification.bimodule
    (SelectedWindow.lo-2) SelectedWindow.hi SelectedWindow.bounded SelectedWindow.verified.projective

abbrev Phi := model.derived

/-- 对于具体的固定选择双模及其导出张量自函子，
先前明确列作前提的单项复形比较现已得到证明。 -/
def comparison (Y : S.{0}) : Phi.obj (derived Y) ≅
    SelectedTensorSplitting.object (representation Y).Evaluation :=
  model.nativeSingleEvaluation (representation Y).Evaluation

/-- 给出该张量函子的完整 B-线性二项式公式。 -/
def iteration (j : ℕ) (Y : S.{0}) :
    (Phi.obj^[j]) (derived Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (derived ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧ :=
  SelectedIteration.iteration Phi comparison j Y

theorem isZero_iff (j : ℕ) (Y : S.{0}) :
    IsZero ((Phi.obj^[j]) (derived Y)) ↔ Subsingleton (selectionIterate Y.val j) :=
  SelectedIteration.isZero_iff Phi comparison j Y

/-- 同一个固定张量函子的迭代可以恰在任意长的有限步后消没。 -/
theorem extinction (m : ℕ) [NeZero m] :
    (∀ j < m, ¬ IsZero ((Phi.obj^[j]) (derived (test m)))) ∧
      IsZero ((Phi.obj^[m]) (derived (test m))) :=
  SelectedIteration.extinction Phi comparison m
end LittleFinitistic.SelectedDerivedFunctor

end

end OAI
