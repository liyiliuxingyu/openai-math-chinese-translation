import OAI.Analysis.TreePotential.UniformAverages
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

universe u

namespace BoundedTreePotentials.TreeCalculus

/-- 无论采用哪一种根节点约定及二次型约束，所得空间均为完备可分的
无穷维空间，其实平均中点模为正，但任何与之连续线性同构的空间
都不具有渐近一致凸（AUC）范数。 -/
theorem main_counterexample (r : Bool) (k : QuadraticKind) :
    (CompleteSpace (TestCompletion (treeTestFamily r k)) ∧
      TopologicalSpace.SeparableSpace (TestCompletion (treeTestFamily r k)) ∧
      ¬Module.Finite ℝ (TestCompletion (treeTestFamily r k))) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      Real.sqrt (1 + t ^ 2 / 4) - 1 ≤
        averagedModulusReal (TestCompletion (treeTestFamily r k)) t) ∧
    (∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      (TestCompletion (treeTestFamily r k) ≃L[ℝ] Y) → ¬IsAUCReal Y) := by
  refine ⟨four_completed_space r k, ?_, ?_⟩
  · intro t ht ht1
    exact four_averaged_modulus_real r k ht ht1
  · intro Y _ _ equivalence
    exact four_no_equivalent_AUC_real r k equivalence

end BoundedTreePotentials.TreeCalculus

end OAI
