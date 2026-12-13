import OAI.Analysis.ForestSpace.Exhaustions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

open scoped BigOperators
open Finset

namespace ForestSpace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- 这里的空间
是对指定区段范数作完备化后所得空间的整个连续对偶空间，
不能用坐标完备化来代替该对偶空间。 -/
theorem main_theorem :
    (¬FiniteDimensional ℝ (FullDual Vertex)) ∧
    TopologicalSpace.SeparableSpace (FullDual Vertex) ∧
    Reflexive (FullDual Vertex) ∧
    (∀ (α β : ℝ) (R : EquivalentNorm (FullDual Vertex) α β), ¬IsAUC R.N) ∧
    (∀ t : ℝ, 0 < t →
      Real.sqrt (1+t^2/12)-1 ≤ averageModulus (FullDual Vertex) norm t) ∧
    (∀ (k : ℕ) (f : (Diamond.diamond k).V → FullDual Vertex) (C : ℝ),
      Diamond.EmbeddingBound k f C → Real.sqrt (1+(k:ℝ)/12) ≤ C) := by
  exact ⟨infiniteDimensional_main_fullDual, separable_main_fullDual,
    reflexive_main_fullDual, fun _ _ R => main_no_equivalent_AUC R,
    main_average_modulus, main_diamond_distortion⟩

/-- 一般森林情形的精细化结果。`ForestOrder` 表示每个结点的
祖先集都是链，祖先集的有限性赋予其有根森林结构。
此处不假设自反性，也不假设可与整个对偶空间等同。 -/
theorem general_forest_main (V : Type) [PartialOrder V] [Countable V] [Infinite V]
    (hF : ForestOrder V) (hAnc : ∀ v : V, (Set.Iic v).Finite) :
    (∀ (H : Finset V) (hH : IsLowerSet (H : Set V)) (x y : X V),
      x = PX H hH x → y = QX H hH y →
      Real.sqrt (‖x‖^2+‖y‖^2/12) ≤ (‖x+y‖+‖x-y‖)/2) ∧
    (∀ (H : Finset V) (hH : IsLowerSet (H : Set V)) (x y : X V),
      x = PX H hH x → y = QX H hH y → ∀ (s t : ℝ), 0 < s → 0 < t →
      (‖x‖+s*t*‖y‖)/Real.sqrt (1+12*s^2) ≤ (‖x+t•y‖+‖x-t•y‖)/2) ∧
    (∀ t : ℝ, 0 < t → Real.sqrt (1+t^2/12)-1 ≤ averageModulus (X V) norm t) := by
  exact ⟨paired_X hF hAnc, paired_X_two_parameters hF hAnc, forest_average_modulus hF hAnc⟩

/-- 一般森林情形下精细化结果的最后一条，采用的尺度恰为
`alpha/(2 beta)`，并且适用于每个等价范数。 -/
theorem word_forest_main (α β : ℝ) (R : EquivalentNorm (X Word) α β) :
    aucModulus (X Word) R.N (α/(2*β)) = 0 :=
  word_auc_modulus_zero R

end

end ForestSpace

end OAI
