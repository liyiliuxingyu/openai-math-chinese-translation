import OAI.Algebra.DepthFive.UpperBlockData
import OAI.Algebra.DepthFive.MatrixPathSemantics
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

namespace Problem335.BlockData

variable {n : ℕ}

/-- 与枚举出的一条块内路径对应的下层门单项式。 -/
def lowerMonomial (K : Type*) [CommSemiring K]
    (blocks : List (List (Fin n))) (p : Lower blocks) :
    MvPolynomial (Fin n × Fin n × Fin n) K :=
  ((lowerInputs blocks p).map MvPolynomial.X).prod

/-- 中层门的加权输入列表计算出的值恰为相应块矩阵的矩阵元。 -/
theorem middleInputs_value (K : Type*) [CommSemiring K]
    (blocks : List (List (Fin n))) (m : Middle blocks) :
    ((middleInputs K blocks m).map (fun e =>
      MvPolynomial.C e.1 * lowerMonomial K blocks e.2)).sum =
      (((blocks.get m.1).map (immLayer K n)).prod) m.2.1 m.2.2 := by
  simp only [middleInputs, List.map_ofFn, Function.comp_def, lowerMonomial,
    lowerInputs, MvPolynomial.C_1, one_mul, List.sum_ofFn]
  exact matrixEntryPaths_fin_sum_prod (immLayer K n) (blocks.get m.1) m.2.1 m.2.2

/-- 将下层门的语义代入中层门。 -/
theorem middleInputs_value_of_lower
    (K : Type*) [CommSemiring K] (blocks : List (List (Fin n)))
    (v : Lower blocks → MvPolynomial (Fin n × Fin n × Fin n) K)
    (hv : ∀ p, v p = lowerMonomial K blocks p) (m : Middle blocks) :
    ((middleInputs K blocks m).map (fun e => MvPolynomial.C e.1 * v e.2)).sum =
      (((blocks.get m.1).map (immLayer K n)).prod) m.2.1 m.2.2 := by
  simp_rw [hv]
  exact middleInputs_value K blocks m

end Problem335.BlockData

end

end OAI
