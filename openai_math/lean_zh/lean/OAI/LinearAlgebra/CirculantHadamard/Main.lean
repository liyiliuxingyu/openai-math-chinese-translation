import OAI.LinearAlgebra.CirculantHadamard.Witnesses
import OAI.LinearAlgebra.CirculantHadamard.OrderReduction
import OAI.LinearAlgebra.CirculantHadamard.BinaryContradiction
import Lean.Elab.Tactic.Omega
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 实循环符号 Hadamard 矩阵的正阶数分类

存在性谓词保留具体的实矩阵、取值为正负一的矩阵元、
各行的循环移位关系和完整的 Gram 矩阵恒等式。由阶数为完全平方数及二进下降法，
可将每个非平凡阶数化为 `4 * u^2`，其中 `u` 为正奇数。利用二进制论证
导出的矛盾排除 `u > 1` 的情形，再给出一阶和四阶的显式矩阵。
-/

namespace CirculantHadamard

/-- 正阶实循环符号 Hadamard 矩阵存在的充要条件是
其阶数为一或四。 -/
theorem exists_iff_order_one_or_four (n : ℕ) (hn : 0 < n) :
    ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4 := by
  constructor
  · intro hH
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · have hnlarge : 1 < n := by omega
      rcases order_reduction hnlarge hH with ⟨u, hu, hodd, rfl⟩
      by_cases hu1 : u = 1
      · right
        simp [hu1]
      · have hul : 1 < u := by omega
        exact (not_exists_four_mul_odd_square hul hodd hH).elim
  · exact exists_of_order_one_or_four

end CirculantHadamard

end OAI
