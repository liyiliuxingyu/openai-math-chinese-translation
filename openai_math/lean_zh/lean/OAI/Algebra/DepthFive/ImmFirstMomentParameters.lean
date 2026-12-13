import OAI.Algebra.DepthFive.ImmFirstTrace
import OAI.Algebra.DepthFive.PathMassParameters
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section
open scoped BigOperators Matrix

namespace Problem335

open LowerParameters

/-- 取典范占据参数时实际有限归一化 IMM 矩阵的
一阶迹。路径计数和几何分布尺度与二阶矩的
归一化一致，无须额外假设任何矩阵恒等式。 -/
theorem immNormalizedMatrix_first_moment_lower_parameters {n : ℕ} (hn : 16 ≤ n)
    (side : Fin n → Bool) (hk : immLayerVCount side = k n)
    (hm : immLayerUCount side = m n) :
    (Fintype.card (ImmSourceIndex n side (a n) (b n)) : ℝ) *
      ((n : ℝ) ^ (n - 1) *
        (((a n : ℝ) / v n) ^ k n * (1 + (b n : ℝ) / u n) ^ m n)) *
          Real.exp (-64 / Real.sqrt (n : ℝ)) ≤
      ((immNormalizedMatrix n side (a n) (b n)).conjTranspose *
        immNormalizedMatrix n side (a n) (b n)).trace.re := by
  classical
  have h := immNormalizedMatrix_first_trace_lower_of_average n (by omega)
    side (a n) (b n)
    (Real.exp (-64 / Real.sqrt (n : ℝ)) *
      (((a n : ℝ) / v n) ^ k n * (1 + (b n : ℝ) / u n) ^ m n)) (by
      intro p
      have hpath := immPath_source_mass_lower_parameters hn side hk hm
        ((immPaths n (by omega)).get p) (List.get_mem _ p)
      change _ ≤ (∑ d : ImmSourceIndex n side (a n) (b n),
        immPathAmplitude n (by omega) (fun x => side x.1) d.1 p ^ 2) /
          (Fintype.card (ImmSourceIndex n side (a n) (b n)) : ℝ) at hpath
      exact hpath)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- 较弱的以平方根为指数的版本便于推导最终的
秩下界，其中的常数吸收了两个迹估计的损失。 -/
theorem immNormalizedMatrix_first_moment_lower_sqrt {n : ℕ} (hn : 16 ≤ n)
    (side : Fin n → Bool) (hk : immLayerVCount side = k n)
    (hm : immLayerUCount side = m n) :
    (Fintype.card (ImmSourceIndex n side (a n) (b n)) : ℝ) *
      ((n : ℝ) ^ (n - 1) *
        (((a n : ℝ) / v n) ^ k n * (1 + (b n : ℝ) / u n) ^ m n)) *
          Real.exp (-64 * Real.sqrt (n : ℝ)) ≤
      ((immNormalizedMatrix n side (a n) (b n)).conjTranspose *
        immNormalizedMatrix n side (a n) (b n)).trace.re := by
  have hs := sqrt_ge_four hn
  have hspos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hexp : Real.exp (-64 * Real.sqrt (n : ℝ)) ≤
      Real.exp (-64 / Real.sqrt (n : ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hspos).mpr
    nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1)]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
    (immNormalizedMatrix_first_moment_lower_parameters hn side hk hm)

end Problem335

end

end OAI
