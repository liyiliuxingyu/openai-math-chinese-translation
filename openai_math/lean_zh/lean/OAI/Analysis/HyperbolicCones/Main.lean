import OAI.Analysis.HyperbolicCones.Pencil
import OAI.Analysis.HyperbolicCones.TangentObstruction
import OAI.Analysis.HyperbolicCones.Deformation
import OAI.Analysis.HyperbolicCones.LinePolynomial
import OAI.Analysis.HyperbolicCones.ConeZero
import OAI.Analysis.HyperbolicCones.Coordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Paper256

theorem cone_not_spectrahedral (N : ℕ) (hN : 0 < N) (L : Ambient →ₗ[ℝ] Sym N) :
    cone ≠ {x | (L x : Mat N ℝ).PosSemidef} := by
  intro hL
  obtain ⟨P⟩ := pencil_normalization N hN L hL
  exact P.impossible

/-- 显式给出一个 20 次双曲多项式，它定义在 23 维实空间上，
其闭双曲锥无法用线性矩阵半正定不等式表示。 -/
theorem main_result :
    Module.finrank ℝ Ambient = 23 ∧
    polynomial.IsHomogeneous 20 ∧
    polynomial.totalDegree = 20 ∧
    MvPolynomial.eval (coordinates basePoint) polynomial = 1 ∧
    (∀ (x : Ambient) (z : ℂ), (linePolynomial x).aeval z = 0 → z.im = 0) ∧
    ∀ (N : ℕ) (_hN : 0 < N) (L : Ambient →ₗ[ℝ] Sym N),
      cone ≠ {x | (L x : Mat N ℝ).PosSemidef} := by
  exact ⟨ambient_finrank, polynomial_homogeneous, polynomial_totalDegree,
    polynomial_basePoint, linePolynomial_complex_roots_real, cone_not_spectrahedral⟩

end Paper256

end

end OAI
