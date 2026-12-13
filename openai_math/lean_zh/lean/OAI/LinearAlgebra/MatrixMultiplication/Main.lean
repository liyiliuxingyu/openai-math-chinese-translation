import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Main
import OAI.LinearAlgebra.MatrixMultiplication.ComplexBounds.CW75ReorderedRectangular
import OAI.LinearAlgebra.MatrixMultiplication.Duality.ExponentBound
import OAI.LinearAlgebra.MatrixMultiplication.FieldConstruction.Conditional
import OAI.LinearAlgebra.MatrixMultiplication.Numerical.AllFieldCertificatesReplayIntegration
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-! 方阵与矩形矩阵乘法的算术复杂度界。 -/

namespace MatrixMultiplication

/-- 复方阵乘法的指数至多为 `9/4`。 -/
theorem complex_omega_le_nine_quarters :
    Arithmetic.omega ℂ ≤ (9 : ℝ) / 4 :=
  AuxiliarySeparation.omega_le_nine_quarters

/-- 复矩阵乘法的对偶指数大于 `0.465`。 -/
theorem complex_alpha_gt_93_div_200 :
    (93 : ℝ) / 200 < Arithmetic.complexAlpha :=
  DualExponentBound.alpha_gt

/-- 将 `n × n^0.709` 复矩阵与 `n^0.709 × n` 复矩阵相乘，
其算术复杂度指数小于 `2.092`。 -/
theorem complex_rectangular_omega_lt_523_div_250 :
    Arithmetic.rectangularOmega ℂ ((709 : ℝ) / 1000) < (523 : ℝ) / 250 :=
  CW75ReorderedRectangular.rectangularOmega_lt_target

end MatrixMultiplication

end OAI
