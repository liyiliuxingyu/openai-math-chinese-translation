import OAI.Computability.MultitapeWeakETH.Exponent
import OAI.Computability.MultitapeWeakETH.Main
import OAI.Computability.NearSquareRoot.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 精确整数乘法的最优对数指数 -/

namespace OAI.Computability.MultitapeWeakETH

/-- 在弱指数时间假设（弱 ETH）下，确定性多带机执行精确乘法时，
可达到的对数指数的下确界为二分之一。 -/
theorem optimal_exponent_of_weakETH (weak : WeakETH) :
    IsGLB {r | Achievable r} (1 / 2 : ℝ) :=
  optimal_exponent (main_of_weakETH weak) NearSquareRoot.uniformMultiplication

end OAI.Computability.MultitapeWeakETH
