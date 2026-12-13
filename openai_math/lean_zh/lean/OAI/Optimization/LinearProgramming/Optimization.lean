import OAI.Optimization.LinearProgramming.Feasibility
import OAI.Optimization.LinearProgramming.PrimalDual.FrameOptimization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! 论文 *线性规划的一种强多项式时间算法* 的推论 1.2。 -/

namespace OAI
namespace Optimization
namespace LinearProgramming

/-- 一个固定的有理数随机存取机（RAM）给出不可行性的证书，返回原问题与对偶问题的一对最优解，
或返回一个可行点和一条归一化的改进射线。其步数上界只依赖于各维数，
每个标量的比特长度都以输入长度的多项式为界。 -/
theorem strongly_polynomial_optimization : StronglyPolynomialOptimization :=
  PrimalDual.stronglyPolynomialOptimization_of_feasibility strongly_polynomial_feasibility

end LinearProgramming
end Optimization
end OAI
