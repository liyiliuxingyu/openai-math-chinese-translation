import OAI.Optimization.LinearProgramming.Recovery.PrincipalProgram
import OAI.Optimization.LinearProgramming.NormalSubspace.Unconditional
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! 论文 *线性规划的一种强多项式时间算法* 的定理 1.1。 -/

namespace OAI
namespace Optimization
namespace LinearProgramming

/-- 一个固定的有理数随机存取机（RAM）找出一个可行点或一份稀疏的 Farkas 证书。
其运行时间以各维数的多项式为界，每个标量的比特长度
都以输入编码长度的多项式为界。 -/
theorem strongly_polynomial_feasibility : StronglyPolynomialFeasibility := by
  obtain ⟨subspace⟩ := NormalSubspace.normal_decision
  exact Recovery.Principal.feasibility_of_subspace subspace

end LinearProgramming
end Optimization
end OAI
