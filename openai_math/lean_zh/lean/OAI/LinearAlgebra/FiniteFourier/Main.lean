import OAI.LinearAlgebra.FiniteFourier.BatchedTheorem
import OAI.LinearAlgebra.FiniteFourier.CompanionUpper
import OAI.LinearAlgebra.FiniteFourier.FourierTheorem
import OAI.LinearAlgebra.FiniteFourier.CompanionStretch
import OAI.Computability.FourierCircuit.Main
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 有限阿贝尔群上傅里叶变换的电路复杂度 -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- 正变换与逆变换的门数界对所有容许的群和域一致成立，
其中包括几何边界意义下反馈系统复杂度的下界。 -/
theorem fourierComplexity : FourierComplexityTheorem.{u,v} :=
  fourierComplexityTheorem_of_estimates uniformFourierBorderLower uniformFourierUpper

end FiniteFourier
end LinearAlgebra
end OAI
