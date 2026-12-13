import OAI.Algebra.Finitistic.Dimension.PDResidueTensor
import OAI.Algebra.Finitistic.Dimension.PDSquareZero
import Mathlib.RingTheory.Ideal.Quotient.Operations
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- 张量积检测所用的右模商模就是通常的
商环 A/rad A 的底向量空间。 -/
def residueRingEquiv : Residue (A := A) ≃ₗ[k] A ⧸ Ring.jacobson A :=
  LinearEquiv.refl k _
end LittleFinitistic.PDTensor

end

end OAI
