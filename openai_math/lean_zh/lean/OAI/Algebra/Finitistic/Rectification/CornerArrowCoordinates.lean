import OAI.Algebra.Finitistic.Rectification.CornerColumnPaths
import OAI.Algebra.Finitistic.Localization.ConcreteQuadraticDiagram
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open scoped TensorProduct
namespace LittleFinitistic.CornerArrowCoordinates
open QuadraticEncoding CornerColumnPaths
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

/-- 在相邻的 1,0 角空间上，原来的 a-箭头插入其实际基向量。 -/
theorem arrow01_coordinate (a : Fin (d+1)) (c : k) :
    CornerSpaces.corner10Equiv (composition P)
      (cornerMap (composition P) 1 0 1 (arrow01 P a)
        ((ConcreteQuadraticDiagram.quadratic P).ha a)
        ((CornerSpaces.diagonalEquiv (composition P) 1).symm c)) = c • basis a := by
  simp [CornerSpaces.corner10Equiv,cornerMap,CornerSpaces.diagonalEquiv,
    arrow01,ThreeVertexAlgebra.mul,ThreeVertexAlgebra.vertex]

/-- 在相邻的 2,1 角空间上，原来的 b-箭头插入其实际基向量。 -/
theorem arrow12_coordinate (b : Fin (d+1)) (c : k) :
    CornerSpaces.corner21Equiv (composition P)
      (cornerMap (composition P) 2 1 2 (arrow12 P b)
        ((ConcreteQuadraticDiagram.quadratic P).hb b)
        ((CornerSpaces.diagonalEquiv (composition P) 2).symm c)) = c • basis b := by
  simp [CornerSpaces.corner21Equiv,cornerMap,CornerSpaces.diagonalEquiv,
    arrow12,ThreeVertexAlgebra.mul,ThreeVertexAlgebra.vertex]

/-- 长度为二的路径乘法恰由原来张量路径的商给出。 -/
theorem lengthTwo_coordinate (a : Fin (d+1)) (w : Arrows k d) :
    CornerSpaces.corner20Equiv (composition P)
      (cornerMap (composition P) 2 0 1 (arrow01 P a)
        ((ConcreteQuadraticDiagram.quadratic P).ha a)
        ((CornerSpaces.corner21Equiv (composition P)).symm w)) =
      (relationSpace P).mkQ (w ⊗ₜ[k] basis a) := by
  change (0 : k) • (0 : Paths k d ⧸ relationSpace P) +
    (relationSpace P).mkQ (w ⊗ₜ[k] basis a) + (0 : k) • 0 = _
  simp only [zero_smul, zero_add, add_zero]

end LittleFinitistic.CornerArrowCoordinates

end

end OAI
