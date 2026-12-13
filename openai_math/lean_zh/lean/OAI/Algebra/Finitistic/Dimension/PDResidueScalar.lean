import OAI.Algebra.Finitistic.Dimension.PDResidueRing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDResidueScalar
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- 为一般的剩余标量结构命名，以免类型类搜索时
必须展开具体平方零代数的整个构造。 -/
@[instance_reducible] def moduleK : Module k (PDTensor.Residue (A := A)) := inferInstance

attribute [local instance] moduleK

theorem towerK : IsScalarTower k Aᵐᵒᵖ (PDTensor.Residue (A := A)) := inferInstance
end LittleFinitistic.PDResidueScalar

end

end OAI
