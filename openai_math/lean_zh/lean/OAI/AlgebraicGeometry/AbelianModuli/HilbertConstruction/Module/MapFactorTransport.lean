import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapLocalFactor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 映射的局部分解的转移 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapFactorTransport

noncomputable section

/-! 对陪域作相容的比较映射时，局部线性分解保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {M N P Q : X.Modules}

theorem moduleMapLocalFactor_transport (α : M ⟶ P) (β : N ⟶ P) (ρ : P ⟶ Q)
    (α' : M ⟶ Q) (β' : N ⟶ Q) (hα : α ≫ ρ = α') (hβ : β ≫ ρ = β')
    (U : X.Opens) [IsIso (β.app U)] [IsIso (β'.app U)] :
    MapLocalFactor.moduleMapLocalFactor α β U = MapLocalFactor.moduleMapLocalFactor α' β' U := by
  apply MapLocalFactor.moduleMapLocalFactor_unique
  intro s
  rw [← hβ, ← hα]
  change ρ.app U (β.app U (MapLocalFactor.moduleMapLocalFactor α β U s)) = ρ.app U (α.app U s)
  rw [MapLocalFactor.moduleMapLocalFactor_spec]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapFactorTransport
