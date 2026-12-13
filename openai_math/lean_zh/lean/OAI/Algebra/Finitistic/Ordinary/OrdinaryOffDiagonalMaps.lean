import OAI.Algebra.Finitistic.Ordinary.OrdinaryBlockBimodule
import OAI.Algebra.Finitistic.Ordinary.OrdinaryRetainedBimodule
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.OrdinarySimulation.OffDiagonal
universe u
variable {L R O O' T T' : Type u} [Ring L] [Ring R]
variable [AddCommGroup O] [AddCommGroup O'] [AddCommGroup T] [AddCommGroup T']
variable [Module R O] [Module R O'] [Module L T] [Module L T']
variable [Module Lᵐᵒᵖ O] [Module Lᵐᵒᵖ O'] [Module Rᵐᵒᵖ T] [Module Rᵐᵒᵖ T']

/-- 直积环上非对角右模的实际分量映射。 -/
def map (f : O →ₗ[Lᵐᵒᵖ] O') (g : T →ₗ[Rᵐᵒᵖ] T') :
    OffDiagonal O T →ₗ[(L × R)ᵐᵒᵖ] OffDiagonal O' T' where
  toFun x := (f x.1,g x.2)
  map_add' left right := Prod.ext (f.map_add left.1 right.1) (g.map_add left.2 right.2)
  map_smul' d x := Prod.ext (f.map_smul (MulOpposite.op d.unop.1) x.1)
    (g.map_smul (MulOpposite.op d.unop.2) x.2)

/-- 同一映射保持两个指定的直积环左作用。 -/
theorem map_left (f : O →ₗ[Lᵐᵒᵖ] O') (hf : ∀ (r : R) x, f (r • x) = r • f x)
    (g : T →ₗ[Rᵐᵒᵖ] T') (hg : ∀ (s : L) x, g (s • x) = s • g x)
    (d : L × R) (x : OffDiagonal O T) :
    map f g (d • x) = d • map f g x :=
  Prod.ext (hf d.2 x.1) (hg d.1 x.2)
end LittleFinitistic.OrdinarySimulation.OffDiagonal

end

end OAI
