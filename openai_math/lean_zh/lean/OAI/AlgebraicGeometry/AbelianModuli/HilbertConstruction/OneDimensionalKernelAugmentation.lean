import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 至多一维的核与坐标增补 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OneDimensionalKernelAugmentation

noncomputable section

/-! 域上的线性映射若其核的维数至多为一，则增添一个标量坐标后可成为单射。 -/

universe u v w

theorem oneDimensionalKernel_exists_injective_augmentation
    {K : Type u} [Field K] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (h : Module.finrank K f.ker ≤ 1) :
    ∃ l : V →ₗ[K] K, Function.Injective (f.prod l) := by
  have hd : Module.finrank K f.ker ≤ Module.finrank K K := by simpa using h
  obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap).mp hd
  obtain ⟨l, hl⟩ := g.exists_extend
  refine ⟨l, LinearMap.ker_eq_bot.mp ?_⟩
  apply eq_bot_iff.mpr
  intro x hx
  have hx0 : (f.prod l) x = 0 := hx
  have hf : f x = 0 := congrArg Prod.fst hx0
  have hlf : l x = 0 := congrArg Prod.snd hx0
  let z : f.ker := ⟨x, hf⟩
  have hz : g z = 0 := (LinearMap.congr_fun hl z).symm.trans hlf
  have he : z = 0 := hg (hz.trans g.map_zero.symm)
  exact congrArg Subtype.val he

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OneDimensionalKernelAugmentation
