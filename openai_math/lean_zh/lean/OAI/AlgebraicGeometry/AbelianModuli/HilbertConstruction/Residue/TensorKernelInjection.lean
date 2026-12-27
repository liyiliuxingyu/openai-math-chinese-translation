import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.LocalFirstCyclesSplitting
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SplitTensorInjection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 张量积中核的单射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.TensorKernelInjection

noncomputable section

/-! 若剩余域上的一次上同调消没，则将原来的余循环包含映射局部化后，再任意扩张标量，所得映射总是单射。 -/
open _root_.CategoryTheory
open scoped TensorProduct
universe u

theorem iterated_tensor_original_kernel_injective
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [IsLocalRing A] [Module.Flat R A]
    (S : ShortComplex (ModuleCat.{u} R))
    [Module.Finite R S.X₁] [Module.Projective R S.X₁]
    [Module.Finite R S.X₂] [Module.Projective R S.X₂]
    [Module.Finite R S.X₃] [Module.Projective R S.X₃]
    (hS : (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex A (IsLocalRing.ResidueField A)
      (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex R A S)).Exact) :
    Function.Injective ((S.f.hom.ker.subtype.baseChange A).baseChange B) := by
  obtain ⟨r, hr⟩ := HilbertConstruction.Flat.LocalFirstCyclesSplitting.LocalSectionLifting.firstCycles_inclusion_split_after_flat_local_baseChange S hS
  exact SplitTensorInjection.baseChange_injective_of_linear_retraction (S.f.hom.ker.subtype.baseChange A) r hr

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Residue.TensorKernelInjection
