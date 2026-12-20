import Mathlib.Algebra.Homology.ShortComplex.Exact
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 指定的循环与同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.HomologySpecifiedCycles

noncomputable section

/-! 可用从该项出发的微分的任一指定的核，以及进入该项的微分提升到这一核后所得态射的余核，来计算同调对象。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u v
variable {V : Type u} [Category.{v} V] [Abelian V]

def homologySpecifiedCyclesIso (S : ShortComplex V)
    {Z : V} (i : Z ⟶ S.X₂) (wi : i ≫ S.g = 0)
    (hi : IsLimit (KernelFork.ofι i wi)) (a : S.X₁ ⟶ Z) (ha : a ≫ i = S.f) :
    S.homology ≅ cokernel a := by
  have hf : hi.lift (KernelFork.ofι S.f S.zero) = a := by
    apply Fork.IsLimit.hom_ext hi
    exact (Fork.IsLimit.lift_ι hi).trans ha.symm
  subst a
  let h : S.LeftHomologyData := {
    K := Z
    H := cokernel (hi.lift (KernelFork.ofι S.f S.zero))
    i := i
    π := cokernel.π (hi.lift (KernelFork.ofι S.f S.zero))
    wi := wi
    hi := hi
    wπ := cokernel.condition _
    hπ := cokernelIsCokernel _ }
  exact h.homologyIso

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.HomologySpecifiedCycles
