import OAI.Algebra.Finitistic.Dimension.PDTensorFunctor
import OAI.Algebra.Finitistic.Dimension.PDMinimalResolution
import Mathlib.CategoryTheory.Abelian.LeftDerived
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
namespace LittleFinitistic.PDTensor
open CategoryTheory CategoryTheory.Limits
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable (U : Type u) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]

/-- Tor 是实际平衡张量积函子的左导出函子。 -/
abbrev Tor (M : ModuleCat.{u} A) (n : ℕ) : ModuleCat.{u} k :=
  ((tensorFunctor k A U).leftDerived n).obj M

variable [FiniteDimensional k A] (M : PDMinimal.FiniteModule k A)

def model : ChainComplex (ModuleCat k) ℕ :=
  ((tensorFunctor k A U).mapHomologicalComplex _).obj (PDMinimal.complex M)

/-- 选定的极小解消计算的正是这一导出函子。 -/
def torIsoModel (n : ℕ) : Tor (k := k) U M.cat n ≅ (model U M).homology n :=
  (PDMinimal.resolution M).isoLeftDerivedObj (tensorFunctor k A U) n

variable (hU : ∀ a ∈ Ring.jacobson A, ∀ u : U, MulOpposite.op a • u = 0)

include hU in
/-- 极小性使张量积上的所有微分为零，包括非相邻次数间的微分。 -/
theorem model_d_zero (i j : ℕ) : (model U M).d i j = 0 := by
  change (tensorFunctor k A U).map ((PDMinimal.complex M).d i j) = 0
  by_cases h : i = j+1
  · subst i
    rw [PDMinimal.complex_d]
    apply ModuleCat.hom_ext
    exact @mapRight_radical_zero k A _ _ _ U _ _ _
      (ScalarModule k A (PDMinimal.term M (j+1)).cat)
      (ScalarModule k A (PDMinimal.term M j).cat)
      _ _ _ (scalarModuleTower k A (PDMinimal.term M (j+1)).cat)
      _ _ _ (scalarModuleTower k A (PDMinimal.term M j).cat)
      hU (PDMinimal.differential M j) (PDMinimal.differential_radical M j)
  · rw [(PDMinimal.complex M).shape i j (by change ¬ j+1=i; exact Ne.symm h)]
    exact Functor.map_zero _ _ _

/-- 极小解消与相应模作张量积后，其同调就是对应项本身，
因为所有微分均已证明为零。 -/
def torIsoTerm (n : ℕ) : Tor (k := k) U M.cat n ≅
    (tensorFunctor k A U).obj (PDMinimal.term M n).cat :=
  torIsoModel U M n ≪≫
    (ShortComplex.LeftHomologyData.ofZeros ((model U M).sc n)
      (model_d_zero U M hU _ _) (model_d_zero U M hU _ _)).homologyIso
end LittleFinitistic.PDTensor

end

end OAI
