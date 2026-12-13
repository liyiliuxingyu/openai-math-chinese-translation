import OAI.Algebra.Finitistic.Ordinary.OrdinaryComplexAction
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.OrdinarySimulation
universe u
variable {k : Type u} [Field k]

/-- 选定有限区间上具体的上链微分。 -/
abbrev intervalTerms (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ)
    (i : Fin (l+1)) : Type u := P.X (a + (i.val : ℤ))

def intervalDifferential (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ)
    (i j : Fin (l+1)) : intervalTerms P a l i →ₗ[k] intervalTerms P a l j :=
  (P.d (a + (i.val : ℤ)) (a + (j.val : ℤ))).hom

theorem intervalDifferential_square (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (a : ℤ) (l : ℕ) (i j h : Fin (l+1)) :
    (intervalDifferential P a l j h).comp (intervalDifferential P a l i j) = 0 := by
  have h := P.d_comp_d (a + (i.val : ℤ)) (a + (j.val : ℤ)) (a + (h.val : ℤ))
  exact congrArg (fun f => f.hom) h

/-- 由 P 的实际各项与微分构成的通常 C-模 O。 -/
@[instance_reducible]
def cochainModule (P : CochainComplex (ModuleCat.{u} k) ℤ) (a : ℤ) (l : ℕ) :
    Module (ChainAlgebra k l) (OrdinaryTerms (intervalTerms P a l)) :=
  OrdinaryTerms.module _ (intervalDifferential P a l) (intervalDifferential_square P a l)
end LittleFinitistic.OrdinarySimulation

end

end OAI
