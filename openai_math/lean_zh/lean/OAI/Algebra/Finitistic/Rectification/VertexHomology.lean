import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import OAI.Algebra.Finitistic.Rectification.VertexFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
namespace LittleFinitistic.VertexHomology
universe u
variable {A B : Type u} [Ring A] [Ring B]
variable (β : B →+* A) (e : A) (he : e*e=e) (hc : ∀ b, e*β b=β b*e)

include he

/-- 顶点投影保持同调，因为它保持短正合列，
后一性质已在 VertexFunctor 中证明。 -/
theorem preservesHomology : (VertexFunctor.functor β e hc).PreservesHomology :=
  ((Functor.exact_tfae (VertexFunctor.functor β e hc)).out 1 3).1
    (VertexFunctor.map_shortExact β e he hc)

/-- 顶点复形的同调与原模复形的同调的相应顶点分量相等同。 -/
def iso (X : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (((VertexFunctor.functor β e hc).mapHomologicalComplex (.up ℤ)).obj X).homology n ≅
      (VertexFunctor.functor β e hc).obj (X.homology n) := by
  letI := preservesHomology β e he hc
  exact (X.sc n).mapHomologyIso (VertexFunctor.functor β e hc)

/-- 这一比较与顶点函子之间的每个自然变换相容，
因而既保留各顶点的向量空间，也保留代数中箭头的作用。 -/
theorem natural (e' : A) (he' : e'*e'=e') (hc' : ∀ b, e'*β b=β b*e')
    (τ : VertexFunctor.functor β e hc ⟶ VertexFunctor.functor β e' hc')
    (X : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app X) n ≫
      (iso β e' he' hc' X n).hom =
    (iso β e he hc X n).hom ≫ τ.app (X.homology n) := by
  let := preservesHomology β e he hc
  let := preservesHomology β e' he' hc'
  have h := ShortComplex.homologyMap_mapNatTrans (X.sc n) τ
  change homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app X) n =
    (iso β e he hc X n).hom ≫ τ.app (X.homology n) ≫
      (iso β e' he' hc' X n).inv at h
  rw [h]
  simp
end LittleFinitistic.VertexHomology

end

end OAI
