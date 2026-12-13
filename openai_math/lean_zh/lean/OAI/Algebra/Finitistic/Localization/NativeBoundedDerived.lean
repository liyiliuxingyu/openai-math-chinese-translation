import OAI.Algebra.Finitistic.Bimodule.BoundedBimoduleDerived
import OAI.Algebra.Finitistic.Bimodule.BimoduleScalarEvaluation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- 从实际的原生严格化构造完整的导出张量模型，无需张量比较假设。 -/
def inducedBoundedProjective
    {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
    (s : Quadratic k B (A := A) (J := J) (R := R))
    (D₀ D₁ D₂ : RightComplex B) (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
    (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)
    (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (h₀ : ∀ n, Module.Projective Bᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Projective Bᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Projective Bᵐᵒᵖ (D₂.X n)) :
    BoundedProjective k B (InducedRectification.total s D₀ D₁ D₂ f g H) where
  lower := lo-2
  upper := hi
  bounded := InducedRectification.total_bounded s D₀ D₁ D₂ f g H lo hi b₀ b₁ b₂
  projective := induced_term_projective s D₀ D₁ D₂ f g H h₀ h₁ h₂

namespace BoundedProjective
variable {P : BiComplex k B} (data : BoundedProjective k B P)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- 取值于模范畴的精确原生零次求值，采用模原有的相容 k 作用。 -/
def nativeEvaluation (N : Type u) [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N] :
    data.derived.obj (DerivedCategory.Q.obj (singleInput B (ModuleCat.of B N))) ≅
      DerivedCategory.Q.obj (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P) :=
  data.singleEvaluation (ModuleCat.of B N) ≪≫ DerivedCategory.Q.mapIso (scalarEvaluationIso k B N P)
end BoundedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
