import OAI.Algebra.Finitistic.Ordinary.OrdinaryTensorTotalQuasiIso
import Mathlib.Algebra.Homology.DerivedCategory.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.ComplexTensor
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (Q : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ)
variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} A)]
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} k)]
variable [∀ i, Module.Projective Aᵐᵒᵖ (rightTerm k A Q (p i))]

omit [HasDerivedCategory.{u+1} (ModuleCat.{u} A)] in
/-- 已证明所构造的总复形函子在局部化后将每个拟同构送至同构。 -/
theorem finiteTotal_inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)).IsInvertedBy
    (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  let := finiteTotalMap_quasiIso k A Q f p hp
  exact (inferInstance : IsIso (DerivedCategory.Q.map (finiteTotalMap k A Q p hp f)))

/-- 由已证明的保持性定理，对实际的带符号张量积总复形函子作局部化。 -/
def derivedFiniteTotal : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} k) :=
  Localization.lift (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q)
    (finiteTotal_inverts k A Q p hp) DerivedCategory.Q

/-- 在每个输入复形上，显式给出与链层面实际总复形的自然比较。 -/
def derivedFiniteTotalComparison :
    DerivedCategory.Q ⋙ derivedFiniteTotal k A Q p hp ≅ finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q :=
  Localization.fac (finiteTotalFunctor k A Q p hp ⋙ DerivedCategory.Q)
    (finiteTotal_inverts k A Q p hp) DerivedCategory.Q
end LittleFinitistic.ComplexTensor

end

end OAI
