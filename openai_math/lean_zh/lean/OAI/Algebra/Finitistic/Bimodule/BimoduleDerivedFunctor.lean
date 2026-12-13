import OAI.Algebra.Finitistic.Bimodule.BimoduleTotalUnderlying
import Mathlib.CategoryTheory.Localization.Preadditive
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (p i))]

/-- 施加实际的 B-模值总复形构造后，每个拟同构都变为可逆映射。 -/
theorem inverts : (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ)).IsInvertedBy
    (functor k B P p hp ⋙ DerivedCategory.Q) := by
  intro Z Z' f hf
  let : QuasiIso f := hf
  let := totalMap_quasiIso k B P p hp f
  exact (inferInstance : IsIso (DerivedCategory.Q.map (totalMap k B P p hp f)))

/-- 实际的固定双模张量积总复形构造下降到 B-模的原生导出范畴。 -/
def derived : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  Localization.lift (functor k B P p hp ⋙ DerivedCategory.Q)
    (inverts k B P p hp) DerivedCategory.Q

/-- 对任意输入复形，该导出自函子都可通过带符号的张量积总复形计算。 -/
def derivedComparison : DerivedCategory.Q ⋙ derived k B P p hp ≅
    functor k B P p hp ⋙ DerivedCategory.Q :=
  Localization.fac (functor k B P p hp ⋙ DerivedCategory.Q)
    (inverts k B P p hp) DerivedCategory.Q

instance derived_additive : (derived k B P p hp).Additive := by
  rw [Localization.functor_additive_iff DerivedCategory.Qh
    (HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} B)).trW]
  let e : HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ) ⋙
      (DerivedCategory.Qh ⋙ derived k B P p hp) ≅
      functor k B P p hp ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)) _ ≪≫
        derivedComparison k B P p hp
  let := Functor.additive_of_iso e.symm
  exact Functor.additive_of_full_essSurj_comp
    (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)) _
end LittleFinitistic.BimoduleTotal

end

end OAI
