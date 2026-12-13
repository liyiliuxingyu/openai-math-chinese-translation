import OAI.Algebra.Finitistic.Iteration.BinomialVanishing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
variable {S : Type w} (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
  (M : S → C) (H : S → S) (b : ℤ)

/-- 第 6 节的偶数次迭代公式，用于一个实际自函子和逐对象给出的两步分裂。 -/
def evenIteration
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (j : ℕ) (Y : S) :
    (F.obj^[2*j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(j : ℤ)*b + 3*(q.val : ℤ)⟧ := by
  have he : (F ⋙ F).obj = F.obj ∘ F.obj := rfl
  simpa only [he, binomialObject, Function.iterate_mul, Function.iterate_succ,
    Function.iterate_zero, Function.id_comp, Functor.comp_obj] using
      binomialIteration (F ⋙ F) M H b 3 split j Y

/-- 主证明中消没步骤所依据的精确消失等价条件。 -/
theorem evenIteration_isZero_iff
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (j : ℕ) (Y : S) :
    IsZero ((F.obj^[2*j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  (evenIteration F M H b split j Y).isZero_iff.trans
    (binomialObject_isZero_iff b 3 j _)

/-- 转移一对具体的零与非零条件，无须假定 M 保持或反映零对象。 -/
theorem even_extinction_pair
    (split : ∀ Y, F.obj (F.obj (M Y)) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧)
    (m : ℕ) (Y : S)
    (vanishes : IsZero (M ((H^[m+1]) Y)))
    (survives : ¬ IsZero (M ((H^[m]) Y))) :
    IsZero ((F.obj^[2*(m+1)]) (M Y)) ∧ ¬ IsZero ((F.obj^[2*m]) (M Y)) :=
  ⟨(evenIteration_isZero_iff F M H b split (m+1) Y).mpr vanishes,
    fun h => survives ((evenIteration_isZero_iff F M H b split m Y).mp h)⟩
end ExternalTensor.Binomial

end

end OAI
