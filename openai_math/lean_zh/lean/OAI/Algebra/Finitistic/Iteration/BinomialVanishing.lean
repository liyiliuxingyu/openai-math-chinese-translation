import OAI.Algebra.Finitistic.Iteration.BinomialIteration
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- 有限双积为零当且仅当其所有直和项均为零。 -/
theorem isZero_biproduct_iff [HasFiniteBiproducts C] {I : Type} [Fintype I] (f : I → C) :
    IsZero (⨁ f) ↔ ∀ i, IsZero (f i) := by
  constructor
  · intro h i
    exact IsZero.of_mono (biproduct.ι f i) h
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext
    intro i
    exact (h i).eq_of_tgt _ _

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- 整数平移保持并反映零对象。 -/
theorem isZero_shift_iff (X : C) (n : ℤ) : IsZero (X⟦n⟧) ↔ IsZero X := by
  constructor
  · exact IsZero.of_full_of_faithful_of_isZero (shiftFunctor C n) X
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← (shiftFunctor C n).map_id, h.eq_zero_of_src (𝟙 X), Functor.map_zero]

variable [HasFiniteBiproducts C]

/-- q=0 对应的直和项总是出现一次，因此二项式展开能够检测零对象。 -/
theorem binomialObject_isZero_iff (b d : ℤ) (j : ℕ) (X : C) :
    IsZero (binomialObject b d j X) ↔ IsZero X := by
  unfold binomialObject
  rw [isZero_biproduct_iff]
  simp only [isZero_biproduct_iff, isZero_shift_iff]
  constructor
  · intro h
    exact h ⟨0, Nat.succ_pos j⟩ ⟨0, by simp⟩
  · intro h _ _
    exact h

variable [HasBinaryBiproducts C]
variable {S : Type w} (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
  (M : S → C) (H : S → S) (b d : ℤ)

/-- 对各次迭代精确检测是否为零，没有隐含假定 M 忠实。 -/
theorem iteration_isZero_iff
    (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    IsZero ((Phi.obj^[j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  (binomialIteration Phi M H b d split j Y).isZero_iff.trans
    (binomialObject_isZero_iff b d j _)

theorem iteration_nonzero_iff
    (split : ∀ Y, Phi.obj (M Y) ≅ (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+d⟧)
    (j : ℕ) (Y : S) :
    ¬ IsZero ((Phi.obj^[j]) (M Y)) ↔ ¬ IsZero (M ((H^[j]) Y)) :=
  not_congr (iteration_isZero_iff Phi M H b d split j Y)
end ExternalTensor.Binomial

end

end OAI
