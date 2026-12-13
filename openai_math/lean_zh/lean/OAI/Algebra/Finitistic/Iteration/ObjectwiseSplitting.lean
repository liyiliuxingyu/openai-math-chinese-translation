import OAI.Algebra.Finitistic.Iteration.BinomialEvenIteration
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ExternalTensor.Binomial.Objectwise
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
variable {S : Type w}

/-- 第 4 节的精确一般表述，只假设每个对象上都存在分裂。 -/
theorem section4_objectwise (Phi : C ⥤ C) [Phi.Additive] [Phi.CommShift ℤ]
    (M : S → C) (H : S → S)
    (split : ∀ Y, Nonempty (Phi.obj (M Y) ≅ M (H Y) ⊞ (M (H Y))⟦(3 : ℤ)⟧))
    (j : ℕ) (Y : S) :
    Nonempty ((Phi.obj^[j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(3 : ℤ)*(q.val : ℤ)⟧) :=
  ⟨section4Iteration Phi M H (fun Y => Classical.choice (split Y)) j Y⟩

/-- 第 6 节的精确一般公式，只假设各个两步分裂存在。 -/
theorem section6_objectwise (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
    (M : S → C) (H : S → S) (b : ℤ)
    (split : ∀ Y, Nonempty (F.obj (F.obj (M Y)) ≅
      (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧))
    (j : ℕ) (Y : S) :
    Nonempty ((F.obj^[2*j]) (M Y) ≅
      ⨁ fun q : Fin (j+1) => ⨁ fun _ : Fin (Nat.choose j q.val) =>
        (M ((H^[j]) Y))⟦(j : ℤ)*b + 3*(q.val : ℤ)⟧) :=
  ⟨evenIteration F M H b (fun Y => Classical.choice (split Y)) j Y⟩

/-- 两步公式的精确零对象检测，显式列出全部假设。 -/
theorem section6_zero_detection (F : C ⥤ C) [F.Additive] [F.CommShift ℤ]
    (M : S → C) (H : S → S) (b : ℤ)
    (split : ∀ Y, Nonempty (F.obj (F.obj (M Y)) ≅
      (M (H Y))⟦b⟧ ⊞ (M (H Y))⟦b+3⟧))
    (j : ℕ) (Y : S) :
    IsZero ((F.obj^[2*j]) (M Y)) ↔ IsZero (M ((H^[j]) Y)) :=
  evenIteration_isZero_iff F M H b (fun Y => Classical.choice (split Y)) j Y
end ExternalTensor.Binomial.Objectwise

end

end OAI
