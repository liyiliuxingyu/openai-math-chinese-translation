import OAI.Algebra.Finitistic.Localization.BoundedHomotopy
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BoundedHomotopy
variable (C : Type*) [Category* C] [Preadditive C]

/-- 同伦范畴中每个对象的一个具体有界代表。 -/
def representative (X : K C) : Complex C :=
  ⟨X.obj.as, (bounded_quotient_obj_iff _ _).mp X.property⟩

@[simp] theorem quotient_representative (X : K C) :
    (quotient C).obj (representative C X) = X := by
  cases X
  rfl

variable {C}
/-- 同伦范畴态射的一个有界链映射代表。 -/
def representativeMap {X Y : K C} (f : X ⟶ Y) :
    representative C X ⟶ representative C Y :=
  ObjectProperty.homMk ((HomotopyCategory.quotient C (.up ℤ)).preimage f.hom)

@[simp] theorem quotient_representativeMap {X Y : K C} (f : X ⟶ Y) :
    (HomotopyCategory.quotient C (.up ℤ)).map (representativeMap f).hom = f.hom :=
  (HomotopyCategory.quotient C (.up ℤ)).map_preimage _

/-- 在 K 中为零意味着相应链映射代表存在实际的右线性零伦。 -/
def nullHomotopy {X Y : Complex C} (f : X ⟶ Y) (hf : (quotient C).map f = 0) :
    Homotopy f.hom 0 :=
  HomotopyCategory.homotopyOfEq _ _ (by
    have h := congrArg (fun g : (quotient C).obj X ⟶ (quotient C).obj Y =>
      (bounded C).ι.map g) hf
    rw [Functor.map_zero] at h
    exact h)

end LittleFinitistic.BoundedHomotopy

end

end OAI
