import OAI.Algebra.Finitistic.Localization.SourceLinear
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SourceVerdier
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

/-- 有界投射复形的同伦范畴中，标量作用与移位可交换。 -/
instance shiftLinearK (n : ℤ) : (shiftFunctor (K P) n).Linear k := by
  let I := (BoundedHomotopy.bounded (Proj P)).ι
  have : (shiftFunctor (K P) n ⋙ I).Linear k :=
    Functor.linear_of_iso k (I.commShiftIso n).symm
  constructor
  intro X Y f a
  apply I.map_injective
  rw [I.map_smul]
  exact (shiftFunctor (K P) n ⋙ I).map_smul a f

/-- 在实际的源 Verdier 商范畴中，标量作用与移位可交换。 -/
instance shiftLinearQ (n : ℤ) : (shiftFunctor (Q P) n).Linear k := by
  let : Localization.Lifting (q P) (Sigma P)
      (shiftFunctor (K P) n ⋙ q P) (shiftFunctor (Q P) n) :=
    ⟨((q P).commShiftIso n).symm⟩
  exact (Localization.functor_linear_iff (q P) (Sigma P) k
    (shiftFunctor (K P) n ⋙ q P) (shiftFunctor (Q P) n)).mp inferInstance

end LittleFinitistic.SourceVerdier

end

end OAI
