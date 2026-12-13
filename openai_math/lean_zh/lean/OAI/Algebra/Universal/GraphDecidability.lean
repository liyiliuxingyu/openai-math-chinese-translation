import OAI.Algebra.Universal.GraphCriterion
import Mathlib.Data.Fintype.Powerset
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 固定规模的图见证的可判定性

两点连通，当且仅当这对点属于每个包含所有标记边的布尔值等价关系。
当底集有限时，这一刻画给出了可执行的判定过程，进而可以判定
每个固定规模下是否存在图见证。这些结果没有给出
`HasGraphWitness` 中见证规模的上界。
-/

namespace FiniteCongruence

/-- 若一个布尔值关系是包含每条标记边的等价关系，则称其为闭的。 -/
def ClosedMarking {Lat Carrier : Type} [LE Lat] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (rel : Carrier → Carrier → Bool) : Prop :=
  (∀ point, rel point point = true) ∧
  (∀ left right, rel left right = true → rel right left = true) ∧
  (∀ left middle right, rel left middle = true → rel middle right = true → rel left right = true) ∧
  (∀ left right, Marked color seeds left right → rel left right = true)

/-- 连通关系是所有包含全部标记边的布尔值等价关系之交。
这一刻画用到了经典逻辑，但允许进行有限枚举。 -/
theorem connected_iff_closedMarkings {Lat Carrier : Type} [LE Lat]
    (color : Carrier → Carrier → Lat) (seeds : Finset (Carrier × Carrier)) (left right : Carrier) :
    Connected color seeds left right ↔
      ∀ rel : Carrier → Carrier → Bool, ClosedMarking color seeds rel → rel left right = true := by
  constructor
  · intro connected rel closed
    induction connected with
    | rel first second marked => exact closed.2.2.2 first second marked
    | refl point => exact closed.1 point
    | symm first second _ inductionHyp => exact closed.2.1 first second inductionHyp
    | trans first middle last _ _ firstHyp secondHyp =>
      exact closed.2.2.1 first middle last firstHyp secondHyp
  · classical
    intro contained
    let rel : Carrier → Carrier → Bool := fun first second =>
      decide (Connected color seeds first second)
    have closed : ClosedMarking color seeds rel := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro point
        exact decide_eq_true (Relation.EqvGen.refl point)
      · intro first second related
        exact decide_eq_true (Relation.EqvGen.symm first second (of_decide_eq_true related))
      · intro first middle last firstRelated secondRelated
        exact decide_eq_true (Relation.EqvGen.trans first middle last
          (of_decide_eq_true firstRelated) (of_decide_eq_true secondRelated))
      · intro first second marked
        exact decide_eq_true (Relation.EqvGen.rel first second marked)
    exact of_decide_eq_true (contained rel closed)

instance decidableAdmissible {Lat Carrier : Type} [LE Lat] [DecidableLE Lat] [Fintype Carrier]
    (color : Carrier → Carrier → Lat) (placement : Carrier → Carrier) :
    Decidable (Admissible color placement) :=
  inferInstanceAs (Decidable
    (∀ left right, color (placement left) (placement right) ≤ color left right))

instance decidableMarked {Lat Carrier : Type} [LE Lat] [DecidableLE Lat]
    [Fintype Carrier] [DecidableEq Carrier] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (left right : Carrier) :
    Decidable (Marked color seeds left right) :=
  inferInstanceAs (Decidable
    (∃ placement : Carrier → Carrier, Admissible color placement ∧
      ∃ edge ∈ seeds, placement edge.1 = left ∧ placement edge.2 = right))

instance decidableClosedMarking {Lat Carrier : Type} [LE Lat] [DecidableLE Lat]
    [Fintype Carrier] [DecidableEq Carrier] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (rel : Carrier → Carrier → Bool) :
    Decidable (ClosedMarking color seeds rel) :=
  inferInstanceAs (Decidable
    ((∀ point, rel point point = true) ∧
    (∀ left right, rel left right = true → rel right left = true) ∧
    (∀ left middle right, rel left middle = true → rel middle right = true → rel left right = true) ∧
    (∀ left right, Marked color seeds left right → rel left right = true)))

instance decidableConnected {Lat Carrier : Type} [LE Lat] [DecidableLE Lat]
    [Fintype Carrier] [DecidableEq Carrier] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (left right : Carrier) :
    Decidable (Connected color seeds left right) :=
  decidable_of_iff
    (∀ rel : Carrier → Carrier → Bool, ClosedMarking color seeds rel → rel left right = true)
    (connected_iff_closedMarkings color seeds left right).symm

/-- 可执行的固定规模检验，其计算部分不涉及经典选择公理。 -/
def graphWitnessDecidable (Lat Carrier : Type) [Fintype Lat] [Lattice Lat] [OrderBot Lat]
    [DecidableEq Lat] [DecidableLE Lat] [Fintype Carrier] [DecidableEq Carrier]
    (color : Carrier → Carrier → Lat) : Decidable (IsGraphWitness color) :=
  inferInstanceAs (Decidable
    ((∀ left right, color left right = color right left) ∧
    (∀ left right, color left right = ⊥ ↔ left = right) ∧
    (∀ left right middle, color left right ≤ color left middle ⊔ color middle right) ∧
    (∀ lower upper : Lat, ¬ lower ≤ upper →
      ∃ left right, color left right ≤ lower ∧ ¬ color left right ≤ upper) ∧
    (∀ seeds : Finset (Carrier × Carrier), seeds.Nonempty → ∀ left right,
      color left right ≤ seeds.sup (fun edge => color edge.1 edge.2) →
        Connected color seeds left right)))

/-- 给定固定的候选规模，可以判定是否存在该规模的着色图见证。 -/
def graphSizeDecidable (Lat : Type) [Fintype Lat] [Lattice Lat] [OrderBot Lat]
    [DecidableEq Lat] [DecidableLE Lat] (size : ℕ) :
    Decidable (0 < size ∧ ∃ color : Fin size → Fin size → Lat, IsGraphWitness color) := by
  letI : DecidablePred (fun color : Fin size → Fin size → Lat => IsGraphWitness color) :=
    graphWitnessDecidable Lat (Fin size)
  infer_instance

end FiniteCongruence

end OAI
