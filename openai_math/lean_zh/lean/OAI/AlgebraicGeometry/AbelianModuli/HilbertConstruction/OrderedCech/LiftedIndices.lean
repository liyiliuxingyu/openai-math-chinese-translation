import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.FiniteSubsets
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 提升后的指标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.LiftedIndices

noncomputable section

/-! 提升 Čech 覆盖指标所在的宇宙会保持其有序元组和面。 -/

universe u v

def orderedCechIndexULiftEquiv (ι : Type v) [LinearOrder ι] (q : ℕ) :
    Ordered.SectionCechIndices.OrderedCechIndex (ULift.{u} ι) q ≃ Ordered.SectionCechIndices.OrderedCechIndex ι q where
  toFun a := ⟨fun k ↦ (a.val k).down, fun _ _ h ↦ a.property h⟩
  invFun a := ⟨fun k ↦ ULift.up (a.val k), fun _ _ h ↦ a.property h⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; rfl

theorem orderedCechIndexULiftEquiv_delete {ι : Type v} [LinearOrder ι] {q : ℕ}
    (a : Ordered.SectionCechIndices.OrderedCechIndex (ULift.{u} ι) (q + 1)) (k : Fin (q + 2)) :
    orderedCechIndexULiftEquiv ι q (a.delete k) =
      (orderedCechIndexULiftEquiv ι (q + 1) a).delete k := rfl

def orderedCechLiftedFinsetEquiv (ι : Type v) [LinearOrder ι] (q : ℕ) :
    Ordered.SectionCechIndices.OrderedCechIndex (ULift.{u} ι) q ≃ {s : Finset ι // s.card = q + 1} :=
  (orderedCechIndexULiftEquiv ι q).trans (FiniteSubsets.orderedCechIndexFinsetEquiv ι q)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.OrderedCech.LiftedIndices
