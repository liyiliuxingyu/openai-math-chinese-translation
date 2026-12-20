import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.MorphismEqualityIdeal
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 固有情形下的方程理想 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProperEquationIdeals

noncomputable section

/-! 对源为固有平坦概形的有限列具体态射方程，存在一个统一的定义理想，在任意基变换后仍给出精确判据。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

structure ProperFamilyMorphismEquation (S : Scheme.{u}) where
  source : Over S
  target : Over S
  proper : IsProper source.hom
  flat : Flat source.hom
  separated : IsSeparated target.hom
  lhs : source ⟶ target
  rhs : source ⟶ target

attribute [instance] ProperFamilyMorphismEquation.proper ProperFamilyMorphismEquation.flat
  ProperFamilyMorphismEquation.separated

def ProperFamilyMorphismEquation.ideal {S : Scheme.{u}} [IsLocallyNoetherian S]
    (e : ProperFamilyMorphismEquation S) : S.IdealSheafData := Proper.MorphismEqualityIdeal.properMorphismEqualityIdeal e.lhs e.rhs

theorem ProperFamilyMorphismEquation.ideal_test {S T : Scheme.{u}} [IsLocallyNoetherian S]
    (e : ProperFamilyMorphismEquation S) (c : T ⟶ S) :
    e.ideal.comap c = ⊥ ↔ (Over.pullback c).map e.lhs = (Over.pullback c).map e.rhs :=
  Proper.MorphismEqualityIdeal.properMorphismEqualityIdeal_test e.lhs e.rhs c

def properEquationListIdeal {S : Scheme.{u}} [IsLocallyNoetherian S]
    (R : List (ProperFamilyMorphismEquation S)) : S.IdealSheafData :=
  R.foldr (fun e I => e.ideal ⊔ I) ⊥

theorem properEquationListIdeal_test {S T : Scheme.{u}} [IsLocallyNoetherian S]
    (R : List (ProperFamilyMorphismEquation S)) (c : T ⟶ S) :
    (properEquationListIdeal R).comap c = ⊥ ↔
      ∀ e ∈ R, (Over.pullback c).map e.lhs = (Over.pullback c).map e.rhs := by
  induction R with
  | nil => simp [properEquationListIdeal]
  | cons e R ih =>
      change (e.ideal ⊔ properEquationListIdeal R).comap c = ⊥ ↔ _
      rw [Scheme.IdealSheafData.comap_sup, sup_eq_bot_iff, e.ideal_test c, ih, List.forall_mem_cons]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.ProperEquationIdeals
