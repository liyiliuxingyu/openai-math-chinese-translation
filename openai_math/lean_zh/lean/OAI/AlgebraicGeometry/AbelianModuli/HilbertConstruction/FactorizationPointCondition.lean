import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FactorizationPointLift
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 分解的点条件 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FactorizationPointCondition

noncomputable section

/-! 闭参数上的投影同构判据恰好等价于在原检验映射之上存在一个投影可逆的分解。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

def HasIsomorphicFactorization {R T : Scheme.{u}} {X P Z A : Over R}
    (j : Z ⟶ P) (i : X ⟶ P) (p : Z ⟶ A) (c : T ⟶ R) : Prop :=
  ∃ h : (Over.pullback c).obj X ⟶ (Over.pullback c).obj Z,
    h ≫ (Over.pullback c).map j = (Over.pullback c).map i ∧
      IsIso (h ≫ (Over.pullback c).map p)

theorem HasIsomorphicFactorization.existsUnique {R T : Scheme.{u}} {X P Z A : Over R}
    {j : Z ⟶ P} [IsClosedImmersion j.left] {i : X ⟶ P} {p : Z ⟶ A} {c : T ⟶ R}
    (hc : HasIsomorphicFactorization j i p c) :
    ∃! h : (Over.pullback c).obj X ⟶ (Over.pullback c).obj Z,
      h ≫ (Over.pullback c).map j = (Over.pullback c).map i := by
  obtain ⟨h, hh, _⟩ := hc
  have : IsClosedImmersion ((Over.pullback c).map j).left := Projective.PresentationBaseChange.overPullback_map_closed j c
  have : Mono ((Over.pullback c).map j) := Over.mono_of_mono_left _
  exact ⟨h, hh, fun k hk => (cancel_mono _).mp (hk.trans hh.symm)⟩

theorem factorizationPointLift_condition_iff
    {S : Scheme.{u}} (M : Over S) [IsLocallyNoetherian M.left] {X P Z A : Over M.left}
    [IsProper X.hom] [Flat X.hom] (j : Z ⟶ P) [IsClosedImmersion j.left] (i : X ⟶ P)
    (p : Z ⟶ A) {T : Over S} (c : T ⟶ Proper.FactorizationParameter.properFactorizationParameter M j i) :
    HasIsomorphicFactorization j i p (c ≫ Proper.FactorizationParameter.properFactorizationParameterInclusion M j i).left ↔
      IsIso ((Over.pullback c.left).map (FactorizationProjection.factorizationProjection M j i p)) := by
  constructor
  · rintro ⟨h, hh, hi⟩
    have he := FactorizationPointLift.factorizationPointLift_unique M j i c h hh
    rw [he] at hi
    exact (FactorizationPointLift.factorizationPointLift_projection_isIso_iff M j i c p).mp hi
  · intro hi
    exact ⟨FactorizationPointLift.factorizationPointLift M j i c, FactorizationPointLift.factorizationPointLift_fac M j i c,
      (FactorizationPointLift.factorizationPointLift_projection_isIso_iff M j i c p).mpr hi⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FactorizationPointCondition
