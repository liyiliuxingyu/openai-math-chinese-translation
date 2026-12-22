import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.BaseCoverVanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.CartesianCohomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 开基底上的消失性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在与零截面不相交的每个分离的局部诺特参数概形上，实际的 Poincaré 族的上同调均为零。用仿射开集作局部计算，再用实际的 Čech 覆盖将其推广到整体。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem Dual.Data.DualAbelianData.poincare_cartesian_cohomology_vanish_off_zero
    {S T : Scheme.{u}} [T.IsSeparated] [IsLocallyNoetherian T]
    {g : ℕ} {A : Abelian.Schemes.AbelianScheme g S} (D : Dual.Data.DualAbelianData A)
    (t : T ⟶ D.abelian.scheme.left)
    (hoff : t ⁻¹' Set.range η[D.abelian.scheme].left = ∅)
    {P : Scheme.{u}} {a : P ⟶ (D.abelian.scheme ⊗ A.scheme).left} {b : P ⟶ T}
    (H : IsPullback a b (pullback.fst D.abelian.scheme.hom A.scheme.hom) t) (q : ℕ) :
    Subsingleton (Zariski.Cohomology.ZariskiCohomology.H (D.poincare.pullback a).sheaf q) := by
  let M := (D.poincare.pullback a).sheaf
  apply Affine.BaseCoverVanishing.cohomology_vanish_of_affine_base_opens b M
  intro V hV n
  have : IsAffine V.toScheme := hV
  have : IsNoetherianRing Γ(V.toScheme, ⊤) :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion V.toScheme.isoSpec.inv)
  let W := b ⁻¹ᵁ V
  let a' := W.ι ≫ a
  let b' := b ∣_ V
  let t' := V.ι ≫ t
  have H' : IsPullback a' b' (pullback.fst D.abelian.scheme.hom A.scheme.hom) t' :=
    ((isPullback_morphismRestrict b V).paste_vert H.flip).flip
  have hoff' : t' ⁻¹' Set.range η[D.abelian.scheme].left = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : V.ι x ∈ t ⁻¹' Set.range η[D.abelian.scheme].left := hx
    rw [hoff] at h
    exact h
  have hzero := D.poincareAffine_cartesian_cohomology_vanish_off_zero t' hoff' H' n
  have : Subsingleton (Zariski.Cohomology.ZariskiCohomology.H (D.poincare.pullback a').sheaf n) :=
    ModuleCat.subsingleton_of_isZero hzero
  let e : M.restrict W.ι ≅ (D.poincare.pullback a').sheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M ≪≫
      (Scheme.Modules.pullbackComp W.ι a).app D.poincare.sheaf
  exact ((Zariski.Cohomology.ZariskiCohomology.zariskiFunctor W.toScheme n).mapIso e).addCommGroupIsoToAddEquiv.injective.subsingleton

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
