import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Poincare.AffineNeighborhoodCohomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 仿射情形的上同调公式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在对偶簇的每个仿射开集上，实际的 Poincaré 族的上同调集中在次数 g。其最高次上同调是坐标环模去由零截面的实际逆像定义的理想所得的商，即使逆像为空也如此。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem PolarizationData.PolarizedAbelianWithFullLevel.poincareAffine_cohomology_formula
    {K : Type u} [Field K] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K))) (D : Dual.Data.DualAbelianData A.abelian)
    (hg : 0 < g) (hN : 3 ≤ N) (hNk : (N : K) ≠ 0)
    {T : Scheme.{u}} [IsAffine T] (t : T ⟶ D.abelian.scheme.left) [IsOpenImmersion t] :
    let p := pullback.fst D.abelian.scheme.hom A.abelian.scheme.hom;
    let b := pullback.snd p t;
    let L := D.poincare.pullback (pullback.fst p t);
    (∀ q : ℕ, q ≠ g → IsZero ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor b.appTop.hom q).obj L.sheaf)) ∧
    Nonempty (((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor b.appTop.hom g).obj L.sheaf) ≅
      ModuleCat.of Γ(T, ⊤) (Γ(T, ⊤) ⧸ D.poincareAffineParameterIdeal t)) := by
  classical
  by_cases hx : η[D.abelian.scheme].left (IsLocalRing.closedPoint K) ∈ Set.range t
  · exact A.poincareAffine_neighborhood_cohomology_residue D hg hN hNk t hx
  · have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (t ≫ D.abelian.scheme.hom)
    have : IsNoetherianRing Γ(T, ⊤) :=
      isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion T.isoSpec.inv)
    have hoff : t ⁻¹' Set.range η[D.abelian.scheme].left = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x h
      obtain ⟨y, hy⟩ := h
      apply hx
      exact ⟨x, hy.symm.trans (congrArg η[D.abelian.scheme].left
        (@Subsingleton.elim (PrimeSpectrum K) inferInstance y (IsLocalRing.closedPoint K)))⟩
    have hI : D.poincareAffineParameterIdeal t = ⊤ := by
      erw [Dual.Data.DualAbelianData.poincareAffineParameterIdeal, Affine.ParameterVanishingIdeal.affineParameterVanishingIdeal,
        hoff, Set.image_empty, PrimeSpectrum.vanishingIdeal_empty]
    have hQ : IsZero (ModuleCat.of Γ(T, ⊤) (Γ(T, ⊤) ⧸ D.poincareAffineParameterIdeal t)) := by
      rw [hI]
      exact ModuleCat.isZero_of_subsingleton _
    have hvan := D.poincareAffine_coefficientCohomology_vanish_off_zero t hoff
    exact ⟨fun q _ => hvan q, ⟨(hvan g).iso hQ⟩⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
