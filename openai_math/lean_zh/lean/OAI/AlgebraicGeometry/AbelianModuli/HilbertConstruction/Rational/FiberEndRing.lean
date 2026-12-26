import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.EndRingEquivalence
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Rational.FiberBundleIsomorphisms
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 纤维的自同态环 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 借助有理点处的纤维，可将连通既约固有概形上线丛的自同态环与该纤维的自同态环等同起来。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}

def Line.Bundles.LineBundle.rationalFiberEndRingEquiv (p : X ⟶ Spec (.of K))
    [UniversallyClosed p] [IsReduced X] [ConnectedSpace X]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) (L : Line.Bundles.LineBundle X) :
    End L.sheaf ≃+* End (L.pullback x).sheaf := by
  letI : IsIso x.appTop := (Proper.ConnectedReducedConstants.properConnectedReducedPointGlobalIso p x hx).isIso_inv
  refine RingEquiv.ofBijective (LineBundle.EndRing.moduleFunctorEndRingHom (Scheme.Modules.pullback x) L.sheaf)
    ⟨Line.Bundles.LineBundle.endPullback_atRationalPoint_injective p x hx L (L.pullback x).trivialization_of_subsingleton.symm,
      ?_⟩
  intro ψ
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso x.appTop).2 ((L.pullback x).endScalar ψ)
  refine ⟨Global.ModuleScalars.globalModuleScalar L.sheaf r, ?_⟩
  change (Scheme.Modules.pullback x).map (Global.ModuleScalars.globalModuleScalar L.sheaf r) = ψ
  rw [Global.ScalarBaseChange.globalModuleScalar_pullback, hr]
  apply (L.pullback x).endScalar_injective
  exact (L.pullback x).endScalar_globalModuleScalar ((L.pullback x).endScalar ψ)

theorem Line.Bundles.LineBundle.rationalFiberEndRingEquiv_apply (p : X ⟶ Spec (.of K))
    [UniversallyClosed p] [IsReduced X] [ConnectedSpace X]
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) (L : Line.Bundles.LineBundle X) (φ : End L.sheaf) :
    Line.Bundles.LineBundle.rationalFiberEndRingEquiv p x hx L φ = (Scheme.Modules.pullback x).map φ := rfl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
