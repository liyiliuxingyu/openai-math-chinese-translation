import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.ProjectiveSerreVanishing
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingSectionsFinite
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # Serre 消没 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.SerreVanishing

noncomputable section

/-! 对诺特仿射谱上的每个射影闭嵌入，实际的相对超平面丛满足一致的 Serre 消没性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem relativeEmbedding_tensorTwistingPowers_eventually_vanish
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} {X : Over (Spec (.of R))}
    (i : X ⟶ Projective.ProjectivePresentations.projectiveSpaceOver (Spec (.of R)) n) [IsClosedImmersion i.left]
    (M : X.left.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ B : ℕ, ∀ d : ℕ, B ≤ d → ∀ q : ℕ,
      IsZero ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap X.hom) (q + 1)).obj
        (Tensor.ProductSheaf.tensorModule M (((TwistingBundle.relativeProjectiveTwistingBundle (Spec (.of R)) n).pullback i.left).tensorPower d).sheaf)) := by
  obtain ⟨B, hB⟩ := Closed.ProjectiveSerreVanishing.ClosedProjectiveEmbedding.tensorTwistingPowers_eventually_vanish
    (TwistingSectionsFinite.relativeEmbeddingAffineMap i) M
  refine ⟨B, fun d hd q ↦ ?_⟩
  let E := Tensor.ProductSheaf.tensorModuleCongr (Iso.refl M)
    ((TensorPower.Maps.tensorPowerFunctor X.left d).mapIso (TwistingSectionsFinite.relativeEmbeddingAffineTwistingIso i))
  exact (hB d hd q).of_iso
    ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap X.hom) (q + 1)).mapIso E).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.SerreVanishing
