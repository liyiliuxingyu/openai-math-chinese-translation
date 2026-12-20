import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.NoetherianAffineProjectivity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityProjectiveBase
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Over.HomOpenCoverDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 局部诺特基底上的刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityLocallyNoetherian

noncomputable section

/-! 水平数至少为三时，在每个局部诺特基底上，保持满水平结构的极化同构都具有唯一性。这里由极化构造所需的射影表示。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem polarizedIsomorphisms_subsingleton_of_locallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hN : 3 ≤ N) :
    Subsingleton (Moduli.Isomorphisms.LevelPreservingIso A B) := by
  refine ⟨fun e d => ?_⟩
  apply Moduli.Isomorphisms.LevelPreservingIso.ext_abelian e d
  apply Over.HomOpenCoverDetection.overHom_eq_of_openCoverPullbacks S.affineOpenCover.openCover
  intro i
  change S.affineOpenCover.I₀ at i
  have : IsAffine (S.affineOpenCover.openCover.X i) :=
    inferInstanceAs (IsAffine (Spec (S.affineOpenCover.X i)))
  have hi : IsOpenImmersion (S.affineOpenCover.openCover.f i) := S.affineOpenCover.openCover.map_prop i
  have : IsLocallyNoetherian (S.affineOpenCover.openCover.X i) :=
    @isLocallyNoetherian_of_isOpenImmersion (S.affineOpenCover.openCover.X i) S
      (S.affineOpenCover.openCover.f i) hi inferInstance
  let b := S.affineOpenCover.openCover.f i
  have : IsNoetherianRing Γ(S.affineOpenCover.openCover.X i, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have := RigidityProjectiveBase.polarizedIsomorphisms_subsingleton_of_sourceProjective (A.pullback b) (B.pullback b)
    (A.pullback b).projectivePresentation_of_noetherian_affine hN
  exact congrArg (fun q : Moduli.Isomorphisms.LevelPreservingIso (A.pullback b) (B.pullback b) => q.abelian.hom)
    (Subsingleton.elim (e.pullback b) (d.pullback b))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.RigidityLocallyNoetherian
