import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ProjectivePolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ZeroGraphUniversalBound
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polarized.ProductPowerEmbedding
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.LevelIsoFunctor
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Noetherian.AffineIsoRepresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 同构函子的可表性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.IsoRepresentation

noncomputable section

/-! 在连通诺特仿射底上的极化同构全函子由所构造的拟射影概形表示。嵌入与图像的通用界都由极化导出。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj
universe u

theorem connectedNoetherianAffine_polarizedIso_quasiProjective_representation
    {S : Scheme.{u}} [IsAffine S] [IsNoetherian S] [ConnectedSpace S]
    {g N : ℕ} [NeZero N] {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hδ : ∀ i, 0 < δ i) :
    ∃ M : Over S, Nonempty (Projective.ProjectivePresentations.QuasiProjectivePresentation M) ∧
      Nonempty (Family.LevelIsoFunctor.familyLevelIsoFunctor A B ≅ yoneda.obj M) := by
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let E := Polarized.ProductPowerEmbedding.polarizedProductPowerEmbedding A B
  let j := E.relativeMorphism A.graphBundle B.graphBundle
  obtain ⟨Q, hQ⟩ := ProjectivePolynomial.graph_exists_connectedNoetherianHilbertPolynomial j
    (1 : A.abelian.scheme ⟶ B.abelian.scheme)
  let P := Q.comp (Polynomial.C (2 : ℚ) * Polynomial.X)
  exact ⟨Bounded.PolarizedLevelIntersection.boundedPolarizedLevelIsoParameter A B j P,
    ⟨Bounded.PolarizedLevelIntersection.boundedPolarizedLevelIsoParameterQuasiProjectivePresentation A B j P⟩,
    ⟨(Family.LevelIsoFunctor.boundedFamilyLevelIsoForgetIso A B j P
      (Polarized.ZeroGraphUniversalBound.polarized_universalGraphBound_of_zeroGraph A B E Q hQ)).symm ≪≫
      (Noetherian.AffineIsoRepresentation.noetherianAffine_boundedPolarizedLevelClassifyingIso A B j P hδ).symm⟩⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.IsoRepresentation
