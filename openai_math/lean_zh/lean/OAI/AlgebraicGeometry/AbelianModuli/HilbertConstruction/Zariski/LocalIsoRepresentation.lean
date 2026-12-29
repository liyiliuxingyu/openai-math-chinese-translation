import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.AffineNeighborhoods
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.IsoRepresentation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 同构函子的局部表示 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.LocalIsoRepresentation

noncomputable section

/-! 在局部诺特基底每个点的某个邻域上，为完整带极化同构函子构造出一个拟射影表示。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem polarizedIso_exists_local_quasiProjective_representation
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} [NeZero N] {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hδ : ∀ i, 0 < δ i) (x : S) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S), IsOpenImmersion f ∧ x ∈ Set.range f ∧
      ∃ M : Over Y, Nonempty (Projective.ProjectivePresentations.QuasiProjectivePresentation M) ∧
        Nonempty (Family.LevelIsoFunctor.familyLevelIsoFunctor (A.pullback f) (B.pullback f) ≅ yoneda.obj M) := by
  obtain ⟨Y, f, hf, hY, hN, hc, hx⟩ := Connected.AffineNeighborhoods.exists_connected_affine_openNeighborhood S x
  obtain ⟨M, hM, he⟩ := Connected.IsoRepresentation.connectedNoetherianAffine_polarizedIso_quasiProjective_representation
    (A.pullback f) (B.pullback f) hδ
  exact ⟨Y, f, hf, hx, M, hM, he⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.LocalIsoRepresentation
