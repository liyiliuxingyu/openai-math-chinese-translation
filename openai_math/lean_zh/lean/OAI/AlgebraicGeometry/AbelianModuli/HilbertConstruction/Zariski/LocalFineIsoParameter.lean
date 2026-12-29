import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.LocalIsoRepresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RepresentedIsoMonomorphism
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 局部精细同构参数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.LocalFineIsoParameter

noncomputable section

/-! 当满层结构的级至少为三时，在局部诺特基底每个点的邻域内构造一个表示完整带极化同构函子的拟射影单态射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem polarizedIso_exists_local_quasiProjective_monomorphism
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g N : ℕ} {δ : Fin g → ℕ}
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) (hδ : ∀ i, 0 < δ i) (hN : 3 ≤ N) (x : S) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S), IsOpenImmersion f ∧ x ∈ Set.range f ∧
      ∃ M : Over Y, Nonempty (Projective.ProjectivePresentations.QuasiProjectivePresentation M) ∧ Mono M.hom ∧
        Nonempty (Family.LevelIsoFunctor.familyLevelIsoFunctor (A.pullback f) (B.pullback f) ≅ yoneda.obj M) := by
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
  obtain ⟨Y, f, hf, hx, M, hM, ⟨e⟩⟩ := LocalIsoRepresentation.polarizedIso_exists_local_quasiProjective_representation A B hδ x
  have : IsLocallyNoetherian Y := @isLocallyNoetherian_of_isOpenImmersion Y S f hf inferInstance
  exact ⟨Y, f, hf, hx, M, hM,
    RepresentedIsoMonomorphism.representedPolarizedIsoParameter_mono (A.pullback f) (B.pullback f) hN M e, ⟨e⟩⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Zariski.LocalFineIsoParameter
