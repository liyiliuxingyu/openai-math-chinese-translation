import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionMorphism
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 截面态射与丰沛性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 若一个生成族给出的射影截面态射是仿射的，就可证明原线丛是丰沛的。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem Line.Bundles.LineBundle.isAmple_of_affine_sectionMorphism
    {S X : Scheme.{u}} [CompactSpace X] (f : X ⟶ S) (L : Line.Bundles.LineBundle X) {n : ℕ}
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L.sheaf))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    [hf : IsAffineHom (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs)] : L.IsAmple := by
  refine ⟨isCompact_univ, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hs x
  refine ⟨1, Nat.zero_lt_one, L, Tensor.Powers.isTensorPower_one L.sheaf, s i, hi, ?_⟩
  have h := @IsAffineOpen.preimage _ _ _ (StandardProjectiveCharts.standardProjectiveChart_isAffine Γ(S, ⊤) n i)
    (SectionsProjectiveMorphism.sectionAbsoluteMorphism f s hs) hf
  exact (ProjectiveChart.Preimages.sectionAbsoluteMorphism_preimage f s hs i) ▸ h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
