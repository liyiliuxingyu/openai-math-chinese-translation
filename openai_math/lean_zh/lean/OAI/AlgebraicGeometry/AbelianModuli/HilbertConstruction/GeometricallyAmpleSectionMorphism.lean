import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.AmplePullbackFiniteness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.RelativeProjective.TwistingBundle
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由几何纤维上丰沛的线丛的截面给出的态射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GeometricallyAmpleSectionMorphism

noncomputable section

/-! 在固有概形上，若一个线丛在每个几何纤维上都丰沛，则整体生成它的有限截面族定义到基底上射影空间的有限态射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem sectionProjectiveMorphism_isFinite_of_geometric_ample
    {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] (L : Line.Bundles.LineBundle X) {n : ℕ}
    (s : Fin (n + 1) → (Line.Bundles.structureModule X ⟶ L.sheaf))
    (hs : ∀ x : X, ∃ i, x ∈ Ample.LineBundles.sectionNonvanishing (s i))
    (hL : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S),
      (L.pullback (Limits.pullback.fst f b)).IsAmple) :
    IsFinite (SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs).left := by
  let a := SectionsProjectiveMorphism.sectionProjectiveMorphism f s hs
  have : IsProper (a.left ≫ (Projective.ProjectivePresentations.projectiveSpaceOver S n).hom) := a.w.symm ▸ inferInstanceAs (IsProper f)
  have : IsProper a.left := IsProper.of_comp a.left (Projective.ProjectivePresentations.projectiveSpaceOver S n).hom
  apply Relative.AmplePullbackFiniteness.proper_overMap_isFinite_of_geometric_ample_pullback a (RelativeProjective.TwistingBundle.relativeProjectiveTwistingBundle S n)
  intro K _ _ b
  let e := RelativeProjective.TwistingBundle.sectionProjectiveTwistingBundleIso f s hs
  exact (hL K b).of_iso ((Scheme.Modules.pullback (Limits.pullback.fst f b)).mapIso e.symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GeometricallyAmpleSectionMorphism
