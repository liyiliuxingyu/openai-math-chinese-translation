import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SectionAdjunction
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.Frames
import Mathlib.RingTheory.Spectrum.Prime.Topology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 谱上线丛的标架 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.SpectrumLineBundleFrames

noncomputable section

/-! 局部环的谱上的每个线丛都有整体标架。
事实上，包含闭点的平凡化开集覆盖整个谱。
所得同构是实际的层之间的同构。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem localSpectrum_lineBundle_trivial {R : Type u} [CommRing R] [IsLocalRing R]
    (L : Line.Bundles.LineBundle (Spec (.of R))) : Nonempty (L.sheaf ≅ Line.Bundles.structureModule (Spec (.of R))) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := L.locallyTrivial (IsLocalRing.closedPoint R)
  have htop : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hU
  subst U
  let f := (⊤ : (Spec (.of R)).Opens).ι
  have : IsIso f := isIso_of_isOpenImmersion_of_opensRange_eq_top f (by simp [f])
  let F := Scheme.Modules.pullback f
  have : F.IsEquivalence := Affine.SectionAdjunction.AffineSectionAdjunction.pullback_equivalence (asIso f)
  exact ⟨F.preimageIso (e ≪≫ (Line.Bundles.structureModulePullbackIso f).symm)⟩

def localSpectrumLineBundleIso {R : Type u} [CommRing R] [IsLocalRing R]
    (L : Line.Bundles.LineBundle (Spec (.of R))) : L.sheaf ≅ Line.Bundles.structureModule (Spec (.of R)) :=
  Classical.choice (localSpectrum_lineBundle_trivial L)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.SpectrumLineBundleFrames
