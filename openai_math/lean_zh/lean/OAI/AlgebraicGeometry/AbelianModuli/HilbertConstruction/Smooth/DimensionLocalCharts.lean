import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.SmoothDimensionOpen
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.RelativeDimensionUniqueness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 维数与局部坐标片 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DimensionLocalCharts

noncomputable section

/-! 光滑态射的源概形中每一点都有一个开邻域，在该邻域上态射光滑且相对维数固定。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem standardSmooth_exists_relativeDimension {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (hf : f.IsStandardSmooth) : ∃ n, f.IsStandardSmoothOfRelativeDimension n := by
  let : Algebra R B := f.toAlgebra
  let : Algebra.IsStandardSmooth R B := hf
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth R B).out
  let : Finite σ := hσ
  let : Finite ι := hι
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

theorem smoothDimension_resLE_of_standardSmooth {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hf : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (f.resLE U V e) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
  let Q : ∀ {R B : Type u} [CommRing R] [CommRing B], (R →+* B) → Prop :=
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
  have : (RingHom.toMorphismProperty Q).RespectsIso := RingHom.toMorphismProperty_respectsIso_iff.mp
    (RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)))
  exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty Q) (arrowResLEAppIso f U V e)).mpr
    (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)) _ hf)

theorem smooth_exists_sourceOpen_relativeDimension {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X) :
    ∃ (n : ℕ) (V : X.Opens), x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp inferInstance x
  obtain ⟨n, hn⟩ := standardSmooth_exists_relativeDimension _ hf
  have : SmoothOfRelativeDimension n (f.resLE U V e) := smoothDimension_resLE_of_standardSmooth f n hU hV e hn
  have hc : SmoothOfRelativeDimension (n + 0) (f.resLE U V e ≫ U.ι) :=
    smoothOfRelativeDimension_comp n 0 _ _
  rw [Nat.add_zero, Scheme.Hom.resLE_comp_ι] at hc
  exact ⟨n, V, hx, hc⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.DimensionLocalCharts
