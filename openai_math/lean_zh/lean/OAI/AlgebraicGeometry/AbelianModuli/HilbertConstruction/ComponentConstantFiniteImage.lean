import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ReducedComponentFiniteness
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 分支上为常值与有限像 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ComponentConstantFiniteImage

noncomputable section

/-! 若从诺特概形出发的态射在每个约化不可约分支上都是常值的，则其底层空间上的像有限。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [IsNoetherian X]

theorem finite_range_of_constant_reduced_components (p : X ⟶ Spec (.of K)) (f : X ⟶ Y)
    (h : ∀ (C : Set X) (hC : C ∈ irreducibleComponents X),
      ∃ a : Spec (.of K) ⟶ Y,
        (ReducedClosedSubschemes.reducedClosedInclusion X ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ ≫ p) ≫ a =
          ReducedClosedSubschemes.reducedClosedInclusion X ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ ≫ f) :
    (Set.range f).Finite := by
  have himg (C : Set X) (hC : C ∈ irreducibleComponents X) : (f '' C).Finite := by
    let Z : TopologicalSpace.Closeds X := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
    let i := ReducedClosedSubschemes.reducedClosedInclusion X Z
    obtain ⟨a, ha⟩ := h C hC
    apply (Set.finite_range a).subset
    rintro y ⟨x, hx, rfl⟩
    have hi : x ∈ Set.range i := (ReducedClosedSubschemes.reducedClosedInclusion_range X Z).symm ▸ hx
    obtain ⟨w, hw⟩ := hi
    refine ⟨(i ≫ p) w, ?_⟩
    have hv := congrArg (fun b : ReducedClosedSubschemes.reducedClosedSubscheme X Z ⟶ Y => b w) ha
    change a ((i ≫ p) w) = f (i w) at hv
    exact hv.trans (congrArg f hw)
  rw [← Set.image_univ, ← sUnion_irreducibleComponents (X := X), Set.image_sUnion, Set.sUnion_image]
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.biUnion himg

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ComponentConstantFiniteImage
