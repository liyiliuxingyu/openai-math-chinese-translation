import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubalgebraBaseInclusion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 子代数包含映射的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubalgebraInclusionComposition

noncomputable section

/-! 系数子代数的逐次包含映射复合后等于直接映入最终子代数的包含映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem subalgebraBaseInclusionSpec_trans
    {R A : Type u} [CommRing R] [CommRing A] [Algebra A R]
    (C B : Subalgebra ℤ R) (hCB : C ≤ B) (D : Subalgebra A R) (hBD : B ≤ D.restrictScalars ℤ) :
    SubalgebraBaseInclusion.subalgebraBaseInclusionSpec B D hBD ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) =
      SubalgebraBaseInclusion.subalgebraBaseInclusionSpec C D (hCB.trans hBD) := by
  change Spec.map (CommRingCat.ofHom (SubalgebraBaseInclusion.subalgebraBaseInclusion B D hBD)) ≫
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) =
      Spec.map (CommRingCat.ofHom (SubalgebraBaseInclusion.subalgebraBaseInclusion C D (hCB.trans hBD)))
  rw [← Spec.map_comp]
  congr 1

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SubalgebraInclusionComposition
