import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldAffineChartDimension
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StandardSmoothEtaleCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 域上的平展坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldEtaleCoordinates

noncomputable section

/-! 域上的 g 维光滑概形在每一点都有一个具体的仿射坐标片，带有以 g 个变量为多项式坐标的平展态射，且与原来的基域系数映射相容。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

theorem smoothField_exists_affine_etale_coordinates
    {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (g : ℕ) [SmoothOfRelativeDimension g p] (x : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
      (ι : Type) (_ : Finite ι) (φ : MvPolynomial ι K →+* Γ(X, V)),
      Nat.card ι = g ∧ φ.Etale ∧
      φ.comp MvPolynomial.C =
        ((p.appTop ≫ X.presheaf.map V.leTop.op).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) := by
  obtain ⟨V, hV, hx, hstd⟩ := FieldAffineChartDimension.smoothField_exists_affine_chart_dimension p g x
  let c : K →+* Γ(X, V) :=
    (p.appTop ≫ X.presheaf.map V.leTop.op).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let : Algebra K Γ(X, V) := c.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension g K Γ(X, V) := hstd
  obtain ⟨ι, hι, y, hcard, het⟩ := StandardSmoothEtaleCoordinates.exists_etale_polynomial_coordinates_of_standardSmooth K Γ(X, V) g
  let : Finite ι := hι
  let φ : MvPolynomial ι K →ₐ[K] Γ(X, V) := MvPolynomial.aeval y
  exact ⟨V, hV, hx, ι, hι, φ.toRingHom, hcard, het, φ.comp_algebraMap⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.FieldEtaleCoordinates
