import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.ProjectivePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 坐标图的生成元 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ChartGenerators

noncomputable section

/-!
有限型概形的仿射坐标图的环中的有限生成族。
这里确定了一个有限的局部函数列表，截面延拓论证
必须把这些函数实现为比值。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}}

/-- 仿射概形的整体函数环之间的实际映射是有限型的。 -/
theorem affine_globalSections_finiteType (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] : f.appTop.hom.FiniteType :=
  HasRingHomProperty.appTop (P := @LocallyOfFiniteType) _ inferInstance

/-- 仿射底概形上的有限型概形的每个仿射坐标图，其坐标环在底环上
都有一个有限有序生成族。 -/
theorem affine_chart_generators (f : X ⟶ S) [IsAffine S] [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := (U.ι ≫ f).appTop.hom.toAlgebra
    ∃ (k : ℕ) (v : Fin k → Γ(U.toScheme, ⊤)),
      Algebra.adjoin Γ(S, ⊤) (Set.range v) = ⊤ := by
  let := (U.ι ≫ f).appTop.hom.toAlgebra
  have : IsAffine U.toScheme := hU
  have : Algebra.FiniteType Γ(S, ⊤) Γ(U.toScheme, ⊤) :=
    affine_globalSections_finiteType (U.ι ≫ f)
  obtain ⟨k, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  refine ⟨k, fun i => φ (MvPolynomial.X i), ?_⟩
  rw [Algebra.adjoin_range_eq_range_aeval]
  have he : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) = φ :=
    (MvPolynomial.aeval_unique φ).symm
  apply (congrArg AlgHom.range he).trans
  apply top_unique
  intro b _
  exact hφ b

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.ChartGenerators
