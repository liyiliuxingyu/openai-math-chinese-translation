import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.StructureAntilinearCovector
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Abelian.IntrinsicAdapter
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.StructureComplexScalars
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 概形结构的界 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Abelian.SchemeStructureBound

noncomputable section

/-! 在原来以射影方式给出的阿贝尔概形上，使用其实际的
复标量作用和相对维数，H1 界仍成立。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {g : ℕ} (A : HilbertConstruction.Abelian.Schemes.AbelianScheme g Foundations.Scheme.ProjectiveSpace.complexBase)
    (P : Foundations.Scheme.SmoothProjective.ProjectivePresentation A.scheme.left A.scheme.hom)

include P

theorem abelianSchemeStructureH1_finiteDimensional :
    let := StructureComplexScalars.structureH1ComplexModule A.scheme
    FiniteDimensional ℂ (SheafCohomology.AffineH.Projective.H (HilbertConstruction.Line.Bundles.structureModule A.scheme.left) 1) :=
  StructureAntilinearCovector.abelianStructureH1_finiteDimensional (IntrinsicAdapter.AbelianIntrinsicAdapter.native A P)

theorem abelianSchemeStructureH1_finrank_le :
    let := StructureComplexScalars.structureH1ComplexModule A.scheme
    Module.finrank ℂ (SheafCohomology.AffineH.Projective.H (HilbertConstruction.Line.Bundles.structureModule A.scheme.left) 1) ≤ g := by
  let := StructureComplexScalars.structureH1ComplexModule A.scheme
  exact (StructureAntilinearCovector.abelianStructureH1_finrank_le (IntrinsicAdapter.AbelianIntrinsicAdapter.native A P)).trans_eq
    (IntrinsicAdapter.AbelianIntrinsicAdapter.dimension_eq A)

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Abelian.SchemeStructureBound
