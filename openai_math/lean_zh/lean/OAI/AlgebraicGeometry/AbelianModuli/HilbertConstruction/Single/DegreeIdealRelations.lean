import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.DegreeRelationExtension
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 理想的各次关系 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.DegreeIdealRelations

noncomputable section

/-! 由一个齐次子模生成的理想，其各次关系由该子模通过反复乘以变量扩张得到。 -/

universe u v

variable {R : Type u} [CommRing R] {σ : Type v} (N : ℕ)
variable (K : Submodule R (MvPolynomial.homogeneousSubmodule σ R N))
variable (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R))
variable (hI : I.toIdeal = Ideal.span
  (K.map (MvPolynomial.homogeneousSubmodule σ R N).subtype : Set (MvPolynomial σ R)))

include hI in
theorem singleDegreeRelations_reconstruct : (DegreeRelationExtension.singleDegreeRelations N K).toHomogeneousIdeal = I :=
  HomogeneousIdeal.ext ((DegreeRelationExtension.singleDegreeRelations_ideal N K).trans hI.symm)

include hI in
theorem singleDegreePiece_eq_relations (d : ℕ) :
    DegreeRelationExtension.singleDegreePiece N K d = Homogeneous.IdealIncidence.homogeneousDegreeRelations I d := by
  have h := (DegreeRelationExtension.singleDegreeRelations N K).toHomogeneousIdeal_degree d
  rw [singleDegreeRelations_reconstruct N K I hI] at h
  exact h.symm

include hI in
theorem singleDegreeIdeal_relations_below (d : ℕ) (hd : d < N) :
    Homogeneous.IdealIncidence.homogeneousDegreeRelations I d = ⊥ := by
  rw [← singleDegreePiece_eq_relations N K I hI d, DegreeRelationExtension.singleDegreePiece_below N K d hd]

include hI in
theorem singleDegreeIdeal_relations_succ (d : ℕ) (hd : N ≤ d) :
    Homogeneous.IdealIncidence.homogeneousDegreeRelations I (d + 1) =
      ⨆ i : σ, (Homogeneous.IdealIncidence.homogeneousDegreeRelations I d).map (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i) := by
  rw [← singleDegreePiece_eq_relations N K I hI (d + 1),
    DegreeRelationExtension.singleDegreePiece_succ N K d hd, singleDegreePiece_eq_relations N K I hI d]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.DegreeIdealRelations
