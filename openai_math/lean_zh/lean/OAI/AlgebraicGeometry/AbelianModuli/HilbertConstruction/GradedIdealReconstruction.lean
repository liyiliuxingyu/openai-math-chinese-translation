import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DegreewiseRelations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Homogeneous.IdealIncidence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 分次理想的重构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GradedIdealReconstruction

noncomputable section

/-!
由满足变量乘法关联条件的各次子模实际重构齐次理想。
重构所得理想的每个齐次分量都与指定的分量一致。
逆运算是从齐次理想提取各次关系。
-/

universe u v

variable (R : Type u) [CommRing R] (σ : Type v)
attribute [local instance] MvPolynomial.gradedAlgebra

structure GradedIdealRelations where
  piece : ∀ d, Submodule R (MvPolynomial.homogeneousSubmodule σ R d)
  variable_mul : ∀ d i, piece d ≤ (piece (d + 1)).comap (Homogeneous.MultiplicationMatrices.homogeneousMultiplyX R σ d i)

variable {R σ}

namespace GradedIdealRelations

theorem ext {D E : GradedIdealRelations R σ} (h : D.piece = E.piece) : D = E := by
  cases D
  cases E
  cases h
  rfl

variable (D : GradedIdealRelations R σ)

def toIdeal : Ideal (MvPolynomial σ R) where
  carrier := DegreewiseRelations.degreewiseRelationsSubmodule D.piece
  zero_mem' := (DegreewiseRelations.degreewiseRelationsSubmodule D.piece).zero_mem
  add_mem' := (DegreewiseRelations.degreewiseRelationsSubmodule D.piece).add_mem
  smul_mem' q _p hp := DegreewiseRelations.degreewiseRelations_mul D.piece D.variable_mul hp q

def toHomogeneousIdeal : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R) :=
  ⟨D.toIdeal, by
    intro d p hp
    rw [Homogeneous.ComponentMultiplication.homogeneous_decompose_eq_component]
    exact DegreewiseRelations.degreewiseRelations_component D.piece hp d⟩

theorem toHomogeneousIdeal_degree (d : ℕ) :
    Homogeneous.IdealIncidence.homogeneousDegreeRelations D.toHomogeneousIdeal d = D.piece d := by
  apply Submodule.ext
  intro p
  exact DegreewiseRelations.degreewiseRelations_mem_homogeneous D.piece p

end GradedIdealRelations

def homogeneousIdealRelations (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R)) :
    GradedIdealRelations R σ where
  piece := Homogeneous.IdealIncidence.homogeneousDegreeRelations I
  variable_mul := Homogeneous.IdealIncidence.homogeneousDegreeRelations_multiply I

theorem homogeneousIdealRelations_reconstruct
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R)) :
    (homogeneousIdealRelations I).toHomogeneousIdeal = I := by
  apply HomogeneousIdeal.ext
  apply Ideal.ext
  intro p
  exact (MvPolynomial.mem_iff_homogeneousComponent_mem I.isHomogeneous p).symm

def homogeneousIdealRelationsEquiv :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule σ R) ≃ GradedIdealRelations R σ where
  toFun := homogeneousIdealRelations
  invFun := GradedIdealRelations.toHomogeneousIdeal
  left_inv := homogeneousIdealRelations_reconstruct
  right_inv D := by
    apply GradedIdealRelations.ext
    funext d
    exact D.toHomogeneousIdeal_degree d

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.GradedIdealReconstruction
