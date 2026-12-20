import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.Charts
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Eval
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 多项式坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.PolynomialCoordinates

noncomputable section

/-! 有限自由商的坐标图所用的多项式坐标。 -/

universe u v

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A] {k l : ℕ}

/-- 有限自由商的坐标图由矩形矩阵参数化。 -/
def grassmannChartMatrixEquiv : Charts.GrassmannChart A (Fin l → A) k ≃ Matrix (Fin k) (Fin l) A :=
  Charts.grassmannChartCoordinates.trans LinearMap.toMatrix'.toEquiv

/-- 从多项式环出发的代数映射分类商坐标图的点。 -/
def grassmannChartPolynomialEquiv :
    (MvPolynomial (Fin k × Fin l) R →ₐ[R] A) ≃ Charts.GrassmannChart A (Fin l → A) k where
  toFun φ := grassmannChartMatrixEquiv.symm (fun i j => φ (MvPolynomial.X (i, j)))
  invFun c := MvPolynomial.aeval (fun ij => grassmannChartMatrixEquiv c ij.1 ij.2)
  left_inv φ := by
    ext ⟨i, j⟩
    rw [MvPolynomial.aeval_X]
    exact congrFun (congrFun (grassmannChartMatrixEquiv.apply_symm_apply _) i) j
  right_inv c := by
    apply grassmannChartMatrixEquiv.injective
    ext i j
    simp

/-- 坐标图中一点的系数就是赋给其相应多项式坐标的值。 -/
theorem grassmannChartPolynomialEquiv_matrix
    (φ : MvPolynomial (Fin k × Fin l) R →ₐ[R] A) (i : Fin k) (j : Fin l) :
    grassmannChartMatrixEquiv (grassmannChartPolynomialEquiv φ) i j = φ (MvPolynomial.X (i, j)) := by
  exact congrFun (congrFun (grassmannChartMatrixEquiv.apply_symm_apply _) i) j

/-- 多项式坐标代数上的商坐标图万有点。 -/
def universalGrassmannChart (R : Type u) [CommRing R] (k l : ℕ) :
    Charts.GrassmannChart (MvPolynomial (Fin k × Fin l) R)
      (Fin l → MvPolynomial (Fin k × Fin l) R) k :=
  grassmannChartPolynomialEquiv (AlgHom.id R _)

theorem universalGrassmannChart_matrix (R : Type u) [CommRing R] (k l : ℕ)
    (i : Fin k) (j : Fin l) :
    grassmannChartMatrixEquiv (universalGrassmannChart R k l) i j = MvPolynomial.X (i, j) :=
  grassmannChartPolynomialEquiv_matrix (AlgHom.id R _) i j

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Grassmann.PolynomialCoordinates
