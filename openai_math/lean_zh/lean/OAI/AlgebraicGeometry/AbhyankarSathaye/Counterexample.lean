import OAI.AlgebraicGeometry.AbhyankarSathaye.FiberFormulas
import OAI.AlgebraicGeometry.AbhyankarSathaye.LinearPresentation
import OAI.AlgebraicGeometry.AbhyankarSathaye.Stabilization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 由非坐标多项式定义的多项式超曲面

显式给出的多项式 `F` 的零纤维同构于仿射三维空间，
但它在取值为 `-1` 的纤维上有临界点，因此不可能是
多项式坐标。添加任意多个不在该多项式中出现的变量后，
这两个结论仍然成立。
-/

namespace AbhyankarSathaye

/-- 只要环境空间的维数至少为四，显式构造的超曲面的坐标环就是多项式环，
但定义它的多项式并不是坐标。 -/
theorem counterexample :
    Nonempty ((R ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) ∧
    (∀ index : Fin 4, MvPolynomial.eval criticalPoint (MvPolynomial.pderiv index F) = 0) ∧
    MvPolynomial.eval criticalPoint F = -1 ∧
    (¬ ∃ (equiv : R ≃ₐ[ℂ] R) (index : Fin 4), equiv (MvPolynomial.X index) = F) ∧
    ∀ (dimension : ℕ) (bound : 4 ≤ dimension),
      Nonempty ((MvPolynomial (Fin dimension) ℂ ⧸ Ideal.span {extendedF bound}) ≃ₐ[ℂ]
        MvPolynomial (Fin (dimension - 1)) ℂ) ∧
      ¬ ∃ (equiv : MvPolynomial (Fin dimension) ℂ ≃ₐ[ℂ] MvPolynomial (Fin dimension) ℂ)
        (index : Fin dimension), equiv (MvPolynomial.X index) = extendedF bound :=
  ⟨⟨fiberEquiv⟩, critical_derivatives, eval_F, F_not_coordinate,
    fun _ bound => ⟨⟨extendedFiberEquiv bound⟩, extendedF_not_coordinate bound⟩⟩

/-- 对任意至少为四的维数，均存在这样的多项式，它所定义的超曲面同构于仿射空间，
但它本身不是环境多项式环的坐标。 -/
theorem exists_noncoordinate_polynomial (n : ℕ) (hn : 4 ≤ n) :
    ∃ F : MvPolynomial (Fin n) ℂ,
      Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
        MvPolynomial (Fin (n - 1)) ℂ) ∧
      ¬ ∃ (equiv : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
        (index : Fin n), equiv (MvPolynomial.X index) = F :=
  ⟨extendedF hn, counterexample.2.2.2.2 n hn⟩

end AbhyankarSathaye

end OAI
