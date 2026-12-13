import OAI.AlgebraicGeometry.StableCoordinate.Degree
import OAI.AlgebraicGeometry.StableCoordinate.GeometricInterpretation
import OAI.AlgebraicGeometry.StableCoordinate.Stabilization
import OAI.AlgebraicGeometry.StableCoordinate.StabilizationEmbedding
import OAI.AlgebraicGeometry.StableCoordinate.AllFibers
import OAI.AlgebraicGeometry.StableCoordinate.NonCoordinate
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 稳定后成为坐标的非坐标多项式及其纤维

这个五次多项式添入一个变量后成为坐标，
但在四个变量中并非坐标。每条复纤维都同构于三维仿射空间，
且它到四维仿射空间的嵌入不可拉直。
-/

namespace StableCoordinate

/-- 给定的多项式次数为五，添入一个变量后成为坐标，
但在原四元多项式代数中并非坐标。 -/
theorem polynomial_package : PolynomialPackage :=
  ⟨f_totalDegree, f_isOneStableCoordinate, f_not_coordinate⟩

/-- 每条复纤维都同构于三维仿射空间，且它到
四维仿射空间的嵌入不可拉直。 -/
theorem fiber_package : FiberPackage :=
  fiberPackage_of_noncoordinate f_not_coordinate

/-- 两组主要结论的完整表述，保留全部所需的量词。 -/
theorem principal_package : PrincipalPackage :=
  ⟨polynomial_package, fiber_package⟩

/-- 直接用多项式扩张表述的无附加限制的稳定化结论。 -/
theorem f_is_coordinate_in_polynomial_extension :
    ∃ φ : Polynomial (R 4) ≃ₐ[ℂ] Polynomial (R 4),
      φ (Polynomial.C f) = Polynomial.C (MvPolynomial.X 0) :=
  (isOneStableCoordinate_iff_polynomial f).mp f_isOneStableCoordinate

/-- 这个具体例子否定了 `ℂ` 上以四个原始变量
再添一个独立变量的情形下的稳定坐标命题。 -/
theorem stable_coordinate_conjecture_four_false :
    ¬ (∀ g : R 4, IsOneStableCoordinate g →
      IsCoordinate (by decide : 0 < 4) g) := by
  intro h
  exact f_not_coordinate (h f f_isOneStableCoordinate)

/-- 对此多项式，`ℂ` 上四维情形的 Abhyankar–Sathaye 命题
不成立。仅其零纤维便给出了所需的反例。
适用于所有纤维的更强结论见 `fiber_package`。 -/
theorem abhyankar_sathaye_statement_four_false :
    ¬ (∀ g : R 4,
      Nonempty ((R 4 ⧸ Ideal.span ({g} : Set (R 4))) ≃ₐ[ℂ] R 3) →
      IsCoordinate (by decide : 0 < 4) g) := by
  intro h
  apply f_not_coordinate
  apply h f
  have hI : fiberIdeal 0 = Ideal.span ({f} : Set (R 4)) := by
    unfold fiberIdeal
    rw [MvPolynomial.C_0, sub_zero]
  exact ⟨(Ideal.quotientEquivAlgOfEq ℂ hI.symm).trans (exactFiberEquiv 0)⟩

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

/-- 用 `Spec ℂ` 上的概形表述关于所有纤维的结论，明确给出
超曲面的闭浸入，并证明任何保持基底的环境概形自同构都无法将其
拉直。该结论涉及概形结构，超出了点集层面的陈述。 -/
theorem all_fibers_geometric_conclusion :
    ∀ t : ℂ,
      Nonempty (AffineGeometry.algebraSpec ℂ (FiberRing t) ≅
        Over.mk (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘
          Spec (CommRingCat.of ℂ))) ∧
      IsClosedImmersion (GeometricInterpretation.fiberEmbedding t) ∧
      ¬ GeometricInterpretation.IsSchemeRectifiableFiber t :=
  GeometricInterpretation.fiberPackage_gives_geometric_conclusion fiber_package

end StableCoordinate

end OAI
