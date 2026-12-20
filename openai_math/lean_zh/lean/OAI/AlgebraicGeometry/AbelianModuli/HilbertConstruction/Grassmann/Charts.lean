import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Quotient.Charts
import Mathlib.RingTheory.Grassmannian
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 坐标图 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 将商坐标图视为实际的 Grassmann 概形的点，其商为固定秩的有限生成投射模。 -/

universe u v

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] {k : ℕ}

/-- 第一直和项的秩为 `k` 的商坐标图给出 Grassmann 概形的一个点。 -/
def Quotient.Charts.QuotientChart.toGrassmannian (c : Quotient.Charts.QuotientChart R (Fin k → R) V) :
    Module.Grassmannian R ((Fin k → R) × V) k where
  toSubmodule := c.val
  finite_quotient := Module.Finite.equiv c.frame
  projective_quotient := Module.Projective.of_equiv c.frame
  rankAtStalk_eq p := by
    have : Nontrivial R := p.nontrivial
    have he := congrFun (Module.rankAtStalk_eq_of_equiv c.frame.symm) p
    exact he.trans (by simp)

/-- 以第一个坐标直和项给出商的标架的 Grassmann 坐标图。 -/
def Grassmann.Charts.GrassmannChart (R : Type u) [CommRing R] (V : Type v) [AddCommGroup V] [Module R V] (k : ℕ) :=
  {N : Module.Grassmannian R ((Fin k → R) × V) k //
    Function.Bijective (N.toSubmodule.mkQ.comp (LinearMap.inl R (Fin k → R) V))}

/-- 底层的商本身已决定坐标图中的秩条件和投射性条件。 -/
def Grassmann.Charts.grassmannQuotientChartEquiv : Grassmann.Charts.GrassmannChart R V k ≃ Quotient.Charts.QuotientChart R (Fin k → R) V where
  toFun N := ⟨N.val.toSubmodule, N.property⟩
  invFun c := ⟨c.toGrassmannian, c.property⟩
  left_inv N := by
    apply Subtype.ext
    exact Module.Grassmannian.ext rfl
  right_inv c := rfl

/-- 相应的线性映射恰好参数化秩为 `k` 的商的坐标图。 -/
def Grassmann.Charts.grassmannChartCoordinates : Grassmann.Charts.GrassmannChart R V k ≃ (V →ₗ[R] (Fin k → R)) :=
  Grassmann.Charts.grassmannQuotientChartEquiv.trans Quotient.Charts.QuotientChart.coordinateEquiv

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
