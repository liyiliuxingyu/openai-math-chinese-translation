import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.ElementCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 循环的坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.CycleCoordinates

noncomputable section

/-! 实际总复形的有限多个双次数坐标所满足的循环方程。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe u

variable (K : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ))
    [K.HasTotal (.up ℕ)]

/-- 总复形中循环的首行坐标是行循环。 -/
theorem total_cycle_zero_row (n : ℕ) (x : (K.total (.up ℕ)).X n)
    (hx : (K.total (.up ℕ)).d n (n + 1) x = 0) :
    (K.X 0).d n (n + 1) (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K 0 n n x) = 0 := by
  have h := congrArg (fun f => f x) (BoundaryCoordinates.total_d_π_zero K n)
  simpa only [ConcreteCategory.comp_apply, hx, map_zero] using h.symm

/-- 总复形中循环的内部坐标满足带符号的相邻坐标方程。 -/
theorem total_cycle_interior (q p : ℕ)
    (x : (K.total (.up ℕ)).X (q + p + 1))
    (hx : (K.total (.up ℕ)).d (q + p + 1) (q + p + 1 + 1) x = 0) :
    (K.d q (q + 1)).f (p + 1) (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1) x) +
      ((-1 : ℤˣ) ^ (q + 1)) •
        (K.X (q + 1)).d p (p + 1) (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K (q + 1) p (q + p + 1) x) = 0 := by
  have h := congrArg (fun f => f x) (BoundaryCoordinates.total_d_π_interior K q p)
  simpa [ConcreteCategory.comp_apply, hx, Units.smul_def] using h.symm

/-- 一旦前一个坐标为零，总复形中循环的下一个坐标本身
就是行循环。这是选取行原像之前用到的归纳步骤。 -/
theorem total_cycle_row_of_previous_zero (q p : ℕ)
    (x : (K.total (.up ℕ)).X (q + p + 1))
    (hx : (K.total (.up ℕ)).d (q + p + 1) (q + p + 1 + 1) x = 0)
    (hprev : FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1) x = 0) :
    (K.X (q + 1)).d p (p + 1) (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K (q + 1) p (q + p + 1) x) = 0 := by
  have h := total_cycle_interior K q p x hx
  rw [hprev, map_zero, zero_add] at h
  exact (smul_eq_zero_iff_eq _).mp h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.CycleCoordinates
