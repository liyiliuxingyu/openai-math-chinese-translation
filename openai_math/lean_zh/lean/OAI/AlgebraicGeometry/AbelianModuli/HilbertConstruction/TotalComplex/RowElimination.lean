import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.CycleCoordinates
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 逐行消元 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.RowElimination

noncomputable section

/-! 利用总复形中的实际边界消去一个双次数坐标。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe u

private theorem hom_map_units_smul {A B : AddCommGrpCat.{u}}
    (f : A ⟶ B) (r : ℤˣ) (x : A) : f (r • x) = r • f x := by
  change f.hom ((r : ℤ) • x) = (r : ℤ) • f.hom x
  exact f.hom.map_zsmul _ _

variable (K : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ))
    [K.HasTotal (.up ℕ)]

/-- 集中在一个双次数上的元素的边界具有带预期符号的行分量。 -/
theorem total_boundary_same_row (q p : ℕ) (y : (K.X q).X p) :
    FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1)
      ((K.total (.up ℕ)).d (q + p) (q + p + 1)
        (K.ιTotal (.up ℕ) q p (q + p) rfl y)) =
      ((-1 : ℤˣ) ^ q) • (K.X q).d p (p + 1) y := by
  have h := congrArg (fun f => f y)
    (FirstQuadrantTotalCoordinates.TotalComplex.ιTotal_d_upNat_assoc K q p (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1)))
  simpa [ConcreteCategory.comp_apply, Units.smul_def] using h

/-- 这样的边界在此前任何一行都没有分量。 -/
theorem total_boundary_before_row (q p a b : ℕ) (ha : a < q) (y : (K.X q).X p) :
    FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K a b (q + p + 1)
      ((K.total (.up ℕ)).d (q + p) (q + p + 1)
        (K.ιTotal (.up ℕ) q p (q + p) rfl y)) = 0 := by
  have hq : q ≠ a := by omega
  have hq' : q + 1 ≠ a := by omega
  have h := congrArg (fun f => f y)
    (FirstQuadrantTotalCoordinates.TotalComplex.ιTotal_d_upNat_assoc K q p (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K a b (q + p + 1)))
  simpa [ConcreteCategory.comp_apply, hq, hq'] using h

/-- 由行的正合性，可以通过减去总复形中的边界消去一个行循环坐标，
并保持此前各行的坐标不变。 -/
theorem exists_remove_row_coordinate (q p : ℕ)
    (x : (K.total (.up ℕ)).X (q + p + 1))
    (hrow : (ShortComplex.mk ((K.X q).d p (p + 1))
      ((K.X q).d (p + 1) (p + 2)) ((K.X q).d_comp_d p (p + 1) (p + 2))).Exact)
    (hcycle : (K.X q).d (p + 1) (p + 2)
      (FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1) x) = 0) :
    ∃ z : (K.total (.up ℕ)).X (q + p),
      FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1)
        (x - (K.total (.up ℕ)).d (q + p) (q + p + 1) z) = 0 ∧
      ∀ a b, a < q →
        FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K a b (q + p + 1)
          (x - (K.total (.up ℕ)).d (q + p) (q + p + 1) z) =
            FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K a b (q + p + 1) x := by
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hrow _ hcycle
  let r : ℤˣ := (-1) ^ q
  let z := K.ιTotal (.up ℕ) q p (q + p) rfl (r⁻¹ • y)
  refine ⟨z, ?_, ?_⟩
  · have hz : FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1)
        ((K.total (.up ℕ)).d (q + p) (q + p + 1) z) =
          FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K q (p + 1) (q + p + 1) x := by
      dsimp only [z]
      rw [total_boundary_same_row, hom_map_units_smul]
      change r • (r⁻¹ • (K.X q).d p (p + 1) y) = _
      rw [smul_inv_smul]
      exact hy
    rw [map_sub, hz, sub_self]
  · intro a b ha
    rw [map_sub]
    change _ - FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K a b (q + p + 1)
      ((K.total (.up ℕ)).d (q + p) (q + p + 1)
        (K.ιTotal (.up ℕ) q p (q + p) rfl (r⁻¹ • y))) = _
    rw [total_boundary_before_row K q p a b ha, sub_zero]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.RowElimination
