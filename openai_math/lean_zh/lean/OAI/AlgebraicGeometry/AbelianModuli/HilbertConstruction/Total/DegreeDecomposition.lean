/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TotalComplexUpNatDecomposition.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalCoordinates
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 次数分解 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Total.DegreeDecomposition.TotalComplex

noncomputable section

/-! 第一象限双复形的每个总次数上的坐标。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
    (K : HomologicalComplex₂ C (.up ℕ) (.up ℕ)) [K.HasTotal (.up ℕ)]

/-- 每个总次数对应的对象都是其双次数分量的有限和。 -/
theorem totalUpNat_decomposition (n : ℕ) :
    ∑ i : Fin (n + 1), FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K i (n - i) n ≫
      K.ιTotal (.up ℕ) i (n - i) n (by
        change (i : ℕ) + (n - i) = n
        omega) = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  change q + p = n at h
  rw [Preadditive.comp_sum]
  let j : Fin (n + 1) := ⟨q, by omega⟩
  rw [Finset.sum_eq_single j]
  · have hp : p = n - q := by omega
    simp [j, hp]
  · intro i _ hij
    have hiq : q ≠ (i : ℕ) := by
      intro heq
      apply hij
      apply Fin.ext
      exact heq.symm
    simp [hiq]
  · simp

/-- 到总复形的映射由有限多个双次数坐标确定。 -/
theorem totalUpNat_hom_ext (n : ℕ) {A : C}
    {f g : A ⟶ (K.total (.up ℕ)).X n}
    (h : ∀ i : Fin (n + 1),
      f ≫ FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K i (n - i) n = g ≫ FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K i (n - i) n) : f = g := by
  calc
    f = f ≫ 𝟙 _ := (Category.comp_id f).symm
    _ = f ≫ ∑ i : Fin (n + 1), FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K i (n - i) n ≫
        K.ιTotal (.up ℕ) i (n - i) n (by
          change (i : ℕ) + (n - i) = n
          omega) := by rw [totalUpNat_decomposition]
    _ = g ≫ ∑ i : Fin (n + 1), FirstQuadrantTotalCoordinates.TotalComplex.πTotalUpNat K i (n - i) n ≫
        K.ιTotal (.up ℕ) i (n - i) n (by
          change (i : ℕ) + (n - i) = n
          omega) := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, ← Category.assoc, h i]
    _ = g := by rw [totalUpNat_decomposition, Category.comp_id]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Total.DegreeDecomposition.TotalComplex
