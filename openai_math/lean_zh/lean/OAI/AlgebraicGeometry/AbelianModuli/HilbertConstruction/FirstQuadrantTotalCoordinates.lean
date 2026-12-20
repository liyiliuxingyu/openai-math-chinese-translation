/-
源自 AINTLIB 中的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TotalComplexUpNatLowDegrees.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalSigns
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 第一象限全复形的坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalCoordinates.TotalComplex

/-!
# 第一象限全复形的低次项

给出 mathlib 中以 `ℕ × ℕ` 为指标的上链双复形的全复形的分量投影、
总次数为零和一时的分解，以及带符号的微分公式。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Preadditive

universe v u

open _root_.HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ C (.up ℕ) (.up ℕ))
variable [K.HasTotal (.up ℕ)]

/-- 从给定总次数的项到某一双次数分量的投影。若该双次数
的总次数与指定值不同，则投影为零。 -/
noncomputable def πTotalUpNat (q p n : ℕ) :
    (K.total (.up ℕ)).X n ⟶ (K.X q).X p :=
  K.totalDesc (c₁₂ := .up ℕ) fun q' p' _ ↦
    if hq : q' = q then
      if hp : p' = p then (K.XXIsoOfEq _ _ _ hq hp).hom else 0
    else 0

@[reassoc (attr := simp)]
theorem ιTotal_πTotalUpNat (q' p' n : ℕ) (h : q' + p' = n) (q p : ℕ) :
    K.ιTotal (.up ℕ) q' p' n h ≫ πTotalUpNat K q p n =
      if hq : q' = q then
        if hp : p' = p then (K.XXIsoOfEq _ _ _ hq hp).hom else 0
      else 0 := by
  simp [πTotalUpNat]

@[simp]
theorem ιTotal_πTotalUpNat_self (q p : ℕ) :
    K.ιTotal (.up ℕ) q p (q + p) rfl ≫ πTotalUpNat K q p (q + p) = 𝟙 _ := by
  simp [πTotalUpNat]

/-- 总次数为零的项只含双次数为 `(0,0)` 的分量。 -/
theorem totalUpNat_zero_decomposition :
    πTotalUpNat K 0 0 0 ≫ K.ιTotal (.up ℕ) 0 0 0 rfl = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  change q + p = 0 at h
  have hq : q = 0 := by omega
  have hp : p = 0 := by omega
  subst q p
  simp

/-- 总次数为一的项是双次数为 `(0,1)` 和 `(1,0)` 的两个分量之和。 -/
theorem totalUpNat_one_decomposition :
    πTotalUpNat K 0 1 1 ≫ K.ιTotal (.up ℕ) 0 1 1 rfl +
      πTotalUpNat K 1 0 1 ≫ K.ιTotal (.up ℕ) 1 0 1 rfl = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  change q + p = 1 at h
  rcases show (q = 0 ∧ p = 1) ∨ (q = 1 ∧ p = 0) by omega with h | h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · obtain ⟨rfl, rfl⟩ := h
    simp

/-- 在给定双次数的分量上，全微分等于解消的微分
与带符号的 Čech 微分之和。 -/
@[reassoc]
theorem ιTotal_d_upNat (q p : ℕ) :
    K.ιTotal (.up ℕ) q p (q + p) rfl ≫
        (K.total (.up ℕ)).d (q + p) (q + p + 1) =
      (K.d q (q + 1)).f p ≫
          K.ιTotal (.up ℕ) (q + 1) p (q + p + 1)
            (by change q + 1 + p = q + p + 1; omega) +
        ((-1 : ℤˣ) ^ q) • ((K.X q).d p (p + 1) ≫
          K.ιTotal (.up ℕ) q (p + 1) (q + p + 1)
            (by change q + (p + 1) = q + p + 1; omega)) := by
  change _ ≫ (K.D₁ (.up ℕ) (q + p) (q + p + 1) +
      K.D₂ (.up ℕ) (q + p) (q + p + 1)) = _
  calc
    _ = (K.ιTotal (.up ℕ) q p (q + p) rfl ≫
          K.D₁ (.up ℕ) (q + p) (q + p + 1)) +
        (K.ιTotal (.up ℕ) q p (q + p) rfl ≫
          K.D₂ (.up ℕ) (q + p) (q + p + 1)) :=
      Preadditive.comp_add _ _ _ _ _ _
    _ = _ := by
      congr 1
      · calc
          _ = K.d₁ (.up ℕ) q p (q + p + 1) :=
            K.ι_D₁ (.up ℕ) (q + p) (q + p + 1) q p rfl
          _ = _ := by
            rw [K.d₁_eq (.up ℕ)
              (show (ComplexShape.up ℕ).Rel q (q + 1) by rfl) p (q + p + 1)
              (by change q + 1 + p = q + p + 1; omega)]
            simp
      · calc
          _ = K.d₂ (.up ℕ) q p (q + p + 1) :=
            K.ι_D₂ (.up ℕ) (q + p) (q + p + 1) q p rfl
          _ = _ := by
            rw [K.d₂_eq (.up ℕ) q
              (show (ComplexShape.up ℕ).Rel p (p + 1) by rfl) (q + p + 1)
              (by change q + (p + 1) = q + p + 1; omega)]
            simp

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FirstQuadrantTotalCoordinates.TotalComplex
