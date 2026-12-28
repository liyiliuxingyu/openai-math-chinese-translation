/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TotalComplexUpNatVerticalEdge.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.HorizontalEdge
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 竖直边缘映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.VerticalEdge

/-!
# 到第一象限双复形的总复形的竖直边缘映射

对交换两个方向所得的双复形应用水平方向的构造，
再沿 mathlib 中总复形的对称同构转移，得到竖直边缘映射。
-/

open _root_.CategoryTheory _root_.CategoryTheory.Preadditive

universe v u

open _root_.HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (K : HomologicalComplex₂ C (.up ℕ) (.up ℕ))
variable [K.HasTotal (.up ℕ)]

/-- 从增广的第零行到总复形的竖直边缘映射。 -/
noncomputable def totalUpNatVerticalEdge
    (B : CochainComplex C ℕ) (e : ∀ p, B.X p ⟶ (K.X 0).X p)
    (he : ∀ p p', (ComplexShape.up ℕ).Rel p p' →
      e p ≫ (K.X 0).d p p' = B.d p p' ≫ e p')
    (w : ∀ p, e p ≫ (K.d 0 1).f p = 0) :
    B ⟶ K.total (.up ℕ) :=
  HorizontalEdge.totalUpNatHorizontalEdge K.flip B e he w ≫ (K.totalFlipIso (.up ℕ)).hom

@[simp]
theorem totalUpNatVerticalEdge_f
    (B : CochainComplex C ℕ) (e : ∀ p, B.X p ⟶ (K.X 0).X p)
    (he : ∀ p p', (ComplexShape.up ℕ).Rel p p' →
      e p ≫ (K.X 0).d p p' = B.d p p' ≫ e p')
    (w : ∀ p, e p ≫ (K.d 0 1).f p = 0) (p : ℕ) :
    (totalUpNatVerticalEdge K B e he w).f p =
      e p ≫ K.ιTotal (.up ℕ) 0 p p (by
        change 0 + p = p
        exact zero_add p) := by
  dsimp only [totalUpNatVerticalEdge, HomologicalComplex.comp_f]
  let j : (K.X 0).X p ⟶ (K.flip.total (.up ℕ)).X p :=
    K.flip.ιTotal (.up ℕ) p 0 p rfl
  let t : (K.flip.total (.up ℕ)).X p ⟶ (K.total (.up ℕ)).X p :=
    (K.totalFlipIso (.up ℕ)).hom.f p
  change (e p ≫ j) ≫ t = _
  rw [Category.assoc]
  have hj : j ≫ t = K.ιTotal (.up ℕ) 0 p p (by
      change 0 + p = p
      exact zero_add p) := by
    have hraw := K.ιTotal_totalFlipIso_f_hom (.up ℕ) 0 p p (by
      change p + 0 = p
      exact Nat.add_zero p)
    have hs : ComplexShape.σ (.up ℕ) (.up ℕ) (.up ℕ) 0 p = 1 := by
      simp
    rw [hs, one_smul] at hraw
    exact hraw
  rw [hj]

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.VerticalEdge
