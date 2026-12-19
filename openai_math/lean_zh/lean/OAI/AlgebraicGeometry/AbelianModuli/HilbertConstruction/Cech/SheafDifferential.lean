/-
源自 AINTLIB，路径如下
  projects/ModularCurves/ModularCurves/ForMathlib/SheafCechSheafDifferential.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已作修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.SheafCofaces
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 层的微分 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.SheafDifferential.IntrinsicCech

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace Opposite
universe u
variable {X : TopCat.{u}}
variable (F : TopCat.Sheaf AddCommGrpCat.{u} X)
variable {ι : Type u} (U : ι → Opens X) (n : ℕ)

/-- 层范畴中的 Čech 消解的微分。 -/
noncomputable def cechDifferential :
    IntrinsicCech.SheafTerms.cechTerm F U n ⟶ IntrinsicCech.SheafTerms.cechTerm F U (n + 1) :=
  ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • SheafCofaces.IntrinsicCech.cechCoface F U n k

theorem sheaf_sum_apply_finset {A B : TopCat.Sheaf AddCommGrpCat.{u} X}
    {κ : Type*} (s : Finset κ) (f : κ → (A ⟶ B)) (V : (Opens X)ᵒᵖ)
    (x : A.obj.obj V) :
    (∑ i ∈ s, f i).hom.app V x = ∑ i ∈ s, (f i).hom.app V x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).hom.app V x + (∑ i ∈ s, f i).hom.app V x = _
      rw [ih]

theorem sheaf_sum_apply {A B : TopCat.Sheaf AddCommGrpCat.{u} X}
    {κ : Type*} [Fintype κ] (f : κ → (A ⟶ B)) (V : (Opens X)ᵒᵖ)
    (x : A.obj.obj V) :
    (∑ i, f i).hom.app V x = ∑ i, (f i).hom.app V x :=
  sheaf_sum_apply_finset Finset.univ f V x

/-- 在具体的截面等价下，层范畴中的 Čech 微分是对删去元组中的一项所得的
各限制映射取交错和。 -/
theorem cechDifferential_apply (V : Opens X)
    (x : (IntrinsicCech.SheafTerms.cechTerm F U n).obj.obj (op V)) (i : Fin (n + 2) → ι) :
    IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V
        ((cechDifferential F U n).hom.app (op V) x) i =
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
        F.obj.map (homOfLE (inf_le_inf_left V
          (leOfHom (((FormalCoproduct.mk _ U).mapPower
            (SimplexCategory.δ k).toOrderHom.toFun).φ i)))).op
          (IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U n V x
            (i ∘ (SimplexCategory.δ k).toOrderHom.toFun)) := by
  rw [cechDifferential]
  calc
    _ = IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V
        (∑ k : Fin (n + 2),
          ((-1 : ℤ) ^ (k : ℕ) • SheafCofaces.IntrinsicCech.cechCoface F U n k).hom.app (op V) x) i :=
      congrArg (fun y => IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V y i)
        (sheaf_sum_apply _ (op V) x)
    _ = (∑ k : Fin (n + 2),
        IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V
          (((-1 : ℤ) ^ (k : ℕ) • SheafCofaces.IntrinsicCech.cechCoface F U n k).hom.app (op V) x)) i := by
      rw [map_sum]
    _ = ∑ k : Fin (n + 2),
        IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V
          (((-1 : ℤ) ^ (k : ℕ) • SheafCofaces.IntrinsicCech.cechCoface F U n k).hom.app (op V) x) i :=
      Finset.sum_apply i Finset.univ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      change IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U (n + 1) V
          ((-1 : ℤ) ^ (k : ℕ) • ((SheafCofaces.IntrinsicCech.cechCoface F U n k).hom.app (op V) x)) i = _
      rw [map_zsmul, Pi.smul_apply, SheafCofaces.IntrinsicCech.cechCoface_apply]
      exact congrArg (fun y => (-1 : ℤ) ^ (k : ℕ) • y)
        (ConcreteCategory.congr_hom
          (congrArg F.obj.map (Subsingleton.elim _ _))
          (IntrinsicCech.SheafSectionCoordinates.cechTermSectionsAddEquiv F U n V x
            (i ∘ (SimplexCategory.δ k).toOrderHom.toFun)))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.SheafDifferential.IntrinsicCech
