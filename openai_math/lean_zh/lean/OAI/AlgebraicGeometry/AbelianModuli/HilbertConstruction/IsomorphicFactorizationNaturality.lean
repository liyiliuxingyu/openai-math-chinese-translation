import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphicFactorizationPoints
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 具有同构投影的分解的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphicFactorizationNaturality

noncomputable section

/-! 点的分类保持测试映射的复合，原来的分解同构条件在任意基变换下保持不变。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} (M : Over S) [IsLocallyNoetherian M.left] {X P Z A : Over M.left}
variable [IsProper X.hom] [Flat X.hom] [IsProper A.hom]
variable (j : Z ⟶ P) [IsClosedImmersion j.left] (i : X ⟶ P) (p : Z ⟶ A)

theorem isomorphicFactorizationPointEquiv_natural {T U : Over S} (f : U ⟶ T)
    (y : T ⟶ FactorizationIsomorphismParameter.factorizationIsomorphismParameter M j i p) :
    (IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p U (f ≫ y)).val =
      f ≫ (IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p T y).val := by
  simp only [IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv_val, Category.assoc]

theorem hasIsomorphicFactorization_precomp {T U : Over S} (c : T ⟶ M)
    (hc : FactorizationPointCondition.HasIsomorphicFactorization j i p c.left) (f : U ⟶ T) :
    FactorizationPointCondition.HasIsomorphicFactorization j i p (f ≫ c).left := by
  let e := IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p T
  let y := e.symm ⟨c, hc⟩
  have hy : (IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p T y).val = c :=
    congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
  have he : (IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p U (f ≫ y)).val = f ≫ c := by
    rw [isomorphicFactorizationPointEquiv_natural, hy]
  have h := (IsomorphicFactorizationPoints.isomorphicFactorizationPointEquiv M j i p U (f ≫ y)).property
  rwa [he] at h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IsomorphicFactorizationNaturality
