import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FieldBaseChangeConstants
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 由函数得到的映射刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsMapRigidity

noncomputable section

/-! 整体函数上的同构迫使取值于仿射概形的映射经由一个截面分解。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X T Y : Scheme.{u}}

theorem affineMap_eq_of_globalFunctions_iso (p : X ⟶ T) [IsIso p.appTop]
    (σ : T ⟶ X) (hσ : σ ≫ p = 𝟙 _) (f : X ⟶ Y) [IsAffine Y] :
    f = p ≫ σ ≫ f := by
  obtain ⟨a, ha, _⟩ := Affine.FactorThroughConstants.affineFactorOfGlobalIso_existsUnique p f
  have hσa : σ ≫ f = a := by rw [← ha, ← Category.assoc, hσ, Category.id_comp]
  exact ha.symm.trans (congrArg (fun b => p ≫ b) hσa.symm)

theorem properField_baseChange_affineMap_eq {K : Type u} [Field K] {P : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [UniversallyClosed p] [IsSeparated p]
    [IsReduced X] [ConnectedSpace X] (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _)
    {a : P ⟶ X} {b : P ⟶ T} {t : T ⟶ Spec (.of K)} (H : IsPullback a b p t)
    (σ : T ⟶ P) (hσ : σ ≫ b = 𝟙 _) (f : P ⟶ Y) [IsAffine Y] :
    f = b ≫ σ ≫ f := by
  have := Proper.FieldBaseChangeConstants.properField_baseChange_globalFunctions_isIso p x hx H
  exact affineMap_eq_of_globalFunctions_iso b σ hσ f

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Global.FunctionsMapRigidity
