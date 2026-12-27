import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.ParameterBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 参数的函子性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.ParameterFunctoriality

noncomputable section

/-! 原始族的各个拉回之间的几何映射严格保持恒等态射与复合。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem singleParameterBaseChangeMap_over {S : Scheme.{u}} {T M : Over S} (f : T ⟶ M) (A : Over S) :
    ParameterBaseChange.singleParameterBaseChangeMap f A ≫ ((Over.pullback M.hom).obj A).hom =
      ((Over.pullback T.hom).obj A).hom ≫ f.left :=
  (ParameterBaseChange.singleParameterBaseChangeMap_isPullback f A).w

theorem singleParameterBaseChangeMap_id {S : Scheme.{u}} (T : Over S) (A : Over S) :
    ParameterBaseChange.singleParameterBaseChangeMap (𝟙 T) A = 𝟙 ((Over.pullback T.hom).obj A).left := by
  symm
  apply Cartesian.BaseChangeMap.cartesianBaseChangeMap_unique
  · simp
  · simp

theorem singleParameterBaseChangeMap_composition {S : Scheme.{u}} {U T M : Over S}
    (f : U ⟶ T) (g : T ⟶ M) (A : Over S) :
    ParameterBaseChange.singleParameterBaseChangeMap (f ≫ g) A = ParameterBaseChange.singleParameterBaseChangeMap f A ≫ ParameterBaseChange.singleParameterBaseChangeMap g A := by
  apply (IsPullback.of_hasPullback A.hom M.hom).hom_ext
  · rw [ParameterBaseChange.singleParameterBaseChangeMap_comp, Category.assoc, ParameterBaseChange.singleParameterBaseChangeMap_comp,
      ParameterBaseChange.singleParameterBaseChangeMap_comp]
  · change ParameterBaseChange.singleParameterBaseChangeMap (f ≫ g) A ≫ ((Over.pullback M.hom).obj A).hom =
      (ParameterBaseChange.singleParameterBaseChangeMap f A ≫ ParameterBaseChange.singleParameterBaseChangeMap g A) ≫ ((Over.pullback M.hom).obj A).hom
    rw [singleParameterBaseChangeMap_over, Category.assoc, singleParameterBaseChangeMap_over,
      ← Category.assoc, singleParameterBaseChangeMap_over, Category.assoc]
    rfl

theorem singleParameterBaseChangeIso_hom_fst {S : Scheme.{u}} {T M : Over S} (f : T ⟶ M) (A : Over S) :
    (ParameterBaseChange.singleParameterBaseChangeIso f A).hom.left ≫ pullback.fst ((Over.pullback M.hom).obj A).hom f.left =
      ParameterBaseChange.singleParameterBaseChangeMap f A :=
  (ParameterBaseChange.singleParameterBaseChangeMap_isPullback f A).isoPullback_hom_fst

theorem singleParameterBaseChangeIso_inv_comp {S : Scheme.{u}} {T M : Over S} (f : T ⟶ M) (A : Over S) :
    (ParameterBaseChange.singleParameterBaseChangeIso f A).inv.left ≫ ParameterBaseChange.singleParameterBaseChangeMap f A =
      pullback.fst ((Over.pullback M.hom).obj A).hom f.left :=
  (ParameterBaseChange.singleParameterBaseChangeMap_isPullback f A).isoPullback_inv_fst

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Single.ParameterFunctoriality
