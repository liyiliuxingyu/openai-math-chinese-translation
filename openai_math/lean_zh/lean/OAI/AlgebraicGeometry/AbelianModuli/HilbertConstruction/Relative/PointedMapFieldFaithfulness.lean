import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.PointedMapRepresentation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CompositePointedFieldFaithfulness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.MorphismEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 保基点映射在域值点上的忠实性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.PointedMapFieldFaithfulness

noncomputable section

/-! 在结构映射经由某个域的谱分解的连通检验概形上，有界相对保基点映射由一个域值点决定。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

theorem relativeBoundedPointedMapParameter_field_faithful
    {S : Scheme.{u}} [IsNoetherian S] {K F : Type u} [Field K] [Field F] {g h n : ℕ}
    (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S)
    (j : A.scheme ⊗ B.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver S n)
    [IsClosedImmersion j.left] (P : Polynomial ℚ)
    (k : Spec (.of K) ⟶ S) (T : Over (Spec (.of K))) [PreconnectedSpace T.left]
    (s : Spec (.of F) ⟶ T.left)
    (a b : Over.mk (T.hom ≫ k) ⟶ Bounded.PointedMapParameters.boundedPointedMapParameter j P)
    (hab : s ≫ a.left = s ≫ b.left) : a = b := by
  let V : Over S := Over.mk (T.hom ≫ k)
  let W : Over S := Over.mk (s ≫ V.hom)
  let c : W ⟶ V := Over.homMk s rfl
  have hc : c ≫ a = c ≫ b := Over.OverMorphism.ext hab
  let e := Bounded.PointedMapParameters.boundedPointedMapParameterPointEquiv j P V
  let f := (e a).val.val
  let q := (e b).val.val
  have hf : η[(A.pullback V.hom).scheme] ≫ f = η[(B.pullback V.hom).scheme] := (e a).property
  have hq : η[(A.pullback V.hom).scheme] ≫ q = η[(B.pullback V.hom).scheme] := (e b).property
  have he := (Bounded.PointedMapRepresentation.boundedPointedMapPoint_natural j P c a).symm.trans
    ((congrArg (Bounded.PointedMapParameters.boundedPointedMapParameterPointEquiv j P W) hc).trans
      (Bounded.PointedMapRepresentation.boundedPointedMapPoint_natural j P c b))
  have hgeom : Geometric.MorphismBaseChange.geometricFamilyMorphismBaseChange c f = Geometric.MorphismBaseChange.geometricFamilyMorphismBaseChange c q :=
    congrArg (fun D : Bounded.PointedMapParameters.BoundedFamilyPointedMap j P W => D.val.val) he
  have hp : (Over.pullback s).map f = (Over.pullback s).map q :=
    (Geometric.MorphismEquality.geometricFamilyMorphismBaseChange_eq_iff c f q).mp hgeom
  apply e.injective
  apply Subtype.ext
  apply Subtype.ext
  exact @Abelian.Schemes.AbelianScheme.compositePullback_pointedMaps_eq_of_field_fiber S T.left K F _ _ g h
    A B k T.hom inferInstance s f q hf hq hp

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.PointedMapFieldFaithfulness
