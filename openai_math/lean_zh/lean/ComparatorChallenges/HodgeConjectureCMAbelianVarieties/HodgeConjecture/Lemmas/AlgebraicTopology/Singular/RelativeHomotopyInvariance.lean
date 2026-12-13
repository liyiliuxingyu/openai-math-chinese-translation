/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

namespace OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance

open _root_.CategoryTheory
open _root_.CategoryTheory.SimplicialObject
open _root_.CategoryTheory.SimplicialObject.Homotopy
open _root_.TopCat
open _root_.TopCat.Homotopy
open _root_.TopPair
open _root_.TopPair.Homotopy

/-!
# 相对奇异同调的同伦不变性

`Singular.Cohomology` 中的相对奇异链复形是
子空间上的奇异链的包含映射的余核。本文件证明，对于拓扑
空间对映射之间的同伦，通常的奇异棱柱算子可下降到该余核。因此，
同伦的空间对映射在相对奇异同调上诱导相同的映射。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology
open _root_.OAI.AlgebraicTopology.Singular MonoidalCategory
open scoped Simplicial

universe u v w

namespace TopCat
open _root_.TopCat
namespace Homotopy
open _root_.TopCat
open _root_.TopCat.Homotopy

variable {X X' Y Y' : TopCat.{u}}
variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- 拓扑同伦所对应的单纯棱柱关于同伦的
交换方块具有自然性。 -/
lemma toSimplicialObjectHomotopy_h_naturality
    (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g')
    (a : X' ⟶ X) (b : Y' ⟶ Y)
    (hw : a ▷ I ≫ H.h = H'.h ≫ b) {n : ℕ} (i : Fin (n + 1)) :
    (H.toSSet.toSimplicialObjectHomotopy.precomp (TopCat.toSSet.map a)).h i =
      (H'.toSSet.toSimplicialObjectHomotopy.postcomp (TopCat.toSSet.map b)).h i := by
  ext x
  simp only [CategoryTheory.SimplicialObject.Homotopy.precomp_h,
    CategoryTheory.SimplicialObject.Homotopy.postcomp_h]
  dsimp [SSet.Homotopy.toSimplicialObjectHomotopy, TopCat.Homotopy.toSSet]
  have hmap :
      (SSet.yonedaEquiv.symm x ≫ TopCat.toSSet.map a) ▷ Δ[1] ≫
          (TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI) ≫
            Functor.LaxMonoidal.μ TopCat.toSSet X I ≫ TopCat.toSSet.map H.h =
        SSet.yonedaEquiv.symm x ▷ Δ[1] ≫
          (TopCat.toSSet.obj X' ◁ SSet.stdSimplex.toSSetObjI) ≫
            Functor.LaxMonoidal.μ TopCat.toSSet X' I ≫
              TopCat.toSSet.map H'.h ≫ TopCat.toSSet.map b := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← MonoidalCategory.whisker_exchange_assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, hw]
  exact ConcreteCategory.congr_hom (congr_app hmap _) _

end Homotopy
end TopCat

namespace CategoryTheory
open _root_.CategoryTheory
namespace SimplicialObject
open _root_.CategoryTheory
open _root_.CategoryTheory.SimplicialObject
namespace Homotopy
open _root_.CategoryTheory
open _root_.CategoryTheory.SimplicialObject
open _root_.CategoryTheory.SimplicialObject.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X X' Y Y' : SimplicialObject C}
variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- 由单纯同伦得到的链同伦逐分量具有自然性。 -/
lemma chainHomotopy_hom_naturality
    (H : Homotopy f g) (H' : Homotopy f' g')
    (a : X' ⟶ X) (b : Y' ⟶ Y)
    (hw : ∀ {n : ℕ} (i : Fin (n + 1)),
      a.app _ ≫ H.h i = H'.h i ≫ b.app _)
    (i j : ℕ) :
    ((alternatingFaceMapComplex C).map a).f i ≫ H.toChainHomotopy.hom i j =
      H'.toChainHomotopy.hom i j ≫
        ((alternatingFaceMapComplex C).map b).f j := by
  dsimp [toChainHomotopy, ToChainHomotopy.hom]
  split_ifs with hij
  · subst j
    simp only [eqToHom_refl, Category.comp_id]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp,
      Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 2
    funext k
    rw [hw k]
  · simp

end Homotopy
end SimplicialObject
end CategoryTheory

namespace TopCat
open _root_.TopCat
namespace Homotopy
open _root_.TopCat
open _root_.TopCat.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts C]
variable {X X' Y Y' : TopCat.{w}}
variable {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- 通常的奇异链同伦关于拓扑同伦的交换方块
具有自然性。 -/
lemma singularChainHomotopy_hom_naturality
    (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g')
    (a : X' ⟶ X) (b : Y' ⟶ Y)
    (hw : a ▷ I ≫ H.h = H'.h ≫ b) (R : C) (i j : ℕ) :
    (((singularChainComplexFunctor C).obj R).map a).f i ≫
        (H.singularChainComplexFunctorObjMap R).hom i j =
      (H'.singularChainComplexFunctorObjMap R).hom i j ≫
        (((singularChainComplexFunctor C).obj R).map b).f j := by
  apply _root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.CategoryTheory.SimplicialObject.Homotopy.chainHomotopy_hom_naturality
  intro n k
  change (sigmaConst.obj R).map ((TopCat.toSSet.map a).app _) ≫
      (sigmaConst.obj R).map (H.toSSet.toSimplicialObjectHomotopy.h k) =
    (sigmaConst.obj R).map (H'.toSSet.toSimplicialObjectHomotopy.h k) ≫
      (sigmaConst.obj R).map ((TopCat.toSSet.map b).app _)
  simpa only [CategoryTheory.SimplicialObject.Homotopy.precomp_h,
      CategoryTheory.SimplicialObject.Homotopy.postcomp_h, Functor.map_comp] using
    congrArg (fun z ↦ (sigmaConst.obj R).map z)
      (toSimplicialObjectHomotopy_h_naturality H H' a b hw k)

end Homotopy
end TopCat

namespace TopPair
open _root_.TopPair
namespace Homotopy
open _root_.TopPair
open _root_.TopPair.Homotopy

variable {R : Type u} [CommRing R]
variable {X Y : TopPair.{u}} {f g : X ⟶ Y}

/-- 相对链投影在每个次数上的分量都是余核。 -/
noncomputable def relativeChainProjectionComponentIsCokernel (X : TopPair.{u}) (i : ℕ) :
    IsColimit (CokernelCofork.ofπ
      (f := ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom.f i)
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i) (by
      have h := congrArg (fun q ↦ q.f i)
        (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.subspaceChainMap_relativeChainProjection R X)
      change ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom.f i ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i = 0 at h
      exact h)) :=
  CokernelCofork.mapIsColimit _
    (cokernelIsCokernel ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).obj X).hom)
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) i)

/-- 通常的奇异棱柱算子下降到相对链后的一个分量。 -/
noncomputable def relativeChainHomotopyComponent (H : TopPair.Homotopy f g) (i j : ℕ) :
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).obj X).X i ⟶
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).obj Y).X j :=
  (relativeChainProjectionComponentIsCokernel (R := R) X i).desc
    (CokernelCofork.ofπ
      ((H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom i j ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f j) (by
        change ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
            (ModuleCat.of R R)).map X.map).f i ≫
          (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom i j) ≫
            (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f j = 0
        rw [_root_.OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance.TopCat.Homotopy.singularChainHomotopy_hom_naturality
            H.fst H.snd X.map Y.map H.w (ModuleCat.of R R) i j,
          Category.assoc]
        have hz :
            ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
              (ModuleCat.of R R)).map Y.map).f j ≫
                (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f j) = 0 :=
          congrArg (fun q ↦ q.f j) (_root_.OAI.AlgebraicTopology.Singular.CohomologyTo.subspaceChainMap_relativeChainProjection R Y)
        rw [hz, comp_zero]))

set_option backward.isDefEq.respectTransparency false in
lemma relativeChainHomotopyComponent_zero (H : TopPair.Homotopy f g)
    (i j : ℕ) (hij : ¬(ComplexShape.down ℕ).Rel j i) :
    relativeChainHomotopyComponent (R := R) H i j = 0 := by
  apply Cofork.IsColimit.hom_ext
    (relativeChainProjectionComponentIsCokernel (R := R) X i)
  rw [relativeChainHomotopyComponent, Cofork.IsColimit.π_desc]
  simp only [CokernelCofork.π_ofπ, comp_zero]
  rw [(H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).zero i j hij,
    zero_comp]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma relativeChainHomotopyComponent_fac (H : TopPair.Homotopy f g)
    (i j : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i ≫
        relativeChainHomotopyComponent (R := R) H i j =
      (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom i j ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f j := by
  exact (Cofork.IsColimit.π_desc
      (relativeChainProjectionComponentIsCokernel (R := R) X i)
      (t := CokernelCofork.ofπ
        ((H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom i j ≫
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f j) _)).trans
    (CokernelCofork.π_ofπ _ _ _)

@[reassoc]
lemma relativeChainProjection_naturality (a : X ⟶ Y) :
    _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X ≫ (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map a =
      ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R R)).map (TopPair.Hom.fst a) ≫ _root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y := by
  exact ((coker.π (C := _root_.OAI.AlgebraicTopology.Singular.Cohomology.ChainCategory R)).naturality
    ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.chainPairFunctor R).map a)).symm

lemma relativeChainHomotopy_dNext_fac (H : TopPair.Homotopy f g) (i : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i ≫
        dNext i (relativeChainHomotopyComponent (R := R) H) =
      dNext i
          (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f i := by
  calc
    _ = dNext i (fun p q ↦
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f p ≫
          relativeChainHomotopyComponent (R := R) H p q) :=
      (dNext_comp_left (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X)
        (relativeChainHomotopyComponent (R := R) H) i).symm
    _ = dNext i (fun p q ↦
        (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom p q ≫
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f q) := by
      congr 1
      funext p q
      exact relativeChainHomotopyComponent_fac H p q
    _ = _ := dNext_comp_right
      (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y) i

lemma relativeChainHomotopy_prevD_fac (H : TopPair.Homotopy f g) (i : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i ≫
        prevD i (relativeChainHomotopyComponent (R := R) H) =
      prevD i
          (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom ≫
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f i := by
  calc
    _ = prevD i (fun p q ↦
        (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f p ≫
          relativeChainHomotopyComponent (R := R) H p q) :=
      (prevD_comp_left (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X)
        (relativeChainHomotopyComponent (R := R) H) i).symm
    _ = prevD i (fun p q ↦
        (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom p q ≫
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f q) := by
      congr 1
      funext p q
      exact relativeChainHomotopyComponent_fac H p q
    _ = _ := prevD_comp_right
      (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom
      (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y) i

set_option backward.isDefEq.respectTransparency false in
/-- 拓扑空间对映射之间的同伦在相对奇异链上诱导
链同伦。 -/
noncomputable def relativeChainHomotopy (H : TopPair.Homotopy f g) :
    _root_.Homotopy ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f)
      ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map g) where
  hom := relativeChainHomotopyComponent (R := R) H
  zero := relativeChainHomotopyComponent_zero H
  comm i := by
    apply Cofork.IsColimit.hom_ext
      (relativeChainProjectionComponentIsCokernel (R := R) X i)
    simp only [CokernelCofork.π_ofπ, Preadditive.comp_add]
    rw [relativeChainHomotopy_dNext_fac H i,
      relativeChainHomotopy_prevD_fac H i]
    have hf := congrArg (fun q ↦ q.f i)
      (relativeChainProjection_naturality (R := R) f)
    have hg := congrArg (fun q ↦ q.f i)
      (relativeChainProjection_naturality (R := R) g)
    change (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map f).f i =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (TopPair.Hom.fst f)).f i ≫
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f i at hf
    change (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R X).f i ≫
        ((_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainFunctor R).map g).f i =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (TopPair.Hom.fst g)).f i ≫
          (_root_.OAI.AlgebraicTopology.Singular.Cohomology.relativeChainProjection R Y).f i at hg
    rw [hf, hg,
      (H.fst.singularChainComplexFunctorObjMap (ModuleCat.of R R)).comm i,
      Preadditive.add_comp, Preadditive.add_comp]

/-- 同伦的拓扑空间对映射在相对奇异同调上诱导相同的映射。 -/
theorem congr_relativeHomologyMap (H : TopPair.Homotopy f g) (n : ℕ) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap R n f = _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap R n g := by
  exact congrArg ModuleCat.Hom.hom
    ((relativeChainHomotopy (R := R) H).homologyMap_eq n)

/-- 同伦的空间对映射将每个相对同调类映到同一个类。 -/
theorem relativeHomologyMap_apply_eq (H : TopPair.Homotopy f g) (n : ℕ)
    (z : _root_.OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology R X n) :
    _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap R n f z = _root_.OAI.AlgebraicTopology.Singular.CohomologyTo.relativeHomologyMap R n g z := by
  rw [congr_relativeHomologyMap H n]

end Homotopy
end TopPair

end

end OAI.AlgebraicTopology.Singular.RelativeHomotopyInvariance
