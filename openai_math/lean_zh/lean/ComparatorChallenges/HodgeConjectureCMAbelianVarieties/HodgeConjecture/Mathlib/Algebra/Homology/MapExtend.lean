/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Additive

namespace OAI.Algebra.Homology.MapExtend

open _root_.HomologicalComplex

/-!
# 施加加性函子与延拓复形可交换

比较映射在保留的次数上是恒等映射，在新插入的次数上则是零对象间的
典范同构。特别地，这确定了在施加层函子之前或之后
按 `n ↦ -n` 对链复形重新分次时采用的规范化方式。
-/

noncomputable section

open _root_.CategoryTheory Limits

namespace HomologicalComplex
open _root_.HomologicalComplex

section Single

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}

/-- 延拓集中在某一次的复形，关于置于该次的对象是自然的。 -/
@[reassoc]
lemma extendSingleIso_hom_naturality
    [DecidableEq I] [DecidableEq J] (e : c.Embedding c') {A B : C} (f : A ⟶ B)
    (i : I) (j : J) (h : e.f i = j) :
    extendMap ((single C c i).map f) e ≫ (extendSingleIso e B i j h).hom =
      (extendSingleIso e A i j h).hom ≫ (single C c' j).map f := by
  apply hom_ext
  intro k
  by_cases hk : k = j
  · subst k
    simp only [comp_f, extendMap_f _ e h, extendSingleIso_hom_f, single_map_f_self]
    simp
  · exact (isZero_single_obj_X c' j B k hk).eq_of_tgt _ _

end Single

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
  (K : HomologicalComplex C c) (e : c.Embedding c')

/-- 逐次比较。在保留的次数上取恒等映射，在插入的次数上取
零对象间的典范比较映射。 -/
def mapExtendCanonicalXIso (a : Option I) :
    F.obj (extend.X K a) ≅ extend.X ((F.mapHomologicalComplex c).obj K) a :=
  match a with
  | some _ => Iso.refl _
  | none => (F.map_isZero (Limits.isZero_zero C)).isoZero

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma mapExtendCanonicalXIso_hom_d (a b : Option I) :
    (mapExtendCanonicalXIso F K a).hom ≫ extend.d ((F.mapHomologicalComplex c).obj K) a b =
      F.map (extend.d K a b) ≫ (mapExtendCanonicalXIso F K b).hom := by
  cases a <;> cases b <;>
    simp [mapExtendCanonicalXIso, extend.d, Functor.mapHomologicalComplex_obj_d]

/-- 施加函子与延拓这两种操作之间的典范链复形比较映射。 -/
def mapExtendCanonicalIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun j => mapExtendCanonicalXIso F K (e.r j))
    (fun j k _ => mapExtendCanonicalXIso_hom_d F K (e.r j) (e.r k))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 在原复形已有的次数上，经由延拓的典范等同，比较映射就是
恒等映射。这里也计入所有分次的搬移。 -/
lemma mapExtendCanonicalIso_hom_f {i : I} {j : J} (h : e.f i = j) :
    (mapExtendCanonicalIso F K e).hom.f j =
      F.map (K.extendXIso e h).hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  change (mapExtendCanonicalXIso F K (e.r j)).hom =
    F.map (extend.XIso K (e.r_eq_some h)).hom ≫
      (extend.XIso ((F.mapHomologicalComplex c).obj K) (e.r_eq_some h)).inv
  have H (a : Option I) (ha : a = some i) :
      (mapExtendCanonicalXIso F K a).hom = F.map (extend.XIso K ha).hom ≫
        (extend.XIso ((F.mapHomologicalComplex c).obj K) ha).inv := by
    subst a
    simp [mapExtendCanonicalXIso, extend.XIso]
    rfl
  exact H _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 逐次比较映射关于链映射的自然性。 -/
lemma mapExtendCanonicalXIso_hom_mapX {L : HomologicalComplex C c} (f : K ⟶ L) (a : Option I) :
    F.map (extend.mapX f a) ≫ (mapExtendCanonicalXIso F L a).hom =
      (mapExtendCanonicalXIso F K a).hom ≫ extend.mapX ((F.mapHomologicalComplex c).map f) a := by
  cases a <;> simp [mapExtendCanonicalXIso, extend.mapX]

/-- 在典范规范化下，施加函子和延拓这两种操作在链映射上可交换。 -/
@[reassoc]
lemma mapExtendCanonicalIso_naturality {L : HomologicalComplex C c} (f : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap f e) ≫ (mapExtendCanonicalIso F L e).hom =
      (mapExtendCanonicalIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map f) e := by
  ext j
  exact mapExtendCanonicalXIso_hom_mapX F K f (e.r j)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 与加性系数函子之间的自然变换相容。 -/
@[reassoc]
lemma mapExtendCanonicalIso_natTrans {G : C ⥤ D} [G.Additive] (a : F ⟶ G) :
    (a.mapHomologicalComplex c').app (K.extend e) ≫ (mapExtendCanonicalIso G K e).hom =
      (mapExtendCanonicalIso F K e).hom ≫ extendMap ((a.mapHomologicalComplex c).app K) e := by
  ext j
  change a.app (extend.X K (e.r j)) ≫ (mapExtendCanonicalXIso G K (e.r j)).hom =
    (mapExtendCanonicalXIso F K (e.r j)).hom ≫
      extend.mapX ((a.mapHomologicalComplex c).app K) (e.r j)
  cases hr : e.r j with
  | none => exact (F.map_isZero (Limits.isZero_zero C)).eq_of_src _ _
  | some n => simp [mapExtendCanonicalXIso, extend.X, extend.mapX]

/-- 恒等系数函子所对应的比较映射是恒等映射。 -/
@[simp]
lemma mapExtendCanonicalIso_id : (mapExtendCanonicalIso (𝟭 C) K e).hom = 𝟙 (K.extend e) := by
  ext j
  change (mapExtendCanonicalXIso (𝟭 C) K (e.r j)).hom = 𝟙 (extend.X K (e.r j))
  cases hr : e.r j with
  | none => exact (Limits.isZero_zero C).eq_of_src _ _
  | some n => rfl

end HomologicalComplex

end

end OAI.Algebra.Homology.MapExtend
