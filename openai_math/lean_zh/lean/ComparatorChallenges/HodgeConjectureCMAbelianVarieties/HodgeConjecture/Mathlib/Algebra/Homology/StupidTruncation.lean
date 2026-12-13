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
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

namespace OAI.Algebra.Homology.StupidTruncation

open _root_.HomologicalComplex

/-!
# 朴素截断的包含映射

对复形形状间的嵌入，若其像在下一步微分下封闭，则朴素截断
典范地成为子复形。本文件构造它到原复形的包含映射
并证明其自然性，从而补上 Mathlib 的
 `Embedding.StupidTrunc` 中指明缺少的包含映射。
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}

namespace HomologicalComplex
open _root_.HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE]

open scoped Classical in
/-- 朴素截断的包含映射的分量。在嵌入的像内，它是典范同构，
在像外则是零态射。 -/
def stupidTruncInclusionApp (j : J) : (K.stupidTrunc e).X j ⟶ K.X j :=
  if h : ∃ i, e.f i = j then
    (K.stupidTruncXIso e h.choose_spec).hom
  else 0

lemma stupidTruncInclusionApp_eq {i : I} {j : J} (h : e.f i = j) :
    stupidTruncInclusionApp K e j = (K.stupidTruncXIso e h).hom := by
  have hj : ∃ k, e.f k = j := ⟨i, h⟩
  have hchoice : hj.choose = i := e.injective_f (hj.choose_spec.trans h.symm)
  grind [stupidTruncInclusionApp]

set_option backward.isDefEq.respectTransparency false in
lemma stupidTrunc_d_comp_XIso {i j : I} :
    (K.stupidTrunc e).d (e.f i) (e.f j) ≫
        (K.stupidTruncXIso e (i := j) rfl).hom =
      (K.stupidTruncXIso e (i := i) rfl).hom ≫ K.d (e.f i) (e.f j) := by
  simp [stupidTruncXIso, stupidTrunc, extend_d_eq (K.restriction e) e rfl rfl]

/-- 当保留的次数在下一步微分下封闭时，朴素截断的
典范包含映射。 -/
def stupidTruncInclusion : K.stupidTrunc e ⟶ K where
  f j := stupidTruncInclusionApp K e j
  comm' i' j' hij := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := e.mem_next (hi ▸ hij)
      rw [stupidTruncInclusionApp_eq K e hi, stupidTruncInclusionApp_eq K e hj]
      subst i' j'
      exact (stupidTrunc_d_comp_XIso K e).symm
    · exact (K.isZero_stupidTrunc_X e i' (by simpa using hi)).eq_of_src _ _

@[simp] lemma stupidTruncInclusion_f {i : I} {j : J} (h : e.f i = j) :
    (stupidTruncInclusion K e).f j = (K.stupidTruncXIso e h).hom :=
  stupidTruncInclusionApp_eq K e h

/-- 若原复形已经严格支撑在保留的次数上，则朴素截断的包含映射
是同构。 -/
noncomputable instance stupidTruncInclusion_isIso [K.IsStrictlySupported e] :
    IsIso (stupidTruncInclusion K e) := by
  let componentIsIso (j : J) : IsIso ((stupidTruncInclusion K e).f j) := by
    by_cases hj : ∃ i, e.f i = j
    · obtain ⟨i, hi⟩ := hj
      rw [stupidTruncInclusion_f K e hi]
      infer_instance
    · exact IsZero.isIso (K.isZero_stupidTrunc_X e j (by simpa using hj))
        (K.isZero_X_of_isStrictlySupported e j (by simpa using hj)) _
  exact @Hom.isIso_of_components J C _ _ c' _ _
    (stupidTruncInclusion K e) componentIsIso

variable {K} {L : HomologicalComplex C c'}

lemma stupidTruncMap_comp_stupidTruncInclusion (f : K ⟶ L) :
    stupidTruncMap f e ≫ stupidTruncInclusion L e =
      stupidTruncInclusion K e ≫ f := by
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      stupidTruncInclusion_f L e hi, stupidTruncInclusion_f K e hi,
      stupidTruncMap_stupidTruncXIso_hom f e hi]
  · exact (K.isZero_stupidTrunc_X e j (by simpa using hj)).eq_of_src _ _

end HomologicalComplex

end

end OAI.Algebra.Homology.StupidTruncation
