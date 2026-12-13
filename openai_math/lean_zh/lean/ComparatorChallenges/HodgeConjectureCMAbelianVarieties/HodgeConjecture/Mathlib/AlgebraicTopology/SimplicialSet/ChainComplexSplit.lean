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
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic

namespace OAI.AlgebraicTopology.SimplicialSet.ChainComplexSplit

open _root_.AlgebraicTopology
open _root_.SSet

/-!
# 单纯链的分裂单态射

单纯 `n`-链是以 `n`-单纯形为指标的系数对象各副本的余积，
故在 `n`-单纯形上为单射的单纯集映射会在 `n`-链上诱导一个*分裂*
单态射，其收缩映射把像外的直和项映到零。对任意系数环，
 `Module.Dual` 保持这种分裂性，而一般不保持单态性。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite

open scoped Simplicial

universe w v u

namespace SSet
open _root_.SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
variable {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) (n : ℕ)

/-- 单纯 `n`-链上的映射。它把 `f` 的像内各单纯形对应的直和项映到
选定原像对应的直和项，把其余直和项映到零。当 `f` 在 `n`-单纯形上为单射时，
它是 `chainComplexMap f R` 的收缩映射，见 `SSet.isSplitMono_chainComplexMap_f`。 -/
def chainComplexMapRetraction :
    (Y.chainComplex R).X n ⟶ (X.chainComplex R).X n :=
  Cofan.IsColimit.desc (Y.isColimitChainComplexXCofan R n) fun y =>
    open Classical in
    if h : ∃ x : X _⦋n⦌, f.app (op ⦋n⦌) x = y then X.ιChainComplex h.choose else 0

@[reassoc]
lemma ιChainComplex_comp_chainComplexMapRetraction (x : X _⦋n⦌)
    (hf : Function.Injective (f.app (op ⦋n⦌))) :
    Y.ιChainComplex (f.app (op ⦋n⦌) x) ≫ chainComplexMapRetraction f R n =
      X.ιChainComplex x := by
  have h : ∃ x' : X _⦋n⦌, f.app (op ⦋n⦌) x' = f.app (op ⦋n⦌) x := ⟨x, rfl⟩
  refine (Cofan.IsColimit.fac (Y.isColimitChainComplexXCofan R n) _
    (f.app (op ⦋n⦌) x)).trans ?_
  rw [dite_eq_left h, hf h.choose_spec]

/-- 在 `n`-单纯形上为单射的单纯集映射，在单纯 `n`-链上
诱导分裂单态射。 -/
lemma isSplitMono_chainComplexMap_f (hf : Function.Injective (f.app (op ⦋n⦌))) :
    IsSplitMono ((chainComplexMap f R).f n) :=
  ⟨⟨{ retraction := chainComplexMapRetraction f R n
      id := by
        refine chainComplex_hom_ext fun x => ?_
        rw [← Category.assoc, ι_chainComplexMap_f,
          ιChainComplex_comp_chainComplexMapRetraction f R n x hf, Category.comp_id] }⟩⟩

end SSet

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-- 拓扑空间的单态射在奇异 `n`-链上诱导分裂单态射。 -/
lemma isSplitMono_singularChainComplexFunctor_map_f
    {X Y : TopCat.{w}} (g : X ⟶ Y) [Mono g] (R : C) (n : ℕ) :
    IsSplitMono ((((singularChainComplexFunctor C).obj R).map g).f n) :=
  _root_.OAI.AlgebraicTopology.SimplicialSet.ChainComplexSplit.SSet.isSplitMono_chainComplexMap_f (TopCat.toSSet.map g) R n <| by
    have h : Mono ((TopCat.toSSet.map g).app (op ⦋n⦌)) := inferInstance
    rwa [mono_iff_injective] at h

end

end

end OAI.AlgebraicTopology.SimplicialSet.ChainComplexSplit
