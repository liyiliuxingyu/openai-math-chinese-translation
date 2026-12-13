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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Topology.Sheaves.Flasque

import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.InjectiveFlasque

namespace OAI.AlgebraicTopology.Sheaf.FlasqueAcyclic

open _root_.TopCat

/-!
# 松层无环

拓扑空间上的阿贝尔群松层在每个正次数上的层上同调
都为零。证明利用嵌入内射对象的单态射和维数转移法。
一次情形用到整体截面上的满射性，这由松性推出。
-/

noncomputable section

open _root_.CategoryTheory Limits Opposite _root_.TopologicalSpace

universe u

section
namespace TopCat
open _root_.TopCat

variable {X : TopCat.{u}}

local instance extAddCommGroup
    {A B : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {n : ℕ} :
    AddCommGroup (Abelian.Ext A B n) :=
  Abelian.Ext.instAddCommGroup

end TopCat
end

end

end OAI.AlgebraicTopology.Sheaf.FlasqueAcyclic
