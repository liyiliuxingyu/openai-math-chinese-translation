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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeConjecture.Mathlib.AlgebraicTopology.SimplicialSet.ChainComplexSplit
import HodgeConjecture.Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Projective -- shake: keep
import Mathlib.Topology.Sheaves.Flasque

import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI.AlgebraicTopology.Singular.SheafCochainFlasque

/-!
# 开集上奇异上链的松性

将奇异上链限制到开子集的映射是满射。事实上，奇异链的包含映射
是分裂单射，而分裂单射的对偶是满射。因此每个固定次数的
奇异上链预层都是松预层。

延拓可选为线性映射。我们还将最大开集上的上链与
环境空间上的通常奇异上链等同。这些结论涉及层化前的
预层，并未用到层化保持松性这一断言。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace

universe u

section
section

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 开子集的包含映射诱导奇异链复形的单态射。 -/
lemma openSingularChainComplexMap_mono {U V : Opens X} (i : U ⟶ V) :
    Mono ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i) := by
  let : Mono ((Opens.toTopCat X).map i) :=
    (TopCat.mono_iff_injective ((Opens.toTopCat X).map i)).mpr fun x y h ↦
      Subtype.ext (congrArg (fun z : V ↦ z.1) h)
  dsimp [_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor]
  apply Functor.map_mono

/-- 开子集的包含映射在每一次的奇异链上都诱导单射。 -/
lemma openSingularChainMap_injective {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    Function.Injective (((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i).f n).hom := by
  let : Mono ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i) :=
    openSingularChainComplexMap_mono R X i
  rw [← ModuleCat.mono_iff_injective]
  exact Functor.map_mono (HomologicalComplex.eval (ModuleCat R) _ n)
    ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i)

/-- 开子集的包含映射在每一次的奇异链上都诱导分裂单态射。 -/
lemma openSingularChainMap_isSplitMono {U V : Opens X} (i : U ⟶ V) (n : ℕ) :
    IsSplitMono (((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i).f n) :=
  let _ : Mono ((Opens.toTopCat X).map i) :=
    (TopCat.mono_iff_injective ((Opens.toTopCat X).map i)).mpr fun _ _ h ↦
      Subtype.ext (congrArg (fun z : V ↦ z.1) h)
  _root_.OAI.AlgebraicTopology.SimplicialSet.ChainComplexSplit.isSplitMono_singularChainComplexFunctor_map_f
    ((Opens.toTopCat X).map i) (ModuleCat.of R R) n

/-- 每个开子集上的上链都可线性延拓到包含它的开子集上。 -/
lemma openSingularCochainRestriction_surjective
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    Function.Surjective
      ((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n).map i) :=
  let _ := openSingularChainMap_isSplitMono R X i.unop n
  _root_.OAI.LinearAlgebra.Foundations.DualDefs.LinearMap.dualMap_surjective_of_comp_eq_id
    (congrArg ModuleCat.Hom.hom
      (IsSplitMono.id (((_root_.OAI.AlgebraicTopology.Singular.SheafCochain.openSingularChainComplexFunctor R X).map i.unop).f n)))

/-- 每个固定次数的奇异上链预层都是松预层。 -/
instance singularCochainPresheaf_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n) where
  epi i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact openSingularCochainRestriction_surjective R X i n

end
end

end

end OAI.AlgebraicTopology.Singular.SheafCochainFlasque
