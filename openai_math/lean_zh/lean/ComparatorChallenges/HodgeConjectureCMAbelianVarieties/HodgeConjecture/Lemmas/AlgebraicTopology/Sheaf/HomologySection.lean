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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.ChainStalk

namespace OAI.AlgebraicTopology.Sheaf.HomologySection

/-!
# 由相对同调得到同调层的截面

层化是正合的，因而将预层同调送到同调层。因此，层化的单位态射
将开支撑集上的相对奇异同调类映为
同调层的截面。芽的比较刻画了到局部相对同调的限制，
这对于保持归一化的基本类至关重要。
-/

noncomputable section

open _root_.CategoryTheory Limits _root_.TopologicalSpace _root_.HomologicalComplex Opposite

universe u

section
namespace Singular

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- 取茎函子，其定义域显式写成函子范畴，以使函子范畴同调比较中
用到的典范加法结构保持一致。 -/
abbrev additivePresheafStalkFunctor (x : X) :
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

instance additivePresheafStalkFunctor_additive (x : X) :
    (additivePresheafStalkFunctor X x).Additive where
  map_add := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_add

/-- 层的正合取茎函子，显式写出其定义域为层范畴。 -/
abbrev additiveSheafStalkFunctor (x : X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

instance additiveSheafStalkFunctor_additive (x : X) :
    (additiveSheafStalkFunctor X x).Additive where
  map_add := (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_add

instance additiveSheafStalkFunctor_preservesFiniteColimits (x : X) :
    PreservesFiniteColimits (additiveSheafStalkFunctor X x) := by
  change PreservesFiniteColimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
  infer_instance

instance additiveSheafStalkFunctor_preservesFiniteLimits (x : X) :
    PreservesFiniteLimits (additiveSheafStalkFunctor X x) := by
  change PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- 层化保持茎不变，且这一等同关于加法预层是自然的。 -/
def additivePresheafStalkSheafificationIso (x : X) :
    additivePresheafStalkFunctor X x ≅
      presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        additiveSheafStalkFunctor X x :=
  NatIso.ofComponents (fun P ↦ by
    letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
    exact asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (toSheafify (Opens.grothendieckTopology X) P))) (by
    intro P Q f
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify _ Q) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify _ P) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (sheafifyMap _ f)
    simpa only [Functor.map_comp] using
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).congr_map
        (toSheafify_naturality (Opens.grothendieckTopology X) f))

instance additivePresheafStalkFunctor_preservesFiniteLimits (x : X) :
    PreservesFiniteLimits (additivePresheafStalkFunctor X x) :=
  preservesFiniteLimits_of_natIso (additivePresheafStalkSheafificationIso X x).symm

instance additivePresheafStalkFunctor_preservesFiniteColimits (x : X) :
    PreservesFiniteColimits (additivePresheafStalkFunctor X x) :=
  inferInstanceAs (PreservesFiniteColimits (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))

end Singular
end

end

end OAI.AlgebraicTopology.Sheaf.HomologySection
