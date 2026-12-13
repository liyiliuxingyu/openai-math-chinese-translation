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
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainRestriction
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain

namespace OAI.AlgebraicTopology.Singular.GlobalRestriction

/-!
# 整体奇异上链的限制

本文件将最大开集上的比较映射与选定的层化单位态射等同，并证明
整体奇异上链的限制与该单位态射严格可交换。这一自然性方块
用于比较由奇异上链层构造的支撑锥和相应的原始
奇异上链锥。
-/

noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace

section
section

variable (R : Type) [CommRing R] {U X : TopCat.{0}} (j : U ⟶ X)

/-- 原始奇异上链预层复形的限制。 -/
def singularRawRestrictionComplex :
    _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R X ⟶
      ((Functor.whiskeringLeft _ _ _).obj (Opens.map j).op).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.obj (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R U) where
  f n := _root_.OAI.AlgebraicTopology.Singular.SheafCochainRestriction.singularRestrictionToRawPushforward R j n
  comm' i k hik := by
    obtain rfl := hik
    rw [_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex_d, Functor.mapHomologicalComplex_obj_d,
      _root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex_d]
    exact (_root_.OAI.AlgebraicTopology.Singular.SheafCochainRestriction.singularRestrictionToRawPushforward_coboundary R j i).symm

/-- 最大开集的原像上的原始奇异上链。 -/
def globalRawPushforwardSingularCochainComplex : CochainComplex AddCommGrpCat ℕ :=
  ((((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op (⊤ : Opens X))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
    ((((Functor.whiskeringLeft _ _ _).obj (Opens.map j).op).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheafComplex R U)))

/-- 奇异上链层复形前推后的整体截面。 -/
def globalPushforwardSingularCochainSheafComplex : CochainComplex AddCommGrpCat ℕ :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (((TopCat.Sheaf.forget AddCommGrpCat X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat j).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafComplex R U)))

/-- 将原始整体奇异上链限制到最大开集的原像。 -/
def globalRawSingularRestriction :
    _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.globalRawSingularCochainComplex R X ⟶
      globalRawPushforwardSingularCochainComplex R j :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (singularRawRestrictionComplex R j)

/-- 奇异上链层的整体截面复形上的限制。 -/
def globalSingularSheafRestriction :
    _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.globalSingularCochainSheafComplex R X ⟶
      globalPushforwardSingularCochainSheafComplex R j :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
      (((TopCat.Sheaf.forget AddCommGrpCat X).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (_root_.OAI.AlgebraicTopology.Singular.SheafCochainRestriction.singularRestrictionSheafComplex R j))

/-- 在限制到最大开集的原像之后求值的层化单位态射。 -/
def globalRawPushforwardToSingularSheaf :
    globalRawPushforwardSingularCochainComplex R j ⟶
      globalPushforwardSingularCochainSheafComplex R j :=
  (((evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
      ((((Functor.whiskeringLeft _ _ _).obj (Opens.map j).op).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainSheafificationUnit R U))

/-- 比较映射的双加号表示在每个次数上都等于选定的
层化单位态射。 -/
lemma topOpenToGlobalSingularCochainSheafComplex_f (n : ℕ) :
    (_root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex R X).f n =
      (toSheafify (Opens.grothendieckTopology X)
        (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).app (.op ⊤) := by
  change ((_root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.singularCochainToPlusPlusPresheafComplex R X).f n ≫
      (_root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.singularCochainPlusPlusPresheafComplexIsoSheafComplex R X).hom.f n).app
        (.op ⊤) = _
  rw [_root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.singularCochainToPlusPlusPresheafComplex_f]
  change ((Opens.grothendieckTopology X).toSheafify
      (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n) ≫
    (plusPlusIsoSheafify (Opens.grothendieckTopology X)
      AddCommGrpCat (_root_.OAI.AlgebraicTopology.Singular.SheafCochain.singularCochainPresheaf R X n)).hom).app (.op ⊤) = _
  rw [toSheafify_plusPlusIsoSheafify_hom]

/-- 整体限制与层化严格可交换。 -/
lemma globalSingularSheafRestriction_naturality :
    _root_.OAI.AlgebraicTopology.Singular.SheafSubdivisionCochain.topOpenToGlobalSingularCochainSheafComplex R X ≫
        globalSingularSheafRestriction R j =
      globalRawSingularRestriction R j ≫
        globalRawPushforwardToSingularSheaf R j := by
  apply HomologicalComplex.Hom.ext
  funext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    topOpenToGlobalSingularCochainSheafComplex_f]
  exact congrArg (fun f ↦ f.app (.op ⊤))
    (_root_.OAI.AlgebraicTopology.Singular.SheafCochainRestriction.toSheafify_comp_singularRestrictionSheaf R j n)

end
end

end

end OAI.AlgebraicTopology.Singular.GlobalRestriction
