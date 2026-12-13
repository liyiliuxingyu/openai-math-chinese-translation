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
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.RingTheory.TranscendenceDegreeKrullDimension

import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import HodgeConjecture.Mathlib.Algebra.PolynomialCatenary
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Unramified.LocalStructure

namespace OAI.AlgebraicGeometry.Smooth.CatenaryDimension

open _root_.RingHom

/-!
# 光滑复概形的链状性维数公式

本文件证明任意维光滑复概形的逐点
维数公式。所用的交换代数结果来自
`HodgeConjecture.Lemmas.RingTheory.TranscendenceDegreeKrullDimension`，它利用 Noether 正规化定理
以及剩余域的有限扩张，比较有限型代数之间的拟有限映射下
商环的维数。

将这一结果应用于标准光滑代数的平展多项式坐标，便可传递
多项式环中任意素理想的维数公式。仿射邻域再提供足够多的
特殊化链，从而在光滑 `d` 维复代数簇的每个点处证明
`height x + coheight x = d`。因此，余高度为 `p` 的点的约化闭包的维数为 `d - p`。
-/

noncomputable section

open _root_.CategoryTheory _root_.Ideal _root_.MvPolynomial _root_.Topology

namespace RingHom
open _root_.RingHom

/-- 对于相对维数为 `d` 的标准光滑复代数中的任意素理想，其高度
与相应商环的维数之和为 `d`。 -/
lemma IsStandardSmoothOfRelativeDimension.height_add_ringKrullDim_quotient_eq_complex
    {S : Type} [CommRing S] {f : ℂ →+* S} {d : ℕ}
    (hf : f.IsStandardSmoothOfRelativeDimension d)
    (P : Ideal S) [P.IsPrime] :
    (↑P.height : WithBot ℕ∞) + ringKrullDim (S ⧸ P) = d := by
  obtain ⟨g, hgC, hg⟩ := hf.exists_etale_mvPolynomial
  let : Algebra ℂ S := f.toAlgebra
  let : Algebra (MvPolynomial (Fin d) ℂ) S := g.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' hgC.symm
  let : Algebra.Etale (MvPolynomial (Fin d) ℂ) S :=
    RingHom.etale_algebraMap.mp hg
  let : Algebra.FiniteType ℂ S :=
    Algebra.FiniteType.trans (R := ℂ) (S := MvPolynomial (Fin d) ℂ)
      (A := S) inferInstance inferInstance
  have hheight : P.height = (P.under (MvPolynomial (Fin d) ℂ)).height :=
    _root_.OAI.Algebra.RingTheory.SmoothKrullDimension.QuasiFinite.height_eq_height_under P
  have hquot : ringKrullDim (S ⧸ P) =
      ringKrullDim (MvPolynomial (Fin d) ℂ ⧸ P.under (MvPolynomial (Fin d) ℂ)) :=
    _root_.OAI.Algebra.RingTheory.TranscendenceDegreeKrullDimension.QuasiFinite.ringKrullDim_quotient_eq
      (k := ℂ) (R := MvPolynomial (Fin d) ℂ) P
  rw [hheight, hquot]
  exact _root_.OAI.Algebra.Foundations.PolynomialCatenaryT.PolynomialCatenary.MvPolynomial.height_add_ringKrullDim_quotient_eq_fin
    (P.under (MvPolynomial (Fin d) ℂ))

end RingHom

end

end OAI.AlgebraicGeometry.Smooth.CatenaryDimension
