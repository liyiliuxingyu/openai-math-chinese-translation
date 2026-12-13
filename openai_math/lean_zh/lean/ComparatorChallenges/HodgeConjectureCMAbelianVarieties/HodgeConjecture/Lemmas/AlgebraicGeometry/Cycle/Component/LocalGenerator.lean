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
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClassGenerator
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.PuncturedEuclidean

namespace OAI.AlgebraicGeometry.Cycle.ComponentLocalGenerator

open _root_.AlgebraicGeometry

/-!
# 由循环分支的精确坐标得到的局部生成元

循环分支的光滑点集上的一组精确平展坐标在所选仿射邻域上给出
一个解析坐标图。本文件直接从保留下来的多项式环同态
构造该坐标图，随后借助它传递标准的复局部
同调生成元。

坐标图映射经其开目标集分解，再应用点邻域切除定理。
由此得到的类生成该分支的仿射邻域的全部局部
同调。本文件未构造带支撑的上同调类，也未证明
该分支在环境代数簇中的纯性。
-/

noncomputable section

open _root_.CategoryTheory _root_.Topology

section

attribute [local instance] _root_.OAI.AlgebraicGeometry.Over.Basic.overSpecAlgebra

variable {d n : ℕ} {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
  [Smooth X.hom] [_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom] {x : X.left}
  [SmoothOfRelativeDimension d X.hom]

namespace CycleComponentSeparateLocalCoordinates

variable (C : _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates X x d n)

/-- 所选分支仿射邻域到复数域的谱的结构态射。 -/
abbrev _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.neighborhoodStructureMap :
    C.componentNeighborhood.toScheme ⟶ Spec ↧ℂ :=
  C.componentNeighborhood.ι ≫ (_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.componentSmoothLocus X x).ι ≫ _root_.OAI.AlgebraicGeometry.Cycle.Support.cycleComponentι X.left x ≫ X.hom

/-- 将保留的精确分支坐标传递到该仿射邻域
自身的整体截面环上。 -/
def _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingHomOnNeighborhood :
    MvPolynomial (Fin n) ℂ →+* Γ(C.componentNeighborhood.toScheme, ⊤) :=
  C.componentNeighborhood.topIso.inv.hom.comp C.componentCoordinateAlgHom.toRingHom

/-- 传递后的坐标映射与邻域到复数域的谱的
结构态射相容。 -/
lemma _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.C_comp_coordinateRingHomOnNeighborhood :
    CommRingCat.ofHom MvPolynomial.C ≫
        CommRingCat.ofHom C.coordinateRingHomOnNeighborhood =
      (Scheme.ΓSpecIso ↧ℂ).inv ≫ C.neighborhoodStructureMap.appTop := by
  apply (cancel_mono C.componentNeighborhood.topIso.hom).mp
  change (((CommRingCat.ofHom MvPolynomial.C) ≫
      CommRingCat.ofHom C.componentCoordinateAlgHom.toRingHom) ≫
        C.componentNeighborhood.topIso.inv) ≫
          C.componentNeighborhood.topIso.hom =
    (((Scheme.ΓSpecIso ↧ℂ).inv ≫
      C.neighborhoodStructureMap.appTop) ≫
        C.componentNeighborhood.topIso.hom)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.neighborhoodStructureMap, Scheme.Hom.comp_appTop, Category.assoc]
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.Scheme.Opens.ι_appTop_topIso_hom]
  exact congrArg CommRingCat.ofHom C.componentCoordinateAlgHom.comp_algebraMap

/-- 传递后的精确坐标映射仍是平展的。 -/
lemma _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingHomOnNeighborhood_etale :
    C.coordinateRingHomOnNeighborhood.Etale :=
  RingHom.Etale.respectsIso.1 C.componentCoordinateAlgHom.toRingHom
    C.componentNeighborhood.topIso.symm.commRingCatIsoToRingEquiv
      C.componentCoordinateAlgHom_etale

/-- 复 `n` 维仿射空间是相对维数为 `n` 的标准光滑概形，这可由其具有
`n` 个变量且无关系式的表示得到。 -/
lemma _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.mvPolynomial_C_isStandardSmoothOfRelativeDimension :
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ).IsStandardSmoothOfRelativeDimension n := by
  rw [show (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n) ℂ) =
    algebraMap ℂ (MvPolynomial (Fin n) ℂ) from rfl]
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let P : Algebra.SubmersivePresentation ℂ (MvPolynomial (Fin n) ℂ)
      (Fin n) Empty :=
    { toPreSubmersivePresentation :=
        { toPresentation :=
            { toGenerators := Algebra.Generators.mvPolynomial ℂ (Fin n)
              relation := Empty.elim
              span_range_relation_eq_ker := by
                rw [Algebra.Generators.ker_mvPolynomial]
                simp }
          map := Empty.elim
          map_inj := fun a ↦ a.elim }
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
          Matrix.det_isEmpty]
        simpa only [map_one] using
          (isUnit_one : IsUnit (1 : MvPolynomial (Fin n) ℂ)) }
  exact P.isStandardSmoothOfRelativeDimension (by
    simp [Algebra.Presentation.dimension])

/-- 由精确坐标给出的分支仿射邻域的结构态射在整体截面上是标准光滑的，
其相对维数为坐标数据中指定的维数。 -/
lemma _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.neighborhoodStructureMap_appTop_isStandardSmoothOfRelativeDimension :
    C.neighborhoodStructureMap.appTop.hom.IsStandardSmoothOfRelativeDimension n := by
  have hcoord0 : C.coordinateRingHomOnNeighborhood.IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
      C.coordinateRingHomOnNeighborhood_etale
  have hcomposite :
      RingHom.IsStandardSmoothOfRelativeDimension n
        (C.coordinateRingHomOnNeighborhood.comp MvPolynomial.C) := by
    simpa only [zero_add] using
      hcoord0.comp (_root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.mvPolynomial_C_isStandardSmoothOfRelativeDimension (n := n))
  have hcat := C.C_comp_coordinateRingHomOnNeighborhood
  have hcomp :
      RingHom.IsStandardSmoothOfRelativeDimension n
        (C.neighborhoodStructureMap.appTop.hom.comp
          (Scheme.ΓSpecIso ↧ℂ).inv.hom) := by
    have hring := congrArg CommRingCat.Hom.hom hcat
    change C.coordinateRingHomOnNeighborhood.comp MvPolynomial.C =
      C.neighborhoodStructureMap.appTop.hom.comp
        (Scheme.ΓSpecIso ↧ℂ).inv.hom at hring
    rw [← hring]
    exact hcomposite
  have h := hcomp.comp
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso ↧ℂ).commRingCatIsoToRingEquiv)
  have heq :
      (C.neighborhoodStructureMap.appTop.hom.comp
        (Scheme.ΓSpecIso ↧ℂ).inv.hom).comp
          (Scheme.ΓSpecIso ↧ℂ).hom.hom =
        C.neighborhoodStructureMap.appTop.hom := by
    ext a
    have ha := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso ↧ℂ).hom_inv_id a
    exact congrArg C.neighborhoodStructureMap.appTop.hom ha
  exact heq ▸ h

/-- 精确坐标表明，所选分支仿射邻域是光滑的，
且具有指定的相对维数。 -/
noncomputable instance _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.neighborhoodSmoothOfRelativeDimension :
    SmoothOfRelativeDimension n C.neighborhoodStructureMap where
  exists_isStandardSmoothOfRelativeDimension y := by
    let : IsAffine C.componentNeighborhood.toScheme :=
      C.componentNeighborhood_isAffine
    refine ⟨⊤, isAffineOpen_top _, C.neighborhoodStructureMap ⁻¹ᵁ ⊤,
      ?_, by simp, le_rfl, ?_⟩
    · simpa using (isAffineOpen_top C.componentNeighborhood.toScheme)
    · rw [Scheme.Hom.appLE_eq_app]
      exact C.neighborhoodStructureMap_appTop_isStandardSmoothOfRelativeDimension

noncomputable local instance _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingAlgebra :
    Algebra (MvPolynomial (Fin n) ℂ) Γ(C.componentNeighborhood.toScheme, ⊤) :=
  C.coordinateRingHomOnNeighborhood.toAlgebra

noncomputable local instance _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingComplexAlgebra :
    Algebra ℂ Γ(C.componentNeighborhood.toScheme, ⊤) :=
  (C.coordinateRingHomOnNeighborhood.comp MvPolynomial.C).toAlgebra

noncomputable local instance _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingScalarTower :
    IsScalarTower ℂ (MvPolynomial (Fin n) ℂ)
      Γ(C.componentNeighborhood.toScheme, ⊤) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

noncomputable local instance _root_.OAI.AlgebraicGeometry.Cycle.ComponentNormalCoordinates.CycleComponentSeparateLocalCoordinates.coordinateRingEtale :
    Algebra.Etale (MvPolynomial (Fin n) ℂ)
      Γ(C.componentNeighborhood.toScheme, ⊤) :=
  RingHom.etale_algebraMap.mp C.coordinateRingHomOnNeighborhood_etale

end CycleComponentSeparateLocalCoordinates
end

namespace AlgebraicTopology
open _root_.AlgebraicTopology
namespace Singular
open _root_.AlgebraicTopology
open _root_.OAI.AlgebraicTopology.Singular

/-- 在任意复维数下，标准复定向局部类均生成
有理系数局部同调。 -/
lemma _root_.OAI.AlgebraicGeometry.Cycle.ComponentLocalGenerator.span_standardComplexLocalClass_eq_top (n : ℕ) :
    Submodule.span ℚ {_root_.OAI.AlgebraicTopology.LocalHomology.ComplexClass.Singular.standardComplexLocalClass ℚ n} = ⊤ := by
  cases n with
  | zero => exact _root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.span_standardComplexLocalClass_zero_eq_top
  | succ n =>
      rw [_root_.OAI.AlgebraicTopology.LocalHomology.FundamentalClassGenerator.Singular.span_standardComplexLocalClass_eq_top_iff]
      have hdeg : (n + 1) * 2 = n * 2 + 2 := by lia
      rw [hdeg]
      exact _root_.OAI.AlgebraicTopology.LocalHomology.PuncturedEuclidean.Singular.span_standardLocalClass_add_two_eq_top (n * 2)

end Singular
end AlgebraicTopology

end

end OAI.AlgebraicGeometry.Cycle.ComponentLocalGenerator
