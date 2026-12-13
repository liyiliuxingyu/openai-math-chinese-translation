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
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Bound

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace OAI.AlgebraicGeometry.ComplexPoint.Projective

open _root_.AlgebraicGeometry

/-!
# 射影空间的解析化

本文件给出有限维复射影空间的紧拓扑模型。
在线性代数意义下的射影化空间上，赋予由非零坐标向量空间
诱导的商拓扑。将坐标归一化后即可得到从单位球面出发的连续满射，
由此证明紧性。

本文件还从齐次坐标构造概形论意义下的标准射影点。
利用标准仿射坐标图，证明这一构造给出从线性空间的射影化
到射影空间概形的复点空间的连续双射。由此证明
射影空间概形在解析拓扑下是紧的。
-/

section

open _root_.CategoryTheory _root_.Metric Opposite _root_.TopologicalSpace _root_.Topology
open scoped LinearAlgebra.Projectivization

section

namespace ComplexProjectiveSpace

/-- `n` 维复射影空间所对应的坐标向量空间。 -/
abbrev CoordinateSpace (n : ℕ) := Fin (n + 1) → ℂ

/-- 整模型上的齐次坐标多项式环。 -/
abbrev UniversalRing (n : ℕ) := MvPolynomial (Fin (n + 1)) (ULift ℤ)

/-- 齐次坐标环上的标准分次。 -/
abbrev UniversalGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- 有限维复射影空间上的标准商拓扑。 -/
noncomputable instance instTopologicalSpace (n : ℕ) :
    TopologicalSpace (Projectivization ℂ (CoordinateSpace n)) :=
  instTopologicalSpaceQuotient

/-- 将非零向量归一化，得到单位球面上的向量。 -/
noncomputable def normalize {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    sphere (0 : CoordinateSpace n) 1 :=
  ⟨((‖v‖ : ℝ) : ℂ)⁻¹ • v, by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

/-- 单位球面上的向量非零。 -/
lemma sphere_ne_zero {n : ℕ} (v : sphere (0 : CoordinateSpace n) 1) :
    (v : CoordinateSpace n) ≠ 0 := by aesop

/-- 从单位球面到复射影空间的商映射。 -/
noncomputable def sphereToProjectivization {n : ℕ} :
    sphere (0 : CoordinateSpace n) 1 → Projectivization ℂ (CoordinateSpace n) :=
  fun v ↦ Projectivization.mk ℂ v (sphere_ne_zero v)

/-- 从单位球面到复射影空间的商映射连续。 -/
lemma continuous_sphereToProjectivization {n : ℕ} :
    Continuous (sphereToProjectivization (n := n)) := by
  exact continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)

/-- 复射影空间中的每一点都有范数为一的代表元。 -/
lemma surjective_sphereToProjectivization {n : ℕ} :
    Function.Surjective (sphereToProjectivization (n := n)) := by
  intro p
  induction p using Projectivization.ind with
  | _ v hv =>
      exact ⟨normalize v hv, (Projectivization.mk_eq_mk_iff' ℂ _ _ (sphere_ne_zero _) hv).2
        ⟨((‖v‖ : ℝ) : ℂ)⁻¹, rfl⟩⟩

/-- 有限维复射影空间在商拓扑下是紧的。 -/
noncomputable instance instCompactSpace (n : ℕ) :
    CompactSpace (Projectivization ℂ (CoordinateSpace n)) := by
  constructor
  rw [← (surjective_sphereToProjectivization (n := n)).range_eq]
  exact isCompact_range continuous_sphereToProjectivization

/-- 将在坐标向量处求值视为映到整体函数环的映射，这里的整体函数定义在
`Spec ℂ` 上。 -/
noncomputable def coordinateGlobalSectionsHom {n : ℕ} (v : CoordinateSpace n) :
    UniversalRing n →+* ↑Γ(Spec ↧ℂ, ⊤) :=
  MvPolynomial.eval₂Hom
    ((algebraMap ℤ _).comp ULift.ringEquiv.toRingHom)
    ((Scheme.ΓSpecIso ↧ℂ).inv ∘ v)

@[simp]
lemma coordinateGlobalSectionsHom_X {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) :
    coordinateGlobalSectionsHom v (MvPolynomial.X i) =
      (Scheme.ΓSpecIso ↧ℂ).inv (v i) := by
  simp [coordinateGlobalSectionsHom]

/-- 对坐标作比例缩放后，齐次多项式的值乘以缩放因子的
相应次幂。 -/
lemma eval₂_smul_of_isHomogeneous {n d : ℕ}
    (r : UniversalRing n) (hr : r.IsHomogeneous d)
    (c : ℂ) (v : CoordinateSpace n) :
    MvPolynomial.eval₂ ((algebraMap ℤ ℂ).comp ULift.ringEquiv.toRingHom) (c • v) r =
      c ^ d * MvPolynomial.eval₂
        ((algebraMap ℤ ℂ).comp ULift.ringEquiv.toRingHom) v r := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : ∑ i, m i = d := by
    rw [← hr (MvPolynomial.mem_support_iff.mp hm)]
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
    exact (Finsupp.sum_fintype m (fun _ x ↦ x) (fun _ ↦ rfl)).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [show (∏ x, c ^ m x) = c ^ ∑ x, m x by
    simpa using Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin (n + 1))) m c]
  rw [hd]
  ring

/-- 将 `Spec ℂ` 上的整体函数环与 `ℂ` 相等同后，缩放坐标会使
齐次多项式的值乘以缩放因子的相应次幂，指数为该多项式的次数。 -/
lemma coordinateGlobalSectionsHom_smul {n d : ℕ}
    (r : UniversalRing n) (hr : r.IsHomogeneous d)
    (c : ℂ) (v : CoordinateSpace n) :
    (Scheme.ΓSpecIso ↧ℂ).hom (coordinateGlobalSectionsHom (c • v) r) =
      c ^ d * (Scheme.ΓSpecIso ↧ℂ).hom (coordinateGlobalSectionsHom v r) := by
  have hEval (w : CoordinateSpace n) :
      (Scheme.ΓSpecIso ↧ℂ).hom.hom.comp (coordinateGlobalSectionsHom w) =
        MvPolynomial.eval₂Hom
          ((algebraMap ℤ ℂ).comp ULift.ringEquiv.toRingHom) w := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [coordinateGlobalSectionsHom]
    · intro j
      simp [coordinateGlobalSectionsHom]
  change ((Scheme.ΓSpecIso ↧ℂ).hom.hom.comp
      (coordinateGlobalSectionsHom (c • v))) r = c ^ d *
        ((Scheme.ΓSpecIso ↧ℂ).hom.hom.comp
          (coordinateGlobalSectionsHom v)) r
  rw [hEval, hEval]
  exact eval₂_smul_of_isHomogeneous r hr c v

/-- 在复向量处对整系数齐次坐标环的元素求值，其中将
`Spec ℂ` 上的整体函数环与 `ℂ` 相等同。 -/
noncomputable def coordinateEvaluationHom {n : ℕ} (v : CoordinateSpace n) :
    UniversalRing n →+* ℂ :=
  (Scheme.ΓSpecIso ↧ℂ).hom.hom.comp (coordinateGlobalSectionsHom v)

@[simp]
lemma coordinateEvaluationHom_apply {n : ℕ} (v : CoordinateSpace n)
    (r : UniversalRing n) :
    coordinateEvaluationHom v r =
      (Scheme.ΓSpecIso ↧ℂ).hom (coordinateGlobalSectionsHom v r) :=
  rfl

@[simp]
lemma coordinateEvaluationHom_X {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1)) :
    coordinateEvaluationHom v (MvPolynomial.X i) = v i := by simp

/-- 在第 `i` 个坐标非零的标准射影坐标图上
对正则函数求值。 -/
noncomputable def awayCoordinateEvaluation {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) (hi : v i ≠ 0) :
    HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i) →+* ℂ :=
  (IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X i : UniversalRing n))
    (MvPolynomial.X i)
    (show IsUnit (coordinateEvaluationHom v (MvPolynomial.X i)) by
      rw [coordinateEvaluationHom_X]
      exact isUnit_iff_ne_zero.mpr hi)).comp
      (algebraMap
        (HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i))
        (Localization.Away (MvPolynomial.X i)))

/-- 在标准坐标图上，齐次分式的值等于分子的值除以
非零坐标的相应次幂。 -/
lemma awayCoordinateEvaluation_mk {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) (hi : v i ≠ 0) (d : ℕ)
    (r : UniversalRing n) (hr : r ∈ UniversalGrading n d) :
    awayCoordinateEvaluation v i hi
      (HomogeneousLocalization.Away.mk (UniversalGrading n)
        (MvPolynomial.isHomogeneous_X _ i) d r (by simpa using hr)) =
      coordinateEvaluationHom v r * (v i) ⁻¹ ^ d := by
  simp only [awayCoordinateEvaluation, RingHom.coe_comp, Function.comp_apply]
  change (Localization.awayLift (coordinateEvaluationHom v) (MvPolynomial.X i) _)
      (Localization.mk r ⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (coordinateEvaluationHom v) (MvPolynomial.X i)
    r (v i) ⁻¹]
  rw [coordinateEvaluationHom_X]
  exact mul_inv_cancel₀ hi

/-- 将所有齐次坐标同时乘以同一个非零标量后，局部化的零次部分上
的坐标求值结果不变。 -/
lemma awayCoordinateEvaluation_smul {n : ℕ} (v : CoordinateSpace n)
    (c : ℂ) (hc : c ≠ 0) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    awayCoordinateEvaluation (c • v) i (mul_ne_zero hc hi) =
      awayCoordinateEvaluation v i hi := by
  ext z
  obtain ⟨d, r, hr, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective
      (UniversalGrading n) (MvPolynomial.isHomogeneous_X (ULift ℤ) i) z
  have hr' : r ∈ UniversalGrading n d := by simpa using hr
  rw [awayCoordinateEvaluation_mk (hr := hr'), awayCoordinateEvaluation_mk (hr := hr')]
  rw [coordinateEvaluationHom_apply, coordinateEvaluationHom_apply,
    coordinateGlobalSectionsHom_smul r hr' c v]
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_pow]
  calc
    _ = ((Scheme.ΓSpecIso ↧ℂ).hom (coordinateGlobalSectionsHom v r) *
        (v i)⁻¹ ^ d) *
        (c ^ d * c⁻¹ ^ d) := by ring
    _ = ((Scheme.ΓSpecIso ↧ℂ).hom (coordinateGlobalSectionsHom v r) *
        (v i)⁻¹ ^ d) *
        (c * c⁻¹) ^ d := by rw [mul_pow]
    _ = _ := by rw [mul_inv_cancel₀ hc, one_pow, mul_one]

/-- 将任意齐次多项式逆化后，在所得局部化的零次部分上求值。 -/
noncomputable def awayHomogeneousEvaluation {n : ℕ} (v : CoordinateSpace n)
    (f : UniversalRing n) (hv : coordinateEvaluationHom v f ≠ 0) :
    HomogeneousLocalization.Away (UniversalGrading n) f →+* ℂ :=
  (IsLocalization.Away.lift
    (S := Localization.Away f) f
    (show IsUnit (coordinateEvaluationHom v f) from isUnit_iff_ne_zero.mpr hv)).comp
      (algebraMap
        (HomogeneousLocalization.Away (UniversalGrading n) f)
        (Localization.Away f))

/-- 齐次分式的值等于分子的值除以分母中相应元素的值的
同次幂。 -/
lemma awayHomogeneousEvaluation_mk {n d : ℕ} (v : CoordinateSpace n)
    (f : UniversalRing n) (hf : f ∈ UniversalGrading n d)
    (hv : coordinateEvaluationHom v f ≠ 0) (k : ℕ)
    (r : UniversalRing n) (hr : r ∈ UniversalGrading n (k * d)) :
    awayHomogeneousEvaluation v f hv
      (HomogeneousLocalization.Away.mk (UniversalGrading n) hf k r
        (by simpa [nsmul_eq_mul] using hr)) =
      coordinateEvaluationHom v r * (coordinateEvaluationHom v f)⁻¹ ^ k := by
  simp only [awayHomogeneousEvaluation, RingHom.coe_comp, Function.comp_apply]
  change (Localization.awayLift (coordinateEvaluationHom v) f _)
      (Localization.mk r ⟨f ^ k, ⟨k, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (coordinateEvaluationHom v) f
    r (coordinateEvaluationHom v f)⁻¹]
  exact mul_inv_cancel₀ hv

/-- 正则函数 `X_j / X_i` 定义在 `X_i` 非零的
标准射影坐标图上。 -/
noncomputable def chartCoordinate {n : ℕ} (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (UniversalGrading n)
    (MvPolynomial.isHomogeneous_X _ i) 1 (MvPolynomial.X j)
      (by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j)

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma chartCoordinate_self {n : ℕ} (i : Fin (n + 1)) :
    chartCoordinate (n := n) i i = 1 := by
  rw [HomogeneousLocalization.ext_iff_val]
  unfold chartCoordinate
  simp

/-- 齐次坐标变量在多项式环的零次子环上生成
整个多项式环。 -/
lemma adjoin_coordinates_eq_top (n : ℕ) :
    Algebra.adjoin (UniversalGrading n 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) → UniversalRing n)) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact (Algebra.adjoin (UniversalGrading n 0)
        (Set.range (MvPolynomial.X : Fin (n + 1) → UniversalRing n))).algebraMap_mem
          ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp =>
      exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

set_option backward.isDefEq.respectTransparency.types false in
lemma chartGenerator_eq_prod {n a : ℕ} (i : Fin (n + 1))
    (ai : Fin (n + 1) → ℕ) (hai : ∑ j, ai j = a) :
    HomogeneousLocalization.Away.mk (UniversalGrading n)
        (MvPolynomial.isHomogeneous_X _ i) a
        (∏ j, MvPolynomial.X j ^ ai j)
        (by
          convert SetLike.prod_pow_mem_graded (UniversalGrading n) (fun _ ↦ (1 : ℕ))
            (fun j ↦ MvPolynomial.X j) ai (F := Finset.univ)
              (fun j _ ↦ MvPolynomial.isHomogeneous_X (ULift ℤ) j) using 1;
            simp [hai]) =
      ∏ j, chartCoordinate i j ^ ai j := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
    show (∏ j, chartCoordinate i j ^ ai j).val =
      ∏ j, (chartCoordinate i j).val ^ ai j by
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
    | empty => exact HomogeneousLocalization.val_one
    | @insert j s hjs ih =>
        rw [Finset.prod_insert hjs, Finset.prod_insert hjs,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]]
  simp only [chartCoordinate, HomogeneousLocalization.Away.val_mk]
  simp_rw [Localization.mk_pow]
  rw [Localization.mk_prod (Finset.univ : Finset (Fin (n + 1)))]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  simp [Finset.prod_pow_eq_pow_sum, hai]

/-- 从标准射影坐标图的坐标环出发的环同态由坐标比值确定。 -/
lemma awayRingHom_ext {n : ℕ} (i : Fin (n + 1))
    (φ ψ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ)
    (hbase : ∀ a : UniversalGrading n 0,
      φ (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
        (Submonoid.powers (MvPolynomial.X i : UniversalRing n)) a) =
      ψ (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
        (Submonoid.powers (MvPolynomial.X i : UniversalRing n)) a))
    (hcoord : ∀ j, φ (chartCoordinate i j) = ψ (chartCoordinate i j)) :
    φ = ψ := by
  let : Algebra (UniversalGrading n 0) ℂ :=
    (φ.comp (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
      (Submonoid.powers (MvPolynomial.X i : UniversalRing n)))).toAlgebra
  let φa : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →ₐ[UniversalGrading n 0] ℂ :=
    { φ with commutes' := fun _ ↦ rfl }
  let ψa : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →ₐ[UniversalGrading n 0] ℂ :=
    { ψ with commutes' := fun r ↦ (hbase r).symm }
  change φa.toRingHom = ψa.toRingHom
  apply congrArg AlgHom.toRingHom
  apply AlgHom.ext_of_adjoin_eq_top
    (HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
      (MvPolynomial.isHomogeneous_X (ULift ℤ) i)
      (Fin (n + 1)) (fun j ↦ MvPolynomial.X j) (adjoin_coordinates_eq_top n)
      (fun _ ↦ (1 : ℕ)) (fun j ↦ MvPolynomial.isHomogeneous_X (ULift ℤ) j))
  rintro z ⟨a, ai, hai, hai_le, rfl⟩
  have hai' : ∑ j, ai j = a := by simpa using hai
  rw [chartGenerator_eq_prod i ai hai']
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  change φ (chartCoordinate i j ^ ai j) = ψ (chartCoordinate i j ^ ai j)
  rw [φ.map_pow, ψ.map_pow, hcoord]

/-- 标准射影分次的零次系数环到
`ℂ` 的环同态唯一。 -/
lemma degreeZero_ringHom_unique {n : ℕ}
    (φ ψ : UniversalGrading n 0 →+* ℂ) : φ = ψ := by
  ext a
  obtain ⟨z, rfl⟩ :=
    (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) (ULift ℤ)).symm.surjective a
  obtain ⟨z, rfl⟩ := (ULift.ringEquiv (R := ℤ)).symm.surjective z
  exact DFunLike.congr_fun (Subsingleton.elim
    ((φ.comp (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.degreeZeroEquiv
      (Fin (n + 1)) (ULift ℤ)).symm.toRingHom).comp
        (ULift.ringEquiv (R := ℤ)).symm.toRingHom)
    ((ψ.comp (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.degreeZeroEquiv
      (Fin (n + 1)) (ULift ℤ)).symm.toRingHom).comp
        (ULift.ringEquiv (R := ℤ)).symm.toRingHom)) z

/-- 从一个标准仿射坐标图的复点重构出的齐次坐标。 -/
noncomputable def vectorOfAwayRingHom {n : ℕ} (i : Fin (n + 1))
    (φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ) : CoordinateSpace n :=
  fun j ↦ φ (chartCoordinate i j)

@[simp]
lemma vectorOfAwayRingHom_apply {n : ℕ} (i j : Fin (n + 1))
    (φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ) :
    vectorOfAwayRingHom i φ j = φ (chartCoordinate i j) :=
  rfl

@[simp]
lemma vectorOfAwayRingHom_self {n : ℕ} (i : Fin (n + 1))
    (φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ) :
    vectorOfAwayRingHom i φ i = 1 := by simp

lemma vectorOfAwayRingHom_ne_zero {n : ℕ} (i : Fin (n + 1))
    (φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ) :
    vectorOfAwayRingHom i φ ≠ 0 := by
  intro h
  have hi := vectorOfAwayRingHom_self i φ
  rw [h] at hi
  exact one_ne_zero hi.symm

/-- 根据坐标图上的环同态重构坐标，再用这些坐标求值，即可恢复原环同态。 -/
lemma awayCoordinateEvaluation_vectorOfAwayRingHom {n : ℕ} (i : Fin (n + 1))
    (φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i : UniversalRing n) →+* ℂ) :
    awayCoordinateEvaluation (vectorOfAwayRingHom i φ) i
      (by
        rw [vectorOfAwayRingHom_self]
        exact one_ne_zero) = φ := by
  let v := vectorOfAwayRingHom i φ
  have hi : v i ≠ 0 := by
    change vectorOfAwayRingHom i φ i ≠ 0
    rw [vectorOfAwayRingHom_self]
    exact one_ne_zero
  apply awayRingHom_ext i
  · intro a
    exact DFunLike.congr_fun (degreeZero_ringHom_unique
      ((awayCoordinateEvaluation v i hi).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
          (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))
      (φ.comp (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
        (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))) a
  · intro j
    change awayCoordinateEvaluation v i hi
      (HomogeneousLocalization.Away.mk (UniversalGrading n)
        (MvPolynomial.isHomogeneous_X _ i) 1 (MvPolynomial.X j) _) =
      φ (chartCoordinate i j)
    rw [awayCoordinateEvaluation_mk (d := 1) (r := MvPolynomial.X j)
      (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
    simp only [coordinateEvaluationHom_X, one_pow, v, vectorOfAwayRingHom_apply,
      chartCoordinate_self, map_one, inv_one, mul_one]

set_option backward.isDefEq.respectTransparency.types false in
/-- 在交集 `D₊(X_i X_j)` 上的求值限制到来自 `D₊(X_i)` 的函数时，等于在
第 `i` 个标准坐标图上求值。 -/
lemma awayHomogeneousEvaluation_comp_awayMap_coordinate {n : ℕ}
    (v : CoordinateSpace n) (i j : Fin (n + 1))
    (hi : v i ≠ 0) (hj : v j ≠ 0) :
    (awayHomogeneousEvaluation v (MvPolynomial.X i * MvPolynomial.X j)
      (by simp [hi, hj])).comp
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) j) rfl) =
      awayCoordinateEvaluation v i hi := by
  let hvij : coordinateEvaluationHom v (MvPolynomial.X i * MvPolynomial.X j) ≠ 0 := by
    simp [hi, hj]
  let φij := awayHomogeneousEvaluation v (MvPolynomial.X i * MvPolynomial.X j) hvij
  apply awayRingHom_ext i
  · intro a
    exact DFunLike.congr_fun (degreeZero_ringHom_unique
      ((φij.comp
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) j) rfl)).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
          (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))
      ((awayCoordinateEvaluation v i hi).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
          (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))) a
  · intro k
    change φij
      (HomogeneousLocalization.awayMap (UniversalGrading n)
        (MvPolynomial.isHomogeneous_X (ULift ℤ) j) rfl (chartCoordinate i k)) =
      awayCoordinateEvaluation v i hi (chartCoordinate i k)
    unfold chartCoordinate
    rw [HomogeneousLocalization.awayMap_mk, awayHomogeneousEvaluation_mk (k := 1)
      (hr := by simpa using (SetLike.mul_mem_graded (A := UniversalGrading n)
        (MvPolynomial.isHomogeneous_X (ULift ℤ) k)
        (MvPolynomial.isHomogeneous_X (ULift ℤ) j))),
      awayCoordinateEvaluation_mk (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) k)]
    simp only [map_mul, coordinateEvaluationHom_X]
    field_simp
    simp

/-- 非零坐标向量至少有一个坐标非零。 -/
lemma exists_coordinate_ne_zero {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 := by
  contrapose! hv
  exact funext hv

/-- 向量的非零坐标的指标所成的有限集。 -/
noncomputable def coordinateSupport {n : ℕ} (v : CoordinateSpace n) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ v i ≠ 0)

lemma coordinateSupport_nonempty {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    (coordinateSupport v).Nonempty := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero v hv
  exact ⟨i, by simp [coordinateSupport, hi]⟩

/-- 非零坐标的最小指标。利用它可选定一个不依赖于缩放因子的
标准射影坐标图。 -/
noncomputable def coordinateIndex {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    Fin (n + 1) :=
  (coordinateSupport v).min' (coordinateSupport_nonempty v hv)

lemma coordinateIndex_ne_zero {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    v (coordinateIndex v hv) ≠ 0 := by
  simpa [coordinateIndex, coordinateSupport] using
    (coordinateSupport v).min'_mem (coordinateSupport_nonempty v hv)

/-- 乘以非零标量不改变所选的标准坐标图。 -/
lemma coordinateIndex_smul {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (c : ℂ) (hc : c ≠ 0) :
    coordinateIndex (c • v) (smul_ne_zero hc hv) = coordinateIndex v hv := by
  have hs : coordinateSupport (c • v) = coordinateSupport v := by
    ext i
    simp [coordinateSupport, hc]
  unfold coordinateIndex
  congr

/-- 直接在一个标准仿射坐标图中定义的射影点。 -/
noncomputable def chartIntegralProjAt {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) (hi : v i ≠ 0) :
    Spec ↧ℂ ⟶ Proj (UniversalGrading n) :=
  Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v i hi)) ≫
    Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one

/-- 像落在标准射影坐标图中的每个复点都可通过
对齐次坐标求值得到。 -/
lemma exists_coordinates_of_range_subset_chart {n : ℕ}
    (q : Spec ↧ℂ ⟶ Proj (UniversalGrading n)) (i : Fin (n + 1))
    (hq : Set.range q ⊆ Set.range
      (Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one)) :
    ∃ (v : CoordinateSpace n) (_hv : v ≠ 0) (hi : v i ≠ 0),
      chartIntegralProjAt v i hi = q := by
  let e := Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  let : IsOpenImmersion e := by
    dsimp [e]
    exact Proj.instIsOpenImmersionAwayι (UniversalGrading n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  let l : Spec ↧ℂ ⟶
      Spec ↧(HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i)) :=
    IsOpenImmersion.lift e q hq
  let φ : HomogeneousLocalization.Away (UniversalGrading n)
      (MvPolynomial.X i) →+* ℂ := (Spec.preimage l).hom
  let v := vectorOfAwayRingHom i φ
  have hv : v ≠ 0 := vectorOfAwayRingHom_ne_zero i φ
  have hi : v i ≠ 0 := (vectorOfAwayRingHom_self i φ).trans_ne one_ne_zero
  refine ⟨v, hv, hi, ?_⟩
  unfold chartIntegralProjAt
  rw [awayCoordinateEvaluation_vectorOfAwayRingHom]
  change Spec.map (Spec.preimage l) ≫ e = q
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac e q hq

lemma chartIntegralProjAt_congr {n : ℕ} (v : CoordinateSpace n)
    {i j : Fin (n + 1)} (hi : v i ≠ 0) (hj : v j ≠ 0) (hij : i = j) :
    chartIntegralProjAt v i hi = chartIntegralProjAt v j hj := by simp_all

set_option backward.isDefEq.respectTransparency.types false in
/-- 由坐标向量定义的到射影空间的态射不依赖于所选的非零
标准坐标。 -/
lemma chartIntegralProjAt_independent {n : ℕ} (v : CoordinateSpace n)
    (i j : Fin (n + 1)) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    chartIntegralProjAt v i hi = chartIntegralProjAt v j hj := by
  let φij := awayHomogeneousEvaluation v
    (MvPolynomial.X i * MvPolynomial.X j)
    (by simp [hi, hj])
  have hfi : φij.comp
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) j) rfl) =
      awayCoordinateEvaluation v i hi :=
    awayHomogeneousEvaluation_comp_awayMap_coordinate v i j hi hj
  have hfj : φij.comp
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) i) (mul_comm _ _)) =
      awayCoordinateEvaluation v j hj := by
    apply awayRingHom_ext j
    · intro a
      exact DFunLike.congr_fun (degreeZero_ringHom_unique
        ((φij.comp
          (HomogeneousLocalization.awayMap (UniversalGrading n)
            (MvPolynomial.isHomogeneous_X (ULift ℤ) i) (mul_comm _ _))).comp
          (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
            (Submonoid.powers (MvPolynomial.X j : UniversalRing n))))
        ((awayCoordinateEvaluation v j hj).comp
          (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
            (Submonoid.powers (MvPolynomial.X j : UniversalRing n))))) a
    · intro k
      change φij
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (MvPolynomial.isHomogeneous_X (ULift ℤ) i) (mul_comm _ _)
            (chartCoordinate j k)) =
        awayCoordinateEvaluation v j hj (chartCoordinate j k)
      unfold chartCoordinate
      rw [HomogeneousLocalization.awayMap_mk, awayHomogeneousEvaluation_mk (k := 1)
        (hr := by simpa [mul_comm] using
          (SetLike.mul_mem_graded (A := UniversalGrading n)
            (MvPolynomial.isHomogeneous_X (ULift ℤ) k)
            (MvPolynomial.isHomogeneous_X (ULift ℤ) i))),
        awayCoordinateEvaluation_mk (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) k)]
      simp only [map_mul, coordinateEvaluationHom_X]
      field_simp
      simp
  unfold chartIntegralProjAt
  rw [← hfi, ← hfj]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- 在坐标图中直接构造的点在坐标缩放后保持不变。 -/
lemma chartIntegralProjAt_smul {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) (hi : v i ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    chartIntegralProjAt (c • v) i (mul_ne_zero hc hi) = chartIntegralProjAt v i hi := by
  unfold chartIntegralProjAt
  rw [awayCoordinateEvaluation_smul v c hc i hi]

/-- 在包含该点且指标最小的标准坐标图中得到的射影点。 -/
noncomputable def chartIntegralProj {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    Spec ↧ℂ ⟶ Proj (UniversalGrading n) :=
  chartIntegralProjAt v (coordinateIndex v hv) (coordinateIndex_ne_zero v hv)

/-- 在选定坐标图中得到的构造在非零缩放下保持不变。 -/
lemma chartIntegralProj_smul {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (c : ℂ) (hc : c ≠ 0) :
    chartIntegralProj (c • v) (smul_ne_zero hc hv) = chartIntegralProj v hv := by
  let i := coordinateIndex v hv
  have hi : v i ≠ 0 := coordinateIndex_ne_zero v hv
  have hci : (c • v) i ≠ 0 := by simpa using mul_ne_zero hc hi
  calc
    chartIntegralProj (c • v) (smul_ne_zero hc hv) =
        chartIntegralProjAt (c • v) i hci :=
      chartIntegralProjAt_congr _ _ _ (coordinateIndex_smul v hv c hc)
    _ = chartIntegralProjAt v i hi := chartIntegralProjAt_smul v i hi c hc
    _ = chartIntegralProj v hv := rfl

/-- 在选定坐标图中的构造与在每个对应坐标非零的坐标图中求值一致。 -/
lemma chartIntegralProj_eq_chartIntegralProjAt {n : ℕ} (v : CoordinateSpace n)
    (hv : v ≠ 0) (i : Fin (n + 1)) (hi : v i ≠ 0) :
    chartIntegralProj v hv = chartIntegralProjAt v i hi :=
  chartIntegralProjAt_independent v (coordinateIndex v hv) i
    (coordinateIndex_ne_zero v hv) hi

/-- 齐次坐标环的无关理想包含在一次坐标所生成的
理想中。 -/
lemma irrelevant_le_span_coordinates (n : ℕ) :
    (HomogeneousIdeal.irrelevant (UniversalGrading n)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → UniversalRing n)) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro r hr
  simp only [Set.mem_iUnion] at hr
  obtain ⟨d, hd⟩ := hr
  obtain ⟨hd0, hr⟩ := hd
  have hrpow : r ∈
      Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → UniversalRing n)) ^ d := by
    rw [Ideal.span_pow_eq_map_homogeneousSubmodule]
    exact ⟨MvPolynomial.map MvPolynomial.C r, hr.map _, by simp⟩
  exact Ideal.pow_le_self hd0.ne' hrpow

/-- 标准坐标基本开集覆盖有限维射影空间的整系数
`Proj` 模型。 -/
lemma iSup_coordinateBasicOpen_eq_top (n : ℕ) :
    ⨆ i : Fin (n + 1),
      Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_span_coordinates n)

set_option backward.isDefEq.respectTransparency.types false in
set_option linter.style.haveILetI false in
/-- 整系数射影谱的每个复点在某个标准仿射坐标图中
都有齐次坐标。 -/
lemma exists_coordinates_of_integralProj {n : ℕ}
    (q : Spec ↧ℂ ⟶ Proj (UniversalGrading n)) :
    ∃ (i : Fin (n + 1)) (v : CoordinateSpace n) (_hv : v ≠ 0) (hi : v i ≠ 0),
      chartIntegralProjAt v i hi = q := by
  have hmem : q (IsLocalRing.closedPoint ℂ) ∈ (⊤ : (Proj (UniversalGrading n)).Opens) :=
    trivial
  rw [← iSup_coordinateBasicOpen_eq_top n,
    TopologicalSpace.Opens.mem_iSup] at hmem
  obtain ⟨i, hi⟩ := hmem
  let e := Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  have hRange : Set.range q ⊆ Set.range e := by
    change Set.range q ⊆ e.opensRange
    dsimp only [e]
    rw [Proj.opensRange_awayι]
    rintro _ ⟨x, rfl⟩
    obtain rfl := Subsingleton.elim x (IsLocalRing.closedPoint ℂ)
    exact hi
  obtain ⟨v, hv, hvi, hq⟩ := exists_coordinates_of_range_subset_chart q i hRange
  exact ⟨i, v, hv, hvi, hq⟩

/-- 整系数射影谱的每个复值点都可由非零
齐次坐标向量表示。 -/
lemma surjective_chartIntegralProj {n : ℕ} :
    Function.Surjective (fun v : {v : CoordinateSpace n // v ≠ 0} ↦
      chartIntegralProj v.1 v.2) := by
  intro q
  obtain ⟨i, v, hv, hi, hq⟩ := exists_coordinates_of_integralProj q
  refine ⟨⟨v, hv⟩, ?_⟩
  change chartIntegralProj v hv = q
  rw [chartIntegralProj_eq_chartIntegralProjAt v hv i hi, hq]

/-- 一组不全为零的齐次坐标定义射影空间概形的一个点，其基概形为
`Spec ℂ`。 -/
noncomputable def vectorToProjectiveSpace {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    Spec ↧ℂ ⟶ _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ) :=
  Limits.pullback.lift (𝟙 _) (chartIntegralProj v hv) (Subsingleton.elim _ _)

/-- 缩放齐次坐标不会改变所得的到射影空间的
态射。 -/
lemma vectorToProjectiveSpace_smul {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (c : ℂ) (hc : c ≠ 0) :
    vectorToProjectiveSpace (c • v) (smul_ne_zero hc hv) =
      vectorToProjectiveSpace v hv := by
  apply Limits.pullback.hom_ext
  · rw [vectorToProjectiveSpace, vectorToProjectiveSpace,
      Limits.pullback.lift_fst, Limits.pullback.lift_fst]
  · simp [vectorToProjectiveSpace, chartIntegralProj_smul v hv c hc]

@[simp]
lemma vectorToProjectiveSpace_toBase {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    vectorToProjectiveSpace v hv ≫
      _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) = 𝟙 _ :=
  Limits.pullback.lift_fst _ _ _

/-- 一组不全为零的齐次坐标定义射影空间概形的
一个复点。 -/
noncomputable def vectorToComplexPoint {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))) :=
  Over.homMk (vectorToProjectiveSpace v hv) (vectorToProjectiveSpace_toBase v hv)

/-- 缩放齐次坐标不会改变所得的复点。 -/
lemma vectorToComplexPoint_smul {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (c : ℂ) (hc : c ≠ 0) :
    vectorToComplexPoint (c • v) (smul_ne_zero hc hv) = vectorToComplexPoint v hv :=
  Over.OverMorphism.ext (vectorToProjectiveSpace_smul v hv c hc)

set_option backward.isDefEq.respectTransparency.types false in
/-- 射影空间概形的每个复点都可由非零
齐次坐标向量表示。 -/
lemma surjective_vectorToComplexPoint {n : ℕ} :
    Function.Surjective (fun v : {v : CoordinateSpace n // v ≠ 0} ↦
      vectorToComplexPoint v.1 v.2) := by
  intro z
  obtain ⟨v, hq⟩ := surjective_chartIntegralProj
    (z.left ≫ Limits.pullback.snd
      (Limits.terminal.from (Spec ↧ℂ))
      (Limits.terminal.from (Proj (UniversalGrading n))))
  refine ⟨v, ?_⟩
  apply Over.OverMorphism.ext
  change vectorToProjectiveSpace v.1 v.2 = z.left
  apply Limits.pullback.hom_ext
  · change vectorToProjectiveSpace v.1 v.2 ≫
      _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
        z.left ≫ _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)
    rw [vectorToProjectiveSpace_toBase]
    exact (Over.w z).symm
  · rw [vectorToProjectiveSpace, Limits.pullback.lift_snd]
    exact hq

/-- 对 `n ∈ ℕ`，此映射将 `ℂ^{n+1}` 中的一条复直线映为概形
`ℙ^n_ℂ` 上具有相应齐次坐标的复点。对非零代表元 `v`，
仿射坐标的求值公式为 `X_j/X_i = v_j/v_i`，所用坐标图满足 `v_i ≠ 0`。所得的点
不随 `v` 的缩放而改变。 -/
noncomputable def projectivizationToComplexPoint {n : ℕ} :
    Projectivization ℂ (CoordinateSpace n) →
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))) :=
  Projectivization.lift
    (fun v ↦ vectorToComplexPoint v.1 v.2)
    (fun a b c h ↦ by
      have hc : c ≠ 0 := by
        intro hc
        apply a.2
        rw [h, hc, zero_smul]
      simpa only [h] using vectorToComplexPoint_smul b.1 b.2 c hc)

@[simp]
lemma projectivizationToComplexPoint_mk {n : ℕ}
    (v : CoordinateSpace n) (hv : v ≠ 0) :
    projectivizationToComplexPoint (Projectivization.mk ℂ v hv) =
      vectorToComplexPoint v hv :=
  rfl

/-- 从线性空间的射影化到射影空间概形的复点空间的坐标映射
是满射。 -/
lemma surjective_projectivizationToComplexPoint {n : ℕ} :
    Function.Surjective (projectivizationToComplexPoint (n := n)) := by
  intro z
  obtain ⟨v, hz⟩ := surjective_vectorToComplexPoint z
  exact ⟨Projectivization.mk ℂ v.1 v.2, hz⟩

noncomputable def chartPolynomialEvaluationHom {n : ℕ} (i : Fin (n + 1)) :
    UniversalRing n →+* MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ).comp
      ((algebraMap ℤ ℂ).comp ULift.ringEquiv.toRingHom))
    (fun j ↦ if j = i then 1 else MvPolynomial.X j)

@[simp]
lemma chartPolynomialEvaluationHom_X_self {n : ℕ} (i : Fin (n + 1)) :
    chartPolynomialEvaluationHom i (MvPolynomial.X i) = 1 := by
  simp [chartPolynomialEvaluationHom]

noncomputable def chartAwayPolynomialHom {n : ℕ} (i : Fin (n + 1)) :
    HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i) →+*
      MvPolynomial (Fin (n + 1)) ℂ :=
  (Localization.awayLift
    (chartPolynomialEvaluationHom i) (MvPolynomial.X i) (by
      rw [chartPolynomialEvaluationHom_X_self]
      exact isUnit_one)).comp
    (algebraMap
      (HomogeneousLocalization.Away (UniversalGrading n) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i)))

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma chartAwayPolynomialHom_chartCoordinate {n : ℕ} (i j : Fin (n + 1)) :
    chartAwayPolynomialHom i (chartCoordinate i j) =
      if j = i then 1 else MvPolynomial.X j := by
  simp only [chartAwayPolynomialHom, RingHom.coe_comp, Function.comp_apply]
  change (Localization.awayLift (chartPolynomialEvaluationHom i) (MvPolynomial.X i) _)
    (Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (chartPolynomialEvaluationHom i) (MvPolynomial.X i)
    (MvPolynomial.X j) 1]
  simp [chartPolynomialEvaluationHom]
  simp

noncomputable def chartAffineToProj {n : ℕ} (i : Fin (n + 1)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ⟶ Proj (UniversalGrading n) :=
  (AffineSpace.SpecIso (Fin (n + 1)) ↧ℂ).hom ≫
    Spec.map (CommRingCat.ofHom (chartAwayPolynomialHom i)) ≫
    Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one

noncomputable def chartAffineToProjectiveSpace {n : ℕ} (i : Fin (n + 1)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ⟶
      _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace (Fin (n + 1)) (Spec ↧ℂ) :=
  Limits.pullback.lift
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)
    (chartAffineToProj i) (Subsingleton.elim _ _)

@[reassoc]
lemma chartAffineToProjectiveSpace_over {n : ℕ} (i : Fin (n + 1)) :
    chartAffineToProjectiveSpace i ≫
      _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ :=
  Limits.pullback.lift_fst _ _ _

@[reassoc]
lemma chartAffineToProjectiveSpace_toProj {n : ℕ} (i : Fin (n + 1)) :
    chartAffineToProjectiveSpace i ≫
      Limits.pullback.snd
        (Limits.terminal.from (Spec ↧ℂ))
        (Limits.terminal.from (Proj (UniversalGrading n))) =
    chartAffineToProj i :=
  Limits.pullback.lift_snd _ _ _

noncomputable def chartAffineComplexPointMap {n : ℕ} (i : Fin (n + 1)) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)) →
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (Over.homMk (chartAffineToProjectiveSpace i)
    (chartAffineToProjectiveSpace_over i))

lemma continuous_chartAffineComplexPointMap {n : ℕ} (i : Fin (n + 1)) :
    @Continuous
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (chartAffineComplexPointMap i) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.continuous_map _

/-- 第 `i` 个标准坐标图中与给定向量相应的仿射比值坐标。 -/
noncomputable def vectorChartRatios {n : ℕ} (i : Fin (n + 1))
    (v : {v : CoordinateSpace n // v i ≠ 0}) : CoordinateSpace n :=
  (v.1 i)⁻¹ • v.1

lemma continuous_vectorChartRatios {n : ℕ} (i : Fin (n + 1)) :
    Continuous (vectorChartRatios (n := n) i) := by
  apply continuous_pi
  intro j
  have hci : Continuous (fun v : {v : CoordinateSpace n // v i ≠ 0} ↦ v.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hcj : Continuous (fun v : {v : CoordinateSpace n // v i ≠ 0} ↦ v.1 j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact (hci.inv₀ (fun v ↦ v.property)).mul hcj

noncomputable def vectorChartToAffinePoint {n : ℕ} (i : Fin (n + 1)) :
    {v : CoordinateSpace n // v i ≠ 0} →
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv (Fin (n + 1))).symm ∘ vectorChartRatios i

lemma continuous_vectorChartToAffinePoint {n : ℕ} (i : Fin (n + 1)) :
    @Continuous {v : CoordinateSpace n // v i ≠ 0}
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)))
      inferInstance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (vectorChartToAffinePoint i) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceHomeomorph (Fin (n + 1))).symm.continuous.comp
    (continuous_vectorChartRatios i)

lemma continuous_chartVectorToComplexPoint {n : ℕ} (i : Fin (n + 1)) :
    @Continuous {v : CoordinateSpace n // v i ≠ 0}
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
      inferInstance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (chartAffineComplexPointMap i ∘ vectorChartToAffinePoint i) := by
  exact (continuous_chartAffineComplexPointMap i).comp
    (continuous_vectorChartToAffinePoint i)

lemma specPreimage_apply {R : CommRingCat} (f : Spec ↧ℂ ⟶ Spec R) (r : R) :
    (Spec.preimage f).hom r =
      (Scheme.ΓSpecIso ↧ℂ).hom
        (f.appTop ((Scheme.ΓSpecIso R).inv r)) := by
  have h := Scheme.ΓSpecIso_naturality (Spec.preimage f)
  have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
    ((Scheme.ΓSpecIso R).inv r)
  simpa using h'.symm

set_option backward.isDefEq.respectTransparency.types false in
lemma vectorChartToAffinePoint_comp_SpecIso {n : ℕ} (i : Fin (n + 1))
    (v : {v : CoordinateSpace n // v i ≠ 0}) :
    (vectorChartToAffinePoint i v).left ≫
        (AffineSpace.SpecIso (Fin (n + 1)) ↧ℂ).hom =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (RingHom.id ℂ) (vectorChartRatios i v))) := by
  rw [← Spec.map_preimage ((vectorChartToAffinePoint i v).left ≫
    (AffineSpace.SpecIso (Fin (n + 1)) ↧ℂ).hom)]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [specPreimage_apply]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.SpecIso_hom_appTop_C]
    change (Scheme.ΓSpecIso ↧ℂ).hom
      ((((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ).appTop ≫
        (vectorChartToAffinePoint i v).left.appTop))
          ((Scheme.ΓSpecIso ↧ℂ).inv c)) = _
    rw [← Scheme.Hom.comp_appTop, show (vectorChartToAffinePoint i v).left ≫
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ) = 𝟙 _ from
        Over.w (vectorChartToAffinePoint i v)]
    simp
  · intro j
    rw [specPreimage_apply]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.SpecIso_hom_appTop_X]
    change (Scheme.ΓSpecIso ↧ℂ).hom
      ((vectorChartToAffinePoint i v).left.appTop
        (AffineSpace.coord (Spec ↧ℂ) j)) = _
    simp [vectorChartToAffinePoint, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv]

set_option backward.isDefEq.respectTransparency.types false in
lemma chartAwayPolynomialHom_evaluate_ratios {n : ℕ} (i : Fin (n + 1))
    (v : {v : CoordinateSpace n // v i ≠ 0}) :
    (MvPolynomial.eval₂Hom (RingHom.id ℂ) (vectorChartRatios i v)).comp
        (chartAwayPolynomialHom i) =
      awayCoordinateEvaluation v.1 i v.2 := by
  apply awayRingHom_ext i
  · intro a
    exact DFunLike.congr_fun (degreeZero_ringHom_unique
      (((MvPolynomial.eval₂Hom (RingHom.id ℂ) (vectorChartRatios i v)).comp
        (chartAwayPolynomialHom i)).comp
          (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
            (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))
      ((awayCoordinateEvaluation v.1 i v.2).comp
        (HomogeneousLocalization.fromZeroRingHom (UniversalGrading n)
          (Submonoid.powers (MvPolynomial.X i : UniversalRing n))))) a
  · intro j
    rw [RingHom.comp_apply, chartAwayPolynomialHom_chartCoordinate]
    change _ = awayCoordinateEvaluation v.1 i v.2
      (HomogeneousLocalization.Away.mk (UniversalGrading n)
        (MvPolynomial.isHomogeneous_X _ i) 1 (MvPolynomial.X j) _)
    rw [awayCoordinateEvaluation_mk
      (hr := MvPolynomial.isHomogeneous_X (ULift ℤ) j)]
    simp only [coordinateEvaluationHom_X]
    by_cases hji : j = i
    · subst j
      simp [vectorChartRatios, v.2]
    · simp [hji, vectorChartRatios]
      ring

set_option backward.isDefEq.respectTransparency.types false in
lemma vectorChartToAffinePoint_comp_chartAffineToProj {n : ℕ} (i : Fin (n + 1))
    (v : {v : CoordinateSpace n // v i ≠ 0}) :
    (vectorChartToAffinePoint i v).left ≫ chartAffineToProj i =
      chartIntegralProjAt v.1 i v.2 := by
  unfold chartAffineToProj chartIntegralProjAt
  rw [← Category.assoc, vectorChartToAffinePoint_comp_SpecIso, ← Category.assoc,
    ← Spec.map_comp, show CommRingCat.ofHom (chartAwayPolynomialHom i) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (RingHom.id ℂ) (vectorChartRatios i v)) =
      CommRingCat.ofHom (awayCoordinateEvaluation v.1 i v.2) from
    CommRingCat.hom_ext (chartAwayPolynomialHom_evaluate_ratios i v)]

lemma vector_ne_zero_of_coordinate {n : ℕ} (v : CoordinateSpace n)
    (i : Fin (n + 1)) (hi : v i ≠ 0) : v ≠ 0 :=
  fun h ↦ hi (congrFun h i)

@[reassoc]
lemma vectorToProjectiveSpace_toProj {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0) :
    vectorToProjectiveSpace v hv ≫
      Limits.pullback.snd
        (Limits.terminal.from (Spec ↧ℂ))
        (Limits.terminal.from (Proj (UniversalGrading n))) =
    chartIntegralProj v hv :=
  Limits.pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma chartVectorToComplexPoint_eq {n : ℕ} (i : Fin (n + 1))
    (v : {v : CoordinateSpace n // v i ≠ 0}) :
    chartAffineComplexPointMap i (vectorChartToAffinePoint i v) =
      vectorToComplexPoint v.1 (vector_ne_zero_of_coordinate v.1 i v.2) := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change ((vectorChartToAffinePoint i v).left ≫ chartAffineToProjectiveSpace i) ≫
      _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
      vectorToProjectiveSpace v.1 (vector_ne_zero_of_coordinate v.1 i v.2) ≫
        _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)
    calc
      _ = (vectorChartToAffinePoint i v).left ≫
          (chartAffineToProjectiveSpace i ≫
            _root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)) :=
        Category.assoc _ _ _
      _ = (vectorChartToAffinePoint i v).left ≫
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ) := by
        rw [chartAffineToProjectiveSpace_over]
      _ = 𝟙 _ := Over.w (vectorChartToAffinePoint i v)
      _ = _ := (vectorToProjectiveSpace_toBase _ _).symm
  · calc
      _ = (vectorChartToAffinePoint i v).left ≫
          (chartAffineToProjectiveSpace i ≫ Limits.pullback.snd
            (Limits.terminal.from (Spec ↧ℂ))
            (Limits.terminal.from (Proj (UniversalGrading n)))) :=
        Category.assoc _ _ _
      _ = (vectorChartToAffinePoint i v).left ≫ chartAffineToProj i := by
        rw [chartAffineToProjectiveSpace_toProj]
      _ = chartIntegralProjAt v.1 i v.2 :=
        vectorChartToAffinePoint_comp_chartAffineToProj i v
      _ = chartIntegralProj v.1 (vector_ne_zero_of_coordinate v.1 i v.2) :=
        (chartIntegralProj_eq_chartIntegralProjAt v.1
          (vector_ne_zero_of_coordinate v.1 i v.2) i v.2).symm
      _ = _ := (vectorToProjectiveSpace_toProj _ _).symm

/-- 第 `i` 个坐标非零的非零向量。 -/
def nonzeroVectorChart {n : ℕ} (i : Fin (n + 1)) :
    Set {v : CoordinateSpace n // v ≠ 0} :=
  {v | v.1 i ≠ 0}

/-- 在标准坐标图中，向量整体非零的证明是多余的，可将其忘掉。 -/
def toVectorChart {n : ℕ} (i : Fin (n + 1))
    (v : nonzeroVectorChart i) : {v : CoordinateSpace n // v i ≠ 0} :=
  ⟨v.1.1, v.2⟩

lemma continuous_toVectorChart {n : ℕ} (i : Fin (n + 1)) :
    Continuous (toVectorChart i) :=
  continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _

lemma isOpen_nonzeroVectorChart {n : ℕ} (i : Fin (n + 1)) :
    IsOpen (nonzeroVectorChart i) :=
  isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)

lemma iUnion_nonzeroVectorChart {n : ℕ} :
    ⋃ i : Fin (n + 1), nonzeroVectorChart i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  rw [Set.mem_iUnion]
  by_contra h
  apply v.2
  funext i
  by_contra hi
  exact h ⟨i, hi⟩

lemma continuousOn_vectorToComplexPoint_chart {n : ℕ} (i : Fin (n + 1)) :
    @ContinuousOn {v : CoordinateSpace n // v ≠ 0}
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
      inferInstance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (fun v ↦ vectorToComplexPoint v.1 v.2) (nonzeroVectorChart i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (continuous_chartVectorToComplexPoint i).comp
    (continuous_toVectorChart i)
  exact h.congr fun v ↦ chartVectorToComplexPoint_eq i (toVectorChart i v)

lemma continuous_vectorToComplexPoint {n : ℕ} :
    @Continuous {v : CoordinateSpace n // v ≠ 0}
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
      inferInstance _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (fun v ↦ vectorToComplexPoint v.1 v.2) := by
  apply continuous_of_continuousOn_iUnion_of_isOpen
    (continuousOn_vectorToComplexPoint_chart (n := n))
    (isOpen_nonzeroVectorChart (n := n))
    iUnion_nonzeroVectorChart

lemma continuous_projectivizationToComplexPoint {n : ℕ} :
    @Continuous (Projectivization ℂ (CoordinateSpace n))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
      (instTopologicalSpace n) _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      projectivizationToComplexPoint := by
  apply Continuous.quotient_lift
  exact continuous_vectorToComplexPoint

/-- 有限维复射影空间概形在解析拓扑下是紧的。 -/
noncomputable instance instCompactSpaceProjectiveSpaceComplexPoint (n : ℕ) :
    CompactSpace
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)))) := by
  constructor
  rw [← (surjective_projectivizationToComplexPoint (n := n)).range_eq]
  exact isCompact_range continuous_projectivizationToComplexPoint

end ComplexProjectiveSpace

end

end

end OAI.AlgebraicGeometry.ComplexPoint.Projective
