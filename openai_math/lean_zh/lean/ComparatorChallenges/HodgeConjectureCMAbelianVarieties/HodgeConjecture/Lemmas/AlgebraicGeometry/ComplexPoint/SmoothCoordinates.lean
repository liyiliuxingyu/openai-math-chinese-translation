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
import HodgeConjecture.Mathlib.AlgebraicGeometry.Over.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Etale
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import Mathlib.AlgebraicGeometry.Morphisms.Etale

import HodgeConjecture.Mathlib.CategoryTheory.ConcreteCategory.Notation

namespace OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates

open _root_.AlgebraicGeometry

/-!
# 光滑复概形上的局部坐标

`ℂ` 上光滑概形的每个点都有一个仿射邻域，并有从该邻域到某个
有限维仿射空间的平展映射。本文件由代数光滑性构造这样的坐标，
证明该映射是 `Spec ℂ` 上的态射，并给出由此得到的
相应解析开集上的连续复值坐标元组。
-/

section

open _root_.CategoryTheory _root_.Topology Filter

section

open _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom
open _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom

noncomputable section

attribute [local instance] _root_.OAI.AlgebraicGeometry.Over.Basic.overSpecAlgebra

@[reassoc]
lemma Scheme.Opens.ι_appTop_topIso_hom {Y : Scheme} (U : Y.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      Y.presheaf.map (homOfLE (show U ≤ (⊤ : Y.Opens) from le_top)).op := by
  let a : Opposite.op (⊤ : Y.Opens) ⟶ Opposite.op (U.ι ''ᵁ ⊤) :=
    (homOfLE (show U.ι ''ᵁ ⊤ ≤ (⊤ : Y.Opens) from le_top)).op
  let b : Opposite.op (U.ι ''ᵁ ⊤) ⟶ Opposite.op U :=
    (eqToHom U.ι_image_top.symm).op
  let c : Opposite.op (⊤ : Y.Opens) ⟶ Opposite.op U :=
    (homOfLE (show U ≤ (⊤ : Y.Opens) from le_top)).op
  change Y.presheaf.map a ≫ Y.presheaf.map b = Y.presheaf.map c
  rw [← Y.presheaf.map_comp]
  exact congrArg Y.presheaf.map (Subsingleton.elim (a ≫ b) c)

section SchemeStructure

variable {Y : Scheme} (f : Y ⟶ Spec ↧ℂ)

lemma Smooth.exists_affine_isStandardSmooth [Smooth f] (x : Y) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      (f.appLE ⊤ V (by simp)).hom.IsStandardSmooth := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  have hUtop : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [show y = f x from Subsingleton.elim _ _]
    exact e hxV
  subst U
  exact ⟨V, hV, hxV, hf⟩

variable (X : Over (Spec ↧ℂ))

lemma SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
    {d : ℕ} [SmoothOfRelativeDimension d f] (x : Y) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      (f.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  have hUtop : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [show y = f x from Subsingleton.elim _ _]
    exact e hxV
  subst U
  exact ⟨V, hV, hxV, hf⟩

lemma algebraMap_isStandardSmoothOfRelativeDimension {d : ℕ} {V : X.left.Opens}
    (h : (X.hom.appLE ⊤ V (by simp)).hom.IsStandardSmoothOfRelativeDimension d) :
    (algebraMap ℂ Γ(X.left, V)).IsStandardSmoothOfRelativeDimension d := by
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso ↧ℂ).symm.commRingCatIsoToRingEquiv h

end SchemeStructure

variable (X : Over (Spec ↧ℂ))

/-- 光滑复概形上一点附近具有指定相对维数的
平展代数坐标。 -/
structure LocalEtaleCoordinates (d : ℕ) [SmoothOfRelativeDimension d X.hom] (x : X.left) where
  /-- 一个仿射开邻域。 -/
  neighborhood : X.left.Opens
  /-- 该邻域是仿射的。 -/
  isAffine : IsAffineOpen neighborhood
  /-- 所选的点属于该邻域。 -/
  mem : x ∈ neighborhood
  /-- 复数域上的平展坐标同态。 -/
  coordinateAlgHom : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Γ(X.left, neighborhood)
  /-- 坐标同态是平展的。 -/
  etale : coordinateAlgHom.toRingHom.Etale

/-- 相对维数为 `d` 的光滑性保证每个点附近
都有 `d` 个平展代数坐标。 -/
lemma nonempty_localEtaleCoordinates (d : ℕ) [SmoothOfRelativeDimension d X.hom] (x : X.left) :
    Nonempty (_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates X d x) := by
  obtain ⟨V, hV, hxV, hf⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension (d := d) X.hom x
  have hf' := algebraMap_isStandardSmoothOfRelativeDimension (d := d) X hf
  obtain ⟨g, hC, hg⟩ := hf'.exists_etale_mvPolynomial
  let g' : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Γ(X.left, V) :=
    { toRingHom := g
      commutes' := fun c ↦ DFunLike.congr_fun hC c }
  exact ⟨⟨V, hV, hxV, g', hg⟩⟩

/-- 选定由给定相对维数的光滑性构造的
`d` 个平展代数坐标。 -/
def localEtaleCoordinates (d : ℕ) [SmoothOfRelativeDimension d X.hom] (x : X.left) :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates X d x :=
  Classical.choice (nonempty_localEtaleCoordinates X d x)

namespace LocalEtaleCoordinates

variable {X} {d : ℕ} [SmoothOfRelativeDimension d X.hom] {x : X.left}
  (D : _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates X d x)

/-- 将开集上的截面与相应开子概形的整体截面等同后得到的坐标环映射。 -/
def coordinateRingHomOnOpen :
    MvPolynomial (Fin d) ℂ →+* Γ(D.neighborhood.toScheme, ⊤) :=
  D.neighborhood.topIso.inv.hom.comp D.coordinateAlgHom.toRingHom

lemma coordinateRingHomOnOpen_etale : D.coordinateRingHomOnOpen.Etale := by
  exact RingHom.Etale.respectsIso.1 D.coordinateAlgHom.toRingHom
    D.neighborhood.topIso.symm.commRingCatIsoToRingEquiv D.etale

lemma C_comp_coordinateRingHomOnOpen :
    CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom D.coordinateRingHomOnOpen =
      (Scheme.ΓSpecIso ↧ℂ).inv ≫ (D.neighborhood.ι ≫ X.hom).appTop := by
  apply (cancel_mono D.neighborhood.topIso.hom).mp
  change (((CommRingCat.ofHom MvPolynomial.C) ≫
      CommRingCat.ofHom D.coordinateAlgHom.toRingHom) ≫ D.neighborhood.topIso.inv) ≫
        D.neighborhood.topIso.hom =
    ((Scheme.ΓSpecIso ↧ℂ).inv ≫
      (D.neighborhood.ι ≫ X.hom).appTop) ≫ D.neighborhood.topIso.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Scheme.Hom.comp_appTop, Category.assoc]
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.Scheme.Opens.ι_appTop_topIso_hom]
  exact congrArg CommRingCat.ofHom D.coordinateAlgHom.comp_algebraMap

/-- 由平展坐标定义的概形态射。 -/
def toAffineSpace : D.neighborhood.toScheme ⟶
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin d) :=
  D.neighborhood.toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom D.coordinateRingHomOnOpen) ≫
      (AffineSpace.SpecIso (Fin d) ↧ℂ).inv

/-- 平展坐标态射与到 `Spec ℂ` 的结构态射相容。 -/
lemma toAffineSpace_over :
    D.toAffineSpace ≫
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin d) ↘ Spec ↧ℂ) =
      D.neighborhood.ι ≫ X.hom := by
  simp only [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.toAffineSpace, Category.assoc, AffineSpace.SpecIso_inv_over]
  let φ : ↧ℂ ⟶ Γ(D.neighborhood.toScheme, ⊤) :=
    CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom D.coordinateRingHomOnOpen
  have hSpec : Spec.map (CommRingCat.ofHom D.coordinateRingHomOnOpen) ≫
      Spec.map (CommRingCat.ofHom MvPolynomial.C) = Spec.map φ := by
    rw [← Spec.map_comp]
    rfl
  refine (congrArg (fun q ↦ D.neighborhood.toScheme.toSpecΓ ≫ q) hSpec).trans ?_
  apply ext_to_Spec
  exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ).trans
    D.C_comp_coordinateRingHomOnOpen

/-- 将平展坐标态射封装为复数域上的态射。 -/
abbrev toAffineSpaceOver :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood ⟶
      Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin d) ↘ Spec ↧ℂ) :=
  Over.homMk D.toAffineSpace D.toAffineSpace_over

/-- 平展坐标态射在复点集上诱导的映射。 -/
def pointMap :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) →
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.complexAffineSpace (Fin d) ↘ Spec ↧ℂ)) :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map D.toAffineSpaceOver

/-- 解析邻域上的通常复值坐标元组。 -/
def analyticCoordinates :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) →
      Fin d → ℂ :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv (Fin d) ∘ D.pointMap

/-- 将平展坐标写在环境概形复点集的相应开子集上。 -/
def ambientAnalyticCoordinates :
    {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood} →
      Fin d → ℂ :=
  D.analyticCoordinates ∘ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openEquiv X D.neighborhood).symm

noncomputable local instance coordinateRingAlgebra :
    Algebra (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d)
      Γ(D.neighborhood.toScheme, ⊤) :=
  D.coordinateRingHomOnOpen.toAlgebra

noncomputable local instance coordinateRingComplexAlgebra :
    Algebra ℂ Γ(D.neighborhood.toScheme, ⊤) :=
  (D.coordinateRingHomOnOpen.comp MvPolynomial.C).toAlgebra

noncomputable local instance coordinateRingScalarTower :
    IsScalarTower ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d)
      Γ(D.neighborhood.toScheme, ⊤) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

noncomputable local instance coordinateRingEtale :
    Algebra.Etale (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d)
      Γ(D.neighborhood.toScheme, ⊤) :=
  RingHom.etale_algebraMap.mp D.coordinateRingHomOnOpen_etale

/-- 从仿射邻域到其整体截面环的谱的典范映射与到复数域的谱的
结构态射相容。 -/
lemma toSpecΓ_over :
    D.neighborhood.toScheme.toSpecΓ ≫
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap Γ(D.neighborhood.toScheme, ⊤) =
      D.neighborhood.ι ≫ X.hom := by
  let φ : ↧ℂ ⟶ Γ(D.neighborhood.toScheme, ⊤) :=
    CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom D.coordinateRingHomOnOpen
  apply ext_to_Spec
  exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ).trans
    D.C_comp_coordinateRingHomOnOpen

/-- 仿射邻域的复点空间与其整体截面环的谱的
复点空间同胚。 -/
def affineSpecPointHomeomorph :
    @Homeomorph
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood))
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (Over.mk (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap Γ(D.neighborhood.toScheme, ⊤))))
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology :=
  letI : IsAffine D.neighborhood.toScheme := D.isAffine
  let e := asIso D.neighborhood.toScheme.toSpecΓ
  have he : e.hom ≫ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap Γ(D.neighborhood.toScheme, ⊤) =
      D.neighborhood.ι ≫ X.hom := by
    change D.neighborhood.toScheme.toSpecΓ ≫
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecStructureMap Γ(D.neighborhood.toScheme, ⊤) = _
    exact D.toSpecΓ_over
  _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isoMapHomeomorph (Over.isoMk e he)

lemma affineSpecPointHomeomorph_apply
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood)) :
    D.affineSpecPointHomeomorph z =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (Over.homMk D.neighborhood.toScheme.toSpecΓ D.toSpecΓ_over) z := rfl

/-- 将仿射邻域的复点视为其坐标环上的
复值代数同态。 -/
def pointAlgHomHomeomorph :
    @Homeomorph
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood))
      (Γ(D.neighborhood.toScheme, ⊤) →ₐ[ℂ] ℂ)
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.analyticTopology
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineAlgebraHomTopology Γ(D.neighborhood.toScheme, ⊤)) :=
  D.affineSpecPointHomeomorph.trans
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecHomeomorph Γ(D.neighborhood.toScheme, ⊤))

/-- 经仿射代数同态模型求值，等同于对该仿射邻域上的
相应整体截面求值。 -/
lemma pointAlgHomHomeomorph_apply
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood))
    (r : Γ(D.neighborhood.toScheme, ⊤)) :
    D.pointAlgHomHomeomorph z r = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ r z := by
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv Γ(D.neighborhood.toScheme, ⊤)
      (D.affineSpecPointHomeomorph z) r = _
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv_apply, affineSpecPointHomeomorph_apply, _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_map]
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤
      (D.neighborhood.toScheme.toSpecΓ.appTop
        ((Scheme.ΓSpecIso ↧Γ(D.neighborhood.toScheme, ⊤)).inv r)) z = _
  rw [Scheme.toSpecΓ_appTop]
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso ↧Γ(D.neighborhood.toScheme, ⊤)).inv_hom_id) r
  exact congrArg (fun s ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ s z) h

/-- 通过仿射坐标环及其平展坐标所给出的多项式子代数
重构的解析坐标映射。 -/
def algebraicCoordinates :
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) →
      Fin d → ℂ :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph d ∘
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleBaseAlgHom Γ(D.neighborhood.toScheme, ⊤) ∘
      D.pointAlgHomHomeomorph

/-- 用环论重构的坐标与由到仿射空间的概形态射
直接诱导的坐标一致。 -/
lemma algebraicCoordinates_eq_analyticCoordinates :
    D.algebraicCoordinates = D.analyticCoordinates := by
  let g : _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d →ₐ[ℂ]
      Γ(D.neighborhood.toScheme, ⊤) :=
    IsScalarTower.toAlgHom ℂ (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d)
      Γ(D.neighborhood.toScheme, ⊤)
  funext z
  calc
    D.algebraicCoordinates z =
        _root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.mvPolynomialAlgHomHomeomorph d
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv (_root_.OAI.AlgebraicGeometry.ComplexPoint.StandardEtale.ComplexAlgHom.complexPolynomialRing d)
            (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecComplexPointMap g (D.affineSpecPointHomeomorph z))) := by
      rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecEquiv_affineSpecComplexPointMap]
      rfl
    _ = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv (Fin d)
          (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.polynomialSpecToAffineSpacePointMap (n := d)
            (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpecComplexPointMap g (D.affineSpecPointHomeomorph z))) :=
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.affineSpaceEquiv_polynomialSpecToAffineSpacePointMap _).symm
    _ = D.analyticCoordinates z := by
      unfold _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.analyticCoordinates
      congr 1

/-- 每个解析坐标都由仿射邻域上相应的整体正则函数
求值得到。 -/
lemma analyticCoordinates_apply_eq_evaluate
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood)) (i : Fin d) :
    D.analyticCoordinates z i =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ (D.coordinateRingHomOnOpen (MvPolynomial.X i)) z := by
  rw [← D.algebraicCoordinates_eq_analyticCoordinates]
  exact D.pointAlgHomHomeomorph_apply z _

/-- 所选坐标截面自然表示在其上的环境开集。 -/
abbrev ambientCoordinateOpen : X.left.Opens := D.neighborhood.ι ''ᵁ (⊤ : D.neighborhood.toScheme.Opens)

/-- 将坐标函数从仿射开子概形传递到环境概形的
一个开集上。 -/
def ambientCoordinateSection (i : Fin d) : Γ(X.left, D.ambientCoordinateOpen) :=
  (D.neighborhood.ι.appIso ⊤).inv
    (D.coordinateRingHomOnOpen (MvPolynomial.X i))

/-- 环境空间的解析坐标由相应的正则截面传递后求值得到。 -/
lemma ambientAnalyticCoordinates_apply_eq_evaluate
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood}) (i : Fin d) :
    D.ambientAnalyticCoordinates z i =
      _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate D.ambientCoordinateOpen (D.ambientCoordinateSection i) z.1 := by
  let z' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm z
  calc
    D.ambientAnalyticCoordinates z i = D.analyticCoordinates z' i := rfl
    _ = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤
        (D.coordinateRingHomOnOpen (MvPolynomial.X i)) z' :=
      D.analyticCoordinates_apply_eq_evaluate z' i
    _ = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate D.ambientCoordinateOpen
        (D.ambientCoordinateSection i) (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X D.neighborhood) z') :=
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.evaluate_openEquiv X D.neighborhood
        (D.coordinateRingHomOnOpen (MvPolynomial.X i)) z').symm
    _ = _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate D.ambientCoordinateOpen (D.ambientCoordinateSection i) z.1 := by
      congr 2
      exact congrArg Subtype.val
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).apply_symm_apply z)

/-- 设 `X` 为相对维数为 `d` 的 `ℂ` 上光滑概形。选取仿射开集 `W ⊆ X` 及平展
坐标映射 `W → 𝔸^d_ℂ`。给定 `z ∈ W(ℂ)`，这里从 `W(ℂ)` 到 `ℂ^d` 的局部同胚是
在 `z` 附近诱导的坐标映射，其局部逆由平展投影坐标图给出。 -/
noncomputable def ambientProjectionChart
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood}) :
    OpenPartialHomeomorph
      {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood} (Fin d → ℂ) :=
  let z' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm z
  let u := D.pointAlgHomHomeomorph z'
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm.toOpenPartialHomeomorph |>.trans
    D.pointAlgHomHomeomorph.toOpenPartialHomeomorph |>.trans
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart (n := d) Γ(D.neighborhood.toScheme, ⊤) u)

lemma mem_ambientProjectionChart_source
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood}) :
    z ∈ (D.ambientProjectionChart z).source := by
  let z' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm z
  let u := D.pointAlgHomHomeomorph z'
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.ambientProjectionChart, OpenPartialHomeomorph.trans_source]
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    simp
  · change u ∈
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart (n := d)
        Γ(D.neighborhood.toScheme, ⊤) u).source
    exact _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.mem_etaleAlgHomProjectionChart_source
      (n := d) Γ(D.neighborhood.toScheme, ⊤) u

lemma ambientProjectionChart_apply_of_mem
    (z y : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood})
    (hy : y ∈ (D.ambientProjectionChart z).source) :
    D.ambientProjectionChart z y = D.ambientAnalyticCoordinates y := by
  let z' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm z
  let u := D.pointAlgHomHomeomorph z'
  rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.ambientProjectionChart, OpenPartialHomeomorph.trans_source] at hy
  have hu := hy.2
  have hu' : D.pointAlgHomHomeomorph
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm y) ∈
        (_root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart (n := d)
          Γ(D.neighborhood.toScheme, ⊤) u).source := by
    simpa only [Set.mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Homeomorph.toOpenPartialHomeomorph_apply] using hu
  change _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart (n := d)
      Γ(D.neighborhood.toScheme, ⊤) u
        (D.pointAlgHomHomeomorph
          ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm y)) = _
  have hcoord := _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart_apply_of_mem (n := d)
    Γ(D.neighborhood.toScheme, ⊤) u
      (D.pointAlgHomHomeomorph
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm y)) hu'
  rw [hcoord]
  change D.algebraicCoordinates
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm y) =
    D.ambientAnalyticCoordinates y
  rw [D.algebraicCoordinates_eq_analyticCoordinates]
  rfl

/-- 正则函数的求值映射与显式给出的环境空间投影坐标图
的逆映射复合后是解析的。 -/
lemma analyticAt_ambientProjectionChart_symm_pointAlgHom_apply
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood})
    {w : Fin d → ℂ} (hw : w ∈ (D.ambientProjectionChart z).target)
    (r : Γ(D.neighborhood.toScheme, ⊤)) :
    AnalyticAt ℂ
      (fun v ↦ D.pointAlgHomHomeomorph
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
          ((D.ambientProjectionChart z).symm v)) r) w := by
  let z' := (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm z
  let u := D.pointAlgHomHomeomorph z'
  have hw' : w ∈
      (_root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.etaleAlgHomProjectionChart (n := d)
        Γ(D.neighborhood.toScheme, ⊤) u).target := by
    rw [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.ambientProjectionChart, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  have h := _root_.OAI.AlgebraicGeometry.ComplexPoint.Etale.ComplexAlgHom.analyticAt_etaleAlgHomProjectionChart_symm_apply
    (n := d) Γ(D.neighborhood.toScheme, ⊤) u hw' r
  apply h.congr
  filter_upwards with v
  simp only [_root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates.ambientProjectionChart, OpenPartialHomeomorph.coe_trans_symm,
    Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.symm_symm]
  rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- 仿射邻域上整体正则函数的求值映射与显式给出的投影坐标图
的逆映射复合后是解析的。 -/
lemma analyticAt_ambientProjectionChart_symm_evaluate_top
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood})
    {w : Fin d → ℂ} (hw : w ∈ (D.ambientProjectionChart z).target)
    (r : Γ(D.neighborhood.toScheme, ⊤)) :
    AnalyticAt ℂ
      (fun v ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ r
        ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
          ((D.ambientProjectionChart z).symm v))) w := by
  simpa only [D.pointAlgHomHomeomorph_apply] using
    D.analyticAt_ambientProjectionChart_symm_pointAlgHom_apply z hw r

/-- 对定义在逆坐标映射的像点附近的任意正则函数，沿该逆映射求值在相应点处是解析的。
证明时先将邻域缩小到仿射坐标邻域内的某个主开集，再将
限制后的截面写成整体截面的商。 -/
lemma analyticAt_ambientProjectionChart_symm_evaluate
    (z : {z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X // z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen D.neighborhood})
    {w : Fin d → ℂ} (hw : w ∈ (D.ambientProjectionChart z).target)
    (V : X.left.Opens) (s : Γ(X.left, V))
    (hV : ((D.ambientProjectionChart z).symm w).1 ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen V) :
    AnalyticAt ℂ
      (fun v ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate V s ((D.ambientProjectionChart z).symm v).1) w := by
  let Y := D.neighborhood.toScheme
  let W : Y.Opens := D.neighborhood.ι ⁻¹ᵁ V
  let : IsAffine Y :=
    show IsAffine D.neighborhood.toScheme from D.isAffine
  let y : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
      ((D.ambientProjectionChart z).symm w)
  have hymap : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X D.neighborhood) y =
      ((D.ambientProjectionChart z).symm w).1 := by
    exact congrArg Subtype.val
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).apply_symm_apply
        ((D.ambientProjectionChart z).symm w))
  have hyW : y ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen W := by
    apply (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_map_iff (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X D.neighborhood) y V).mp
    rwa [hymap]
  obtain ⟨g, hgW, hyg⟩ :=
    (isAffineOpen_top Y).exists_basicOpen_le
      (V := W) ⟨y.underlying, hyW⟩ trivial
  let sY : Γ(Y, W) := D.neighborhood.ι.app V s
  let t : Γ(Y, Y.basicOpen g) := Y.presheaf.map (homOfLE hgW).op sY
  let : IsAffine (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood).left :=
    inferInstanceAs (IsAffine Y)
  obtain ⟨k, a, hquot⟩ :=
    _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.exists_evaluate_affine_basicOpen_eq_div
      (X := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) g t
  have hyg' : y ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen (Y.basicOpen g) := hyg
  have hgzero : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ g y ≠ 0 :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
      (X := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) (U := ⊤) g y trivial).mp hyg'
  have ha := D.analyticAt_ambientProjectionChart_symm_evaluate_top z hw a
  have hg := D.analyticAt_ambientProjectionChart_symm_evaluate_top z hw g
  have hrat : AnalyticAt ℂ
      (fun v ↦ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ a
          ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
            ((D.ambientProjectionChart z).symm v)) /
        _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate ⊤ g
          ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
            ((D.ambientProjectionChart z).symm v)) ^ k) w :=
    ha.div (hg.pow k) (pow_ne_zero k hgzero)
  apply hrat.congr
  have hcontinuous : ContinuousAt
      (fun v ↦ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
        ((D.ambientProjectionChart z).symm v)) w :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm.continuous.continuousAt.comp
      ((D.ambientProjectionChart z).continuousAt_symm hw)
  have heventually :
      (fun v ↦ (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
        ((D.ambientProjectionChart z).symm v)) ⁻¹'
          _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen (Y.basicOpen g) ∈ 𝓝 w :=
    hcontinuous ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.isOpen_overOpen (X := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood)
      (Y.basicOpen g)).mem_nhds hyg')
  filter_upwards [heventually] with v hv
  let yv : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood) :=
    (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).symm
      ((D.ambientProjectionChart z).symm v)
  have hymapv : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X D.neighborhood) yv =
      ((D.ambientProjectionChart z).symm v).1 := by
    exact congrArg Subtype.val
      ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openHomeomorph X D.neighborhood).apply_symm_apply
        ((D.ambientProjectionChart z).symm v))
  have hmap := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_map (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openInclusion X D.neighborhood) V s yv
  rw [hymapv] at hmap
  have hres := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.evaluate_res (X := _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.openScheme X D.neighborhood)
    (U := W) (V := Y.basicOpen g) hgW sY yv hv
  exact ((hmap.trans hres).trans (hquot yv hv)).symm

end LocalEtaleCoordinates

/-- 在复点的底层概形点附近选定的具有指定相对维数的
平展坐标。 -/
def _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localEtaleCoordinates (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) : _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.LocalEtaleCoordinates X d z.underlying :=
  _root_.OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates.localEtaleCoordinates X d z.underlying

@[simp]
lemma _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.mem_localEtaleCoordinates (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (z : _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X) :
    z ∈ _root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.Point.overOpen ((_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localEtaleCoordinates X d z).neighborhood) :=
  (_root_.OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.localEtaleCoordinates X d z).mem

end

end

end

end OAI.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
