import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualLiftConormal
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Dual.CoefficientLiftNaturality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 对偶数上导子的系数映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualDerivationCoefficientMaps

noncomputable section

section

/-! 一个提升所给出的实际仿射概形映射按实际的对偶数系数映射
变换。这就把代数上的线性系数运算等同于概形映射
的具体预复合。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k B C : Type) [CommRing k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra B C] [IsScalarTower k B C]

theorem affineDualLiftSpaceEquiv_symm_spec (v : Dual.AlgebraLiftCoordinates.DualCoefficientLifts.Space C k B) :
    Spec.map (CommRingCat.ofHom v.val.hom) = ((DualLiftConormal.affineDualLiftSpaceEquiv k B C).symm v).val.left := by
  let f := (DualLiftConormal.affineDualLiftSpaceEquiv k B C).symm v
  have h : (OverMorphismAlgebra.affineOverMorphismAlgebra k (DualNumber C) B f.val).toRingHom = v.val.hom := by
    apply RingHom.ext
    intro b
    have hb := congrArg (fun w : Dual.AlgebraLiftCoordinates.DualCoefficientLifts.Space C k B => w.val.hom b)
      ((DualLiftConormal.affineDualLiftSpaceEquiv k B C).apply_symm_apply v)
    exact (DualLiftConormal.affineDualLiftSpaceEquiv_hom k B C f b).symm.trans hb
  rw [← h]
  exact OverMorphismAlgebra.affineOverMorphismAlgebra_spec k (DualNumber C) B f.val

variable (C' : Type) [CommRing C'] [Algebra k C'] [Algebra B C'] [IsScalarTower k B C']
    (q : C →ₐ[B] C')

theorem affineDualLiftSpaceEquiv_coefficient_map (v : Dual.AlgebraLiftCoordinates.DualCoefficientLifts.Space C k B) :
    AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (Dual.NumberCoefficients.dualNumberAlgMap (q.restrictScalars k)) ≫
        ((DualLiftConormal.affineDualLiftSpaceEquiv k B C).symm v).val =
      ((DualLiftConormal.affineDualLiftSpaceEquiv k B C').symm (Dual.CoefficientLiftNaturality.dualCoefficientLiftMap k B C C' q v)).val := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Dual.NumberCoefficients.dualNumberAlgMap (q.restrictScalars k)).toRingHom) ≫
      ((DualLiftConormal.affineDualLiftSpaceEquiv k B C).symm v).val.left =
    ((DualLiftConormal.affineDualLiftSpaceEquiv k B C').symm (Dual.CoefficientLiftNaturality.dualCoefficientLiftMap k B C C' q v)).val.left
  rw [← affineDualLiftSpaceEquiv_symm_spec, ← affineDualLiftSpaceEquiv_symm_spec, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun b => (Dual.CoefficientLiftNaturality.dualCoefficientLiftMap_hom k B C C' q v b).symm)

end

/-! 导子的实际仿射概形提升与指定的系数映射及其诱导的
导子之间的映射可交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

variable (k B C C' : Type) [CommRing k] [CommRing B] [CommRing C] [CommRing C']
    [Algebra k B] [Algebra k C] [Algebra k C'] [Algebra B C] [Algebra B C']
    [IsScalarTower k B C] [IsScalarTower k B C'] (q : C →ₐ[B] C')

theorem affineDualLiftDerivationEquiv_coefficient_map (d : Derivation k B C) :
    AlgebraAutomorphismNaturality.affineOverAlgHom k (DualNumber C) (DualNumber C') (Dual.NumberCoefficients.dualNumberAlgMap (q.restrictScalars k)) ≫
        ((DualLiftConormal.affineDualLiftDerivationEquiv k B C).symm d).val =
      ((DualLiftConormal.affineDualLiftDerivationEquiv k B C').symm (Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q d)).val := by
  let v := (Dual.AlgebraLiftCoordinates.DualCoefficientLifts.derivationEquiv C k B).symm d
  have hv : Dual.CoefficientLiftNaturality.dualCoefficientLiftMap k B C C' q v =
      (Dual.AlgebraLiftCoordinates.DualCoefficientLifts.derivationEquiv C' k B).symm (Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q d) := by
    change (Dual.AlgebraLiftCoordinates.DualCoefficientLifts.derivationEquiv C' k B).symm
      (Dual.CoefficientLiftNaturality.coefficientDerivationMap k B C C' q (Dual.AlgebraLiftCoordinates.DualCoefficientLifts.derivationEquiv C k B v)) = _
    rw [LinearEquiv.apply_symm_apply]
  have hc := affineDualLiftSpaceEquiv_coefficient_map k B C C' q v
  rw [hv] at hc
  exact hc

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.DualDerivationCoefficientMaps
