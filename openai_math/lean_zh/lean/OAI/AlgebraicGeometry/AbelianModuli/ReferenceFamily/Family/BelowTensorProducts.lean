import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.CommonOpenProductNaturality
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Affine.AlgebraSquare
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 限制到开子概形的张量积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.BelowTensorProducts

noncomputable section

section

/-! 在公共开集上构造的乘积坐标图与
仿射概形的限制映射本身可交换。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

variable (k R : Type) [Field k] [CommRing R] [Algebra k R] [Algebra R k]
    [IsScalarTower k R k] (X : Over (Spec (.of R))) [Smooth X.hom]

attribute [local irreducible] CommonOpenProducts.familyCommonOpenProductEquiv
attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver

theorem familyCommonOpenProduct_scheme_square {U V W : X.left.affineOpens}
    (t : U.1 ≤ V.1) (h : V.1 ≤ W.1) (d : Derivation k R k) :
    letI qD := BaseTangentTensorLifts.baseTangentDualAlgebra k R d
    letI : Module R (DualNumber k) := qD.toModule
    letI : SMul R (DualNumber k) := qD.toSMul
    Affine.AlgebraAutomorphismNaturality.affineOverAlgHom (DualNumber k)
        (DualNumber k ⊗[k] (k ⊗[R] AffineTangentLifts.familyAffineRing R X V))
        (DualNumber k ⊗[k] (k ⊗[R] AffineTangentLifts.familyAffineRing R X U)) (ProductRestrictionMaps.familyProductTensorRestriction k R X t) ≫
      (EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[R] AffineTangentLifts.familyAffineRing R X V)
        (CommonOpenProducts.familyCommonOpenProductEquiv k R X h d)).hom =
      (EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[R] AffineTangentLifts.familyAffineRing R X U)
        (CommonOpenProducts.familyCommonOpenProductEquiv k R X (t.trans h) d)).hom ≫
        Affine.AlgebraAutomorphismNaturality.affineOverAlgHom (DualNumber k) (DualNumber k ⊗[R] AffineTangentLifts.familyAffineRing R X V)
          (DualNumber k ⊗[R] AffineTangentLifts.familyAffineRing R X U) (ProductRestrictionMaps.familyTangentTensorRestriction k R X t d) := by
  let qD := BaseTangentTensorLifts.baseTangentDualAlgebra k R d
  let : Module R (DualNumber k) := qD.toModule
  let : SMul R (DualNumber k) := qD.toSMul
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Affine.AlgebraAutomorphismNaturality.affineOverAlgHom_left, Affine.AlgebraSquare.affineAlgIso_hom_left]
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (AlgHom.congr_fun (CommonOpenProductNaturality.familyCommonOpenProductEquiv_restrict k R X t h d) a).symm

end

/-! 在同一坐标图的所有仿射开子概形上，构造出的乘积
给出实际张量坐标概形图表之间的自然同构。
每个分量都是由限制后的提升得到的乘积。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

variable (k R : Type) [Field k] [CommRing R] [Algebra k R] [Algebra R k]
    [IsScalarTower k R k] (X : Over (Spec (.of R))) [Smooth X.hom]

attribute [local implicit_reducible] EtaleSplittingAt.EtaleSplitting.affineOver Affine.AlgebraAutomorphismNaturality.affineOverAlgHom
attribute [local irreducible] CommonOpenProducts.familyCommonOpenProductEquiv

def familyBelowTangentTensorIso (W : X.left.affineOpens) (d : Derivation k R k) :
    letI qD := BaseTangentTensorLifts.baseTangentDualAlgebra k R d
    letI : Module R (DualNumber k) := qD.toModule
    letI : SMul R (DualNumber k) := qD.toSMul
    Over.forget W ⋙ HilbertConstruction.AlgebraSchemeDiagrams.algebraSchemeDiagram (DualNumber k)
      (FixedFiber.AffineDiagram.fixedFiberTensorAlgebras R k X ⋙ HilbertConstruction.AlgebraTensorFunctor.algebraTensorFunctor k (DualNumber k)) ≅
        Over.forget W ⋙ FixedFiber.AffineDiagram.fixedFiberTensorDiagram R (DualNumber k) X := by
  let qD := BaseTangentTensorLifts.baseTangentDualAlgebra k R d
  let : Module R (DualNumber k) := qD.toModule
  let : SMul R (DualNumber k) := qD.toSMul
  refine NatIso.ofComponents (fun V => ?_) (fun {V V'} f => ?_)
  · exact EtaleSplittingAt.EtaleSplitting.affineAlgIso (DualNumber k) (DualNumber k ⊗[R] AffineTangentLifts.familyAffineRing R X V.left)
      (CommonOpenProducts.familyCommonOpenProductEquiv k R X V.hom.le d)
  · exact familyCommonOpenProduct_scheme_square k R X f.left.le V'.hom.le d

end

end OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Family.BelowTensorProducts
