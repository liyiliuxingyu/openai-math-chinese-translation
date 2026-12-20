import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Iterated.TensorExactness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberScalar
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Extension
import Mathlib.Algebra.Category.ModuleCat.Descent
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 纤维剩余域模型的正合性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberResidueModelExactness

noncomputable section

/-! 沿实际概形纤维的标量映射扩张后得到的正合性，可转移到提升闭链时用到的
先与局部环再与剩余域依次作张量积所得的对象上。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

theorem fiber_model_residue_exact
    (S : Scheme.{u}) (x : S) (D : CochainComplex (ModuleCat.{u} Γ(S, ⊤)) ℕ)
    (h : (((ModuleCat.extendScalars (S.fromSpecResidueField x).appTop.hom).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj D).ExactAt 1) :
    letI : Algebra Γ(S, ⊤) (S.presheaf.stalk x) :=
      (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
    (Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex (S.presheaf.stalk x)
      (IsLocalRing.ResidueField (S.presheaf.stalk x))
      (Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeComplex Γ(S, ⊤) (S.presheaf.stalk x)
        (D.sc' 0 1 2))).Exact := by
  let a := (S.fromSpecResidueField x).appTop.hom
  let b := (Scheme.ΓSpecIso (S.residueField x)).hom.hom
  let G := ModuleCat.extendScalars b
  have : PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.Flat.of_bijective (Scheme.ΓSpecIso (S.residueField x)).commRingCatIsoToRingEquiv.bijective)
  have hsc : ((D.sc' 0 1 2).map (ModuleCat.extendScalars a)).Exact :=
    (HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)).mp h
  have hc : ((D.sc' 0 1 2).map (ModuleCat.extendScalars (b.comp a))).Exact :=
    (ShortComplex.exact_iff_of_iso ((D.sc' 0 1 2).mapNatIso
      (ModuleCat.extendScalarsComp a b))).mpr (hsc.map G)
  have he : b.comp a = (S.Γevaluation x).hom :=
    congrArg (fun q : Γ(S, ⊤) ⟶ S.residueField x => q.hom)
      (FiberScalar.FiberScalarMaps.fromResidue_appTop S x)
  rw [he] at hc
  let : Algebra Γ(S, ⊤) (S.presheaf.stalk x) :=
    (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  exact Iterated.TensorExactness.iterated_tensor_exact_of_composite (D.sc' 0 1 2) hc

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberResidueModelExactness
