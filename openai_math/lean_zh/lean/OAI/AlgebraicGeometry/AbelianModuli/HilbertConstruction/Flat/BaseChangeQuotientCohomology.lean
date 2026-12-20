import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.BaseChangeHomology
import Mathlib.RingTheory.TensorProduct.Quotient
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 基变换与商模形式的上同调 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.BaseChangeQuotientCohomology

noncomputable section

/-! 若上同调同构于环对某个理想的商，平坦基变换便把它变为新环
对扩张理想的商，且相应同构在新基环上线性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe u
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]

def flatBaseChangeCohomologyQuotientIso
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (g : ℕ) (I : Ideal R)
    (e : C.homology g ≅ ModuleCat.of R (R ⧸ I)) :
    (((HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B).mapHomologicalComplex (.up ℕ)).obj C).homology g ≅
      ModuleCat.of B (B ⧸ I.map (algebraMap R B)) :=
  (BaseChangeHomology.flatBaseChangeHomologyIso C g).symm ≪≫
    (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B).mapIso e ≪≫
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv.toModuleIso

theorem flatBaseChangeCohomology_vanish
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) (h : IsZero (C.homology q)) :
    IsZero ((((HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B).mapHomologicalComplex (.up ℕ)).obj C).homology q) :=
  (Functor.map_isZero (HilbertConstruction.Module.BaseChangeComplex.LocalSectionLifting.moduleBaseChangeFunctor R B) h).of_iso
    (BaseChangeHomology.flatBaseChangeHomologyIso C q).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Flat.BaseChangeQuotientCohomology
