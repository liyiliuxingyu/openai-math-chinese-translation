import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.BaseChange
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 积 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Product

noncomputable section

/-! 与常概形的积典范地同构于第一个因子若干副本的不交并，且该同构保持投影。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u
variable {S : Scheme.{u}} (X : Over S) (I : Type u)

def constantSchemeProductIso : (Iff.constantScheme X.left I).left ≅ (X ⊗ Iff.constantScheme S I).left :=
  (Over.forget X.left).mapIso (Constant.BaseChange.constantSchemeBaseChangeIso X.hom I) ≪≫
    pullbackSymmetry (Iff.constantScheme S I).hom X.hom

@[reassoc]
theorem constantSchemeProductIso_fst : (constantSchemeProductIso X I).hom ≫
    pullback.fst X.hom (Iff.constantScheme S I).hom = (Iff.constantScheme X.left I).hom := by
  change ((Constant.BaseChange.constantSchemeBaseChangeIso X.hom I).hom.left ≫
    (pullbackSymmetry (Iff.constantScheme S I).hom X.hom).hom) ≫ _ = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (Constant.BaseChange.constantSchemeBaseChangeIso X.hom I).hom.left ≫ k)
      (pullbackSymmetry_hom_comp_fst (Iff.constantScheme S I).hom X.hom)).trans
        (Constant.BaseChange.constantSchemeBaseChangeIso X.hom I).hom.w)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ConstantScheme.Product
