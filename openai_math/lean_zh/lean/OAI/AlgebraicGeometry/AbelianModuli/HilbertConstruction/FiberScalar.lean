import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Flat.Localization
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 纤维的标量映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberScalar.FiberScalarMaps

noncomputable section

/-! 实际概形纤维的标量映射是经过局部环的求值映射，
且该局部环在仿射基的函数环上平坦。 -/

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe u

variable (S : Scheme.{u}) (x : S)

theorem fromStalk_appTop : (S.fromSpecStalk x).appTop =
    S.presheaf.germ ⊤ x trivial ≫ (Scheme.ΓSpecIso (S.presheaf.stalk x)).inv := by
  rw [Scheme.fromSpecStalk_appTop]
  simp

theorem fromResidue_appTop : (S.fromSpecResidueField x).appTop ≫
    (Scheme.ΓSpecIso (S.residueField x)).hom = S.Γevaluation x := by
  rw [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop, fromStalk_appTop]
  simp only [Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rfl

theorem stalk_flat [IsAffine S] : letI : Algebra Γ(S, ⊤) (S.presheaf.stalk x) :=
    (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
    Module.Flat Γ(S, ⊤) (S.presheaf.stalk x) := by
  let : Algebra Γ(S, ⊤) (S.presheaf.stalk x) := (S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have := (isAffineOpen_top S).isLocalization_stalk ⟨x, trivial⟩
  exact IsLocalization.flat (S.presheaf.stalk x)
    ((isAffineOpen_top S).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.FiberScalar.FiberScalarMaps
