import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.OpenFunctionUnits
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面的拉回 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.SectionPullback

noncomputable section

/-! 将正则函数拉回到逆像的任意子开集，并给出与两个限制操作的相容性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def openSectionPullback (W : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ W) : Γ(Y, W) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom.comp (f.app W).hom

theorem openSectionPullback_restrict_target (W : Y.Opens) (V Z : X.Opens)
    (h : V ≤ f ⁻¹ᵁ W) (a : Z ≤ V) (r : Γ(Y, W)) :
    X.presheaf.map (homOfLE a).op (openSectionPullback f W V h r) =
      openSectionPullback f W Z (a.trans h) r :=
  Relative.OpenFunctionUnits.openFunction_restriction_comp h a (f.app W r)

theorem openSectionPullback_restrict_source (W Z : Y.Opens) (a : Z ≤ W) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ Z) (r : Γ(Y, W)) :
    openSectionPullback f W V (h.trans ((TopologicalSpace.Opens.map f.base).monotone a)) r =
      openSectionPullback f Z V h (Y.presheaf.map (homOfLE a).op r) := by
  have he := ConcreteCategory.congr_hom (f.naturality (homOfLE a).op) r
  exact (Relative.OpenFunctionUnits.openFunction_restriction_comp ((TopologicalSpace.Opens.map f.base).monotone a) h (f.app W r)).symm.trans
    (congrArg (X.presheaf.map (homOfLE h).op) he.symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.SectionPullback
