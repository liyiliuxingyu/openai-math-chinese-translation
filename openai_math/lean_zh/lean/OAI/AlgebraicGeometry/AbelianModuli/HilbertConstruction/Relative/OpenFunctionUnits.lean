import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.OpenFunctionScalars
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 开集上的可逆函数 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.OpenFunctionUnits

noncomputable section

/-! 正则函数的限制给出一个以较大开集上的秩一自由模为定义域的线性映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

def relativeOpenFunctionUnitMap (V W : X.Opens) (h : W ≤ V) :
    Γ(X, V) →ₗ[Γ(X, V)] OpenFunctionModules.relativeOpenFunctionModule V W h where
  toFun := X.presheaf.map (homOfLE h).op
  map_add' := (X.presheaf.map (homOfLE h).op).hom.map_add
  map_smul' := (X.presheaf.map (homOfLE h).op).hom.map_mul

theorem openFunction_restriction_comp {V W Z : X.Opens} (a : W ≤ V) (b : Z ≤ W) (r : Γ(X, V)) :
    X.presheaf.map (homOfLE b).op (X.presheaf.map (homOfLE a).op r) =
      X.presheaf.map (homOfLE (b.trans a)).op r :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE a).op (homOfLE b).op) r).symm

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Relative.OpenFunctionUnits
