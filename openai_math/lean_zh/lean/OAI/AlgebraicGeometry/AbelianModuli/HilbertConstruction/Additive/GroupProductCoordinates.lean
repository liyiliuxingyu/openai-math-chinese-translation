/-
Derived from AINTLIB: 本文件源自 AINTLIB 中的下列文件。
  projects/ModularCurves/ModularCurves/ForMathlib/SheafCechCochains.lean
The upstream AINTLIB repository is licensed under Apache 2.0. 上游 AINTLIB 仓库采用 Apache 2.0 许可证。
This file has been modified. 本文件已经修改。
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Limits
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 群的乘积的坐标 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.GroupProductCoordinates.IntrinsicCech

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
universe u v w

/-- 交换加法群的范畴积与相应的
依赖函数群同构。 -/
noncomputable def productIsoPi {ι : Type u} (X : ι → AddCommGrpCat.{u}) :
    ∏ᶜ X ≅ .of (∀ i, X i) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (AddCommGrpCat.HasLimit.productLimitCone X).isLimit

/-- 该乘积同构的正向映射由各分量上的投影给出。 -/
@[simp]
theorem productIsoPi_hom_apply {ι : Type u} (X : ι → AddCommGrpCat.{u})
    (x : (∏ᶜ X :)) (i : ι) : (productIsoPi X).hom x i = Pi.π X i x :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (AddCommGrpCat.HasLimit.productLimitCone X).isLimit ⟨i⟩) x

/-- 该乘积同构的逆映射的每个分量都是求值映射。 -/
@[simp]
theorem productIsoPi_inv_apply {ι : Type u} (X : ι → AddCommGrpCat.{u})
    (x : ∀ i, X i) (i : ι) : Pi.π X i ((productIsoPi X).inv x) = x i :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
      (AddCommGrpCat.HasLimit.productLimitCone X).isLimit ⟨i⟩) x

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.GroupProductCoordinates.IntrinsicCech
