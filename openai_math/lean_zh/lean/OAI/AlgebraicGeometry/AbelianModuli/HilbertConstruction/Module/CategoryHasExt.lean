import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 范畴具有 Ext -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryHasExt

/-!

# 模范畴的 HasExt 实例

若假设 `Small.{v} R`，则范畴 `ModuleCat.{v} R` 有足够多的射影对象，因而可以
引入实例 `HasExt.{v} (ModuleCat.{v} R)`。于是该模范畴中的
`Ext` 群有定义，且属于 `Type v`。

-/

/- 为 HilbertConstruction 所作的局部适配，采用默认的精化设置。 -/

universe v u

variable (R : Type u) [Ring R]

instance [Small.{v} R] : CategoryTheory.HasExt.{v} (ModuleCat.{v} R) :=
  CategoryTheory.hasExt_of_enoughProjectives.{v} (ModuleCat.{v} R)

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.CategoryHasExt
