import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Dual.Data
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Isogenies
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.LineBundles
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 极化数据 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PolarizationData

noncomputable section

/-!
具体的极化阿贝尔数据。在每个几何纤维上，用一个丰沛线丛和
归一化的 Poincaré 公式
`B_lambda ⊗ pr₁*L ⊗ pr₂*L ≅ m*L` 施加正性条件。丰沛线丛出现在
存在量词的辖域内，因此无须把它另选为模数据。极化类型是
几何核的类型，这里预期在 HilbertConstruction 的温和性假设下使用。
结构的字段中没有模问题的可表示性或存在性断言。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj _root_.CategoryTheory.Obj

universe u

variable {g : ℕ} {S T : Scheme.{u}} {A : Abelian.Schemes.AbelianScheme g S}

/-- 从两个基变换的乘积到原乘积的映射。 -/
def poincareBaseChangeMap (D : Dual.Data.DualAbelianData A) (s : T ⟶ S) :
    ((D.abelian.pullback s).scheme ⊗ (A.pullback s).scheme).left ⟶
      (D.abelian.scheme ⊗ A.scheme).left :=
  (Functor.Monoidal.μIso (Over.pullback s) D.abelian.scheme A.scheme).hom.left ≫
    CategoryTheory.Limits.pullback.fst (D.abelian.scheme ⊗ A.scheme).hom s

/-- 沿纤维上的候选极化拉回的 Poincaré 丛。 -/
def polarizationBiextensionAt (D : Dual.Data.DualAbelianData A)
    (polarizationMap : A.scheme ⟶ D.abelian.scheme) (s : T ⟶ S) :
    Line.Bundles.LineBundle (((A.pullback s).scheme ⊗ (A.pullback s).scheme).left) :=
  Line.Bundles.LineBundle.pullback
    (((Over.pullback s).map polarizationMap ⊗ₘ 𝟙 (A.pullback s).scheme).left ≫
      poincareBaseChangeMap D s) D.poincare

/-- 几何纤维上的同源由一个丰沛线丛诱导。
单位元处的归一化去掉了 Poincaré 公式中的
一维标量因子。 -/
def PositiveOnGeometricFiber (D : Dual.Data.DualAbelianData A)
    (polarizationMap : A.scheme ⟶ D.abelian.scheme)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) : Prop :=
  let B := (A.pullback s).scheme
  ∃ L : Line.Bundles.LineBundle B.left,
    L.IsAmple ∧
    Nonempty ((Line.Bundles.LineBundle.pullback η[B].left L).sheaf ≅
      Line.Bundles.structureModule (Spec (.of K))) ∧
    Nonempty
      (Tensor.ProductSheaf.tensorModule
        (Tensor.ProductSheaf.tensorModule (polarizationBiextensionAt D polarizationMap s).sheaf
          (Line.Bundles.LineBundle.pullback (fst B B).left L).sheaf)
        (Line.Bundles.LineBundle.pullback (snd B B).left L).sheaf ≅
        (Line.Bundles.LineBundle.pullback μ[B].left L).sheaf)

/-- 相对于对偶 Poincaré 数据的指定类型的极化。 -/
structure Polarization (D : Dual.Data.DualAbelianData A) (δ : Fin g → ℕ) where
  isogeny : Abelian.Schemes.AbelianScheme.Isogeny A D.abelian
  kernelType : isogeny.HasPolarizationType δ
  positive : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    PositiveOnGeometricFiber D isogeny.hom K s

/-- 带有 HilbertConstruction 中任意有序满水平结构的极化阿贝尔概形。 -/
structure PolarizedAbelianWithFullLevel (g : ℕ) (δ : Fin g → ℕ) (N : ℕ)
    (S : Scheme.{u}) where
  abelian : Abelian.Schemes.AbelianScheme g S
  dual : Dual.Data.DualAbelianData abelian
  polarization : Polarization dual δ
  level : abelian.FullLevel N

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PolarizationData
