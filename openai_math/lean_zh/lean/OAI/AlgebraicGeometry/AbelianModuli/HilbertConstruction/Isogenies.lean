import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.FieldTheory.IsAlgClosed.Basic
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同源 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 有限平坦同源与极化的驯几何核类型。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open scoped BigOperators

universe u

variable {g h : ℕ} {S : Scheme.{u}}

/-- 群概形态射作用于测试概形值点。 -/
def Abelian.Schemes.AbelianScheme.mapPoints (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S)
    (f : A.scheme ⟶ B.scheme) [IsMonHom f] (T : Over S) :
    A.Points T →* B.Points T where
  toFun a := a ≫ f
  map_one' := MonObj.one_comp f
  map_mul' a b := MonObj.mul_comp a b f

/-- 同源是群概形之间的有限平坦满射态射。 -/
structure Abelian.Schemes.AbelianScheme.Isogeny (A : Abelian.Schemes.AbelianScheme g S) (B : Abelian.Schemes.AbelianScheme h S) where
  hom : A.scheme ⟶ B.scheme
  preservesGroup : IsMonHom hom
  finite : IsFinite hom.left
  flat : Flat hom.left
  surjective : Surjective hom.left

attribute [instance] Abelian.Schemes.AbelianScheme.Isogeny.preservesGroup Abelian.Schemes.AbelianScheme.Isogeny.finite Abelian.Schemes.AbelianScheme.Isogeny.flat Abelian.Schemes.AbelianScheme.Isogeny.surjective

/-- 恒等态射是同源。 -/
def Abelian.Schemes.AbelianScheme.Isogeny.identity (A : Abelian.Schemes.AbelianScheme g S) : Abelian.Schemes.AbelianScheme.Isogeny A A where
  hom := 𝟙 A.scheme
  preservesGroup := inferInstance
  finite := inferInstanceAs (IsFinite (𝟙 A.scheme.left))
  flat := inferInstanceAs (Flat (𝟙 A.scheme.left))
  surjective := inferInstanceAs (Surjective (𝟙 A.scheme.left))

/-- 在测试概形上取值的核的点。 -/
def Abelian.Schemes.AbelianScheme.Isogeny.kernelAt {A : Abelian.Schemes.AbelianScheme g S} {B : Abelian.Schemes.AbelianScheme h S}
    (f : Abelian.Schemes.AbelianScheme.Isogeny A B) (T : Over S) : Subgroup (A.Points T) :=
  (A.mapPoints B f.hom T).ker

/-- 极化类型既包含有限平坦态射的次数，也包含几何核点群的初等因子。
次数条件保留核的非既约结构对长度的贡献，
而在正特征下单凭几何点无法察觉这一贡献。 -/
structure Abelian.Schemes.AbelianScheme.Isogeny.HasPolarizationType {A : Abelian.Schemes.AbelianScheme g S} {B : Abelian.Schemes.AbelianScheme g S}
    (f : Abelian.Schemes.AbelianScheme.Isogeny A B) (δ : Fin g → ℕ) : Prop where
  degree : ∀ b : B.scheme.left, f.hom.left.finrank b = (∏ i, δ i) ^ 2
  geometricKernel : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    Nonempty (f.kernelAt (Over.mk s) ≃*
      Multiplicative ((∀ i : Fin g, ZMod (δ i)) × (∀ i : Fin g, ZMod (δ i))))

/-- 具有主极化类型的同源是同构。 -/
theorem Abelian.Schemes.AbelianScheme.Isogeny.HasPolarizationType.principal_isIso {A B : Abelian.Schemes.AbelianScheme g S}
    {f : Abelian.Schemes.AbelianScheme.Isogeny A B} (hf : f.HasPolarizationType (fun _ => 1)) : IsIso f.hom.left := by
  apply (Scheme.Hom.isIso_iff_finrank_eq f.hom.left).mpr
  funext b
  simpa using hf.degree b

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
