import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Coherence
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 函子 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 带满水平结构的极化阿贝尔概形的同构类预层。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {g N : ℕ} {δ : Fin g → ℕ} {S S' S'' : Scheme.{u}}

/-- 一个实际的带满水平结构的极化阿贝尔概形的模类。 -/
def PolarizationData.PolarizedAbelianWithFullLevel.classOf (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) :
    Moduli.Isomorphisms.PolarizedLevelClasses g δ N S := Quotient.mk _ A

/-- 模类相等意味着存在实际的保持水平结构的同构。 -/
theorem PolarizationData.PolarizedAbelianWithFullLevel.classOf_eq_iff
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) :
    A.classOf = B.classOf ↔ Nonempty (Moduli.Isomorphisms.LevelPreservingIso A B) :=
  Quotient.eq

@[simp]
theorem Moduli.Isomorphisms.PolarizedLevelClasses.pullback_classOf (f : S' ⟶ S)
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) :
    Moduli.Isomorphisms.PolarizedLevelClasses.pullback f A.classOf = (A.pullback f).classOf := rfl

@[simp]
theorem Moduli.Isomorphisms.PolarizedLevelClasses.pullback_id (q : Moduli.Isomorphisms.PolarizedLevelClasses g δ N S) :
    Moduli.Isomorphisms.PolarizedLevelClasses.pullback (𝟙 S) q = q := by
  induction q using Quotient.inductionOn with
  | h A => exact Quotient.sound ⟨Moduli.Isomorphisms.LevelPreservingIso.pullbackId A⟩

/-- 反变复合律在模类上成立。 -/
theorem Moduli.Isomorphisms.PolarizedLevelClasses.pullback_comp (f : S' ⟶ S) (h : S'' ⟶ S')
    (q : Moduli.Isomorphisms.PolarizedLevelClasses g δ N S) :
    Moduli.Isomorphisms.PolarizedLevelClasses.pullback (h ≫ f) q = Moduli.Isomorphisms.PolarizedLevelClasses.pullback h (Moduli.Isomorphisms.PolarizedLevelClasses.pullback f q) := by
  induction q using Quotient.inductionOn with
  | h A => exact Quotient.sound ⟨(Moduli.Isomorphisms.LevelPreservingIso.pullbackComp A f h).symm⟩

/-- 带任意有序满水平结构的模预层。 -/
def Moduli.Functor.polarizedLevelModuli (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) :
    Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj S := Moduli.Isomorphisms.PolarizedLevelClasses g δ N S.unop
  map f := TypeCat.ofHom (Moduli.Isomorphisms.PolarizedLevelClasses.pullback f.unop)
  map_id S := by
    ext q
    exact Moduli.Isomorphisms.PolarizedLevelClasses.pullback_id q
  map_comp f h := by
    ext q
    exact Moduli.Isomorphisms.PolarizedLevelClasses.pullback_comp f.unop h.unop q

/-- 将模问题限制到固定基底上的概形。 -/
def Moduli.Functor.polarizedLevelModuliOver (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (S : Scheme.{u}) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) :=
  (Over.forget S).op ⋙ Moduli.Functor.polarizedLevelModuli g δ N

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
