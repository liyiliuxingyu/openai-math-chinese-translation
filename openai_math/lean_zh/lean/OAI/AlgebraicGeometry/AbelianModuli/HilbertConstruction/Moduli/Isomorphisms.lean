import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PolarizationData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Isomorphisms

noncomputable section

/-!
带极化和满水平结构的模问题中的实际同构。这些同构保持
群概形、极化态射、Poincaré 类及有序水平结构。
由恒等映射、求逆和复合证明同构关系是等价关系。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory.MonObj

universe u

variable {g N : ℕ} {δ : Fin g → ℕ} {S : Scheme.{u}}

/-- 带有序满水平结构的极化阿贝尔数据之间的同构。 -/
structure LevelPreservingIso
    (A B : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) where
  abelian : A.abelian.scheme ≅ B.abelian.scheme
  dual : A.dual.abelian.scheme ≅ B.dual.abelian.scheme
  abelianGroup : IsMonHom abelian.hom
  dualGroup : IsMonHom dual.hom
  polarization : A.polarization.isogeny.hom ≫ dual.hom =
    abelian.hom ≫ B.polarization.isogeny.hom
  poincare : Line.Bundles.LineBundle.pullbackClass (dual.hom ⊗ₘ abelian.hom).left
    (Line.Bundles.LineBundle.classOf B.dual.poincare) = Line.Bundles.LineBundle.classOf A.dual.poincare
  level : ∀ (T : Over S)
    (c : LocallyConstant T.left (Multiplicative (Fin (2 * g) → ZMod N))),
    (A.level.hom.app (.op T) c).val ≫ abelian.hom =
      (B.level.hom.app (.op T) c).val

attribute [instance] LevelPreservingIso.abelianGroup LevelPreservingIso.dualGroup

namespace LevelPreservingIso

variable {A B C : PolarizationData.PolarizedAbelianWithFullLevel g δ N S}

/-- 作用于 Poincaré 丛的乘积同构。 -/
def productIso (e : LevelPreservingIso A B) :
    (A.dual.abelian.scheme ⊗ A.abelian.scheme).left ≅
      (B.dual.abelian.scheme ⊗ B.abelian.scheme).left :=
  (Over.forget S).mapIso (e.dual ⊗ᵢ e.abelian)

/-- 极化数据的恒等同构。 -/
def refl (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S) : LevelPreservingIso A A where
  abelian := Iso.refl _
  dual := Iso.refl _
  abelianGroup := inferInstanceAs (IsMonHom (𝟙 A.abelian.scheme))
  dualGroup := inferInstanceAs (IsMonHom (𝟙 A.dual.abelian.scheme))
  polarization := by simp
  poincare := by simp
  level T c := by simp

/-- 极化数据的逆同构。 -/
def symm (e : LevelPreservingIso A B) : LevelPreservingIso B A where
  abelian := e.abelian.symm
  dual := e.dual.symm
  abelianGroup := inferInstanceAs (IsMonHom e.abelian.inv)
  dualGroup := inferInstanceAs (IsMonHom e.dual.inv)
  polarization := by
    apply (cancel_epi e.abelian.hom).1
    simp only [Iso.symm_hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [← e.polarization]
    simp
  poincare :=
    (congrArg (Line.Bundles.LineBundle.pullbackClass e.productIso.inv) e.poincare.symm).trans
      ((Line.Bundles.LineBundle.pullbackIso e.productIso).left_inv (Line.Bundles.LineBundle.classOf B.dual.poincare))
  level T c := by
    calc
      (B.level.hom.app (.op T) c).val ≫ e.abelian.inv =
          ((A.level.hom.app (.op T) c).val ≫ e.abelian.hom) ≫ e.abelian.inv :=
        congrArg (fun a => a ≫ e.abelian.inv) (e.level T c).symm
      _ = (A.level.hom.app (.op T) c).val := by simp

/-- 极化数据的同构的复合。 -/
def trans (e : LevelPreservingIso A B) (f : LevelPreservingIso B C) :
    LevelPreservingIso A C where
  abelian := e.abelian ≪≫ f.abelian
  dual := e.dual ≪≫ f.dual
  abelianGroup := inferInstanceAs (IsMonHom (e.abelian.hom ≫ f.abelian.hom))
  dualGroup := inferInstanceAs (IsMonHom (e.dual.hom ≫ f.dual.hom))
  polarization := by
    simp only [Iso.trans_hom]
    calc
      A.polarization.isogeny.hom ≫ (e.dual.hom ≫ f.dual.hom) =
          (A.polarization.isogeny.hom ≫ e.dual.hom) ≫ f.dual.hom :=
        (Category.assoc _ _ _).symm
      _ = (e.abelian.hom ≫ B.polarization.isogeny.hom) ≫ f.dual.hom :=
        congrArg (fun a => a ≫ f.dual.hom) e.polarization
      _ = (e.abelian.hom ≫ f.abelian.hom) ≫ C.polarization.isogeny.hom := by
        rw [Category.assoc, f.polarization, ← Category.assoc]
  poincare := by
    have h : ((e.dual.hom ≫ f.dual.hom) ⊗ₘ (e.abelian.hom ≫ f.abelian.hom)).left =
        e.productIso.hom ≫ f.productIso.hom := by
      simp only [← tensorHom_comp_tensorHom, Over.comp_left]
      rfl
    exact (congrArg (fun a => Line.Bundles.LineBundle.pullbackClass a
      (Line.Bundles.LineBundle.classOf C.dual.poincare)) h).trans
      ((Line.Bundles.LineBundle.pullbackClass_comp e.productIso.hom f.productIso.hom
        (Line.Bundles.LineBundle.classOf C.dual.poincare)).trans
        ((congrArg (Line.Bundles.LineBundle.pullbackClass e.productIso.hom) f.poincare).trans
          e.poincare))
  level T c := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a => a ≫ f.abelian.hom) (e.level T c)).trans (f.level T c))

end LevelPreservingIso

/-- 模问题所用的同构关系。 -/
def polarizedLevelSetoid (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (S : Scheme.{u}) :
    Setoid (PolarizationData.PolarizedAbelianWithFullLevel g δ N S) where
  r A B := Nonempty (LevelPreservingIso A B)
  iseqv := {
    refl A := ⟨LevelPreservingIso.refl A⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- 具体的带极化和满水平结构的模问题中的同构类。 -/
def PolarizedLevelClasses (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (S : Scheme.{u}) :=
  Quotient (polarizedLevelSetoid g δ N S)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Isomorphisms
