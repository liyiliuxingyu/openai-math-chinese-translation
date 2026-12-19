import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedFamilyMap
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Moduli.Functor
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 保极化同构 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedIsomorphisms

noncomputable section

/-! 嵌入极化对象的同构类及其具体的遗忘映射。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {P : Over S} {g N : ℕ} {δ : Fin g → ℕ} {T U : Over S}

/-- 同构保持整个极化对象及其在环境概形中的嵌入。 -/
structure EmbeddedLevelIso (A B : PolarizedObjects.EmbeddedPolarizedObject P g δ N T) where
  iso : Moduli.Isomorphisms.LevelPreservingIso A.object B.object
  embedding : iso.abelian.hom ≫ B.embedding = A.embedding

namespace EmbeddedLevelIso

variable {A B C : PolarizedObjects.EmbeddedPolarizedObject P g δ N T}

def refl (A : PolarizedObjects.EmbeddedPolarizedObject P g δ N T) : EmbeddedLevelIso A A :=
  ⟨Moduli.Isomorphisms.LevelPreservingIso.refl A.object, Category.id_comp _⟩

def symm (e : EmbeddedLevelIso A B) : EmbeddedLevelIso B A where
  iso := e.iso.symm
  embedding := by
    change e.iso.abelian.inv ≫ A.embedding = B.embedding
    exact (congrArg (fun i => e.iso.abelian.inv ≫ i) e.embedding.symm).trans
      (by simp only [Iso.inv_hom_id_assoc])

def trans (e : EmbeddedLevelIso A B) (h : EmbeddedLevelIso B C) : EmbeddedLevelIso A C where
  iso := e.iso.trans h.iso
  embedding := (Category.assoc _ _ _).trans
    ((congrArg (fun i => e.iso.abelian.hom ≫ i) h.embedding).trans e.embedding)

/-- 基变换保持嵌入对象的同构。 -/
def pullback (e : EmbeddedLevelIso A B) (f : U ⟶ T) :
    EmbeddedLevelIso (A.pullback f) (B.pullback f) where
  iso := e.iso.pullback f.left
  embedding := by
    let F := Over.pullback f.left
    let a := (PolarizedObjects.embeddedFamilyAmbientBaseChangeIso P f).hom
    change F.map e.iso.abelian.hom ≫ (F.map B.embedding ≫ a) = F.map A.embedding ≫ a
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun i => i ≫ a)
        ((F.map_comp e.iso.abelian.hom B.embedding).symm.trans (congrArg F.map e.embedding)))

/-- 底层定义理想在嵌入对象的同构下不变。 -/
theorem closedFamily_eq (e : EmbeddedLevelIso A B) : A.closedFamily = B.closedFamily := by
  have hi : IsIso e.iso.abelian.hom.left :=
    inferInstanceAs (IsIso ((Over.forget T.left).map e.iso.abelian.hom))
  apply Closed.Families.FlatClosedFamily.ext
  exact (congrArg (fun i => i.left.ker) e.embedding).symm.trans
    (Scheme.Hom.ker_comp_of_isIso e.iso.abelian.hom.left B.embedding.left)

end EmbeddedLevelIso

/-- 嵌入极化对象的等价性。 -/
def embeddedPolarizedSetoid (P : Over S) (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (T : Over S) :
    Setoid (PolarizedObjects.EmbeddedPolarizedObject P g δ N T) where
  r A B := Nonempty (EmbeddedLevelIso A B)
  iseqv := ⟨fun A => ⟨EmbeddedLevelIso.refl A⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨h⟩ => ⟨e.trans h⟩⟩

def EmbeddedPolarizedClasses (P : Over S) (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) (T : Over S) :=
  Quotient (embeddedPolarizedSetoid P g δ N T)

/-- 理想层族与嵌入对象的类中代表元的选择无关。 -/
def EmbeddedPolarizedClasses.closedFamily (q : EmbeddedPolarizedClasses P g δ N T) :
    Closed.Families.FlatClosedFamily (FamilyFunctor.embeddedFamilyAmbient P T) :=
  Quotient.liftOn q PolarizedObjects.EmbeddedPolarizedObject.closedFamily (fun _ _ ⟨e⟩ => e.closedFamily_eq)

/-- 忘掉嵌入就得到原来的带极化和满水平结构的模类。 -/
def EmbeddedPolarizedClasses.forget (q : EmbeddedPolarizedClasses P g δ N T) :
    Moduli.Isomorphisms.PolarizedLevelClasses g δ N T.left :=
  Quotient.liftOn q (fun A => PolarizationData.PolarizedAbelianWithFullLevel.classOf A.object)
    (fun _ _ ⟨e⟩ => Quotient.sound ⟨e.iso⟩)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PolarizedIsomorphisms
