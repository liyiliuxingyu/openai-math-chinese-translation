import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 概形结构的输运 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian

noncomputable section

/-! 沿基底上的一个具体同构输运阿贝尔概形结构。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.BraidedCategory
open scoped _root_.CategoryTheory.MonObj

universe u

variable {S : Scheme.{u}} {g : ℕ}

/-- 输运所得的群结构仍具有交换性。 -/
theorem SchemeTransport.transported_group_commutative (A : Schemes.AbelianScheme g S) {Z : Over S}
    (e : A.scheme ≅ Z) :
    letI := GrpObj.ofIso e
    IsCommMonObj Z := by
  let := GrpObj.ofIso e
  constructor
  change (β_ Z Z).hom ≫ ((e.inv ⊗ₘ e.inv) ≫ μ[A.scheme] ≫ e.hom) =
    (e.inv ⊗ₘ e.inv) ≫ μ[A.scheme] ≫ e.hom
  rw [← Category.assoc, ← braiding_naturality, Category.assoc, IsCommMonObj.mul_comm_assoc]

/-- 同一基底上的同构概形带有输运所得的阿贝尔概形结构。 -/
def Schemes.AbelianScheme.transport (A : Schemes.AbelianScheme g S) {Z : Over S} (e : A.scheme ≅ Z) :
    Schemes.AbelianScheme g S := by
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
  have h : IsPullback e.inv.left Z.hom A.scheme.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨e.inv.w.trans (Category.comp_id _).symm⟩
  exact
    { scheme := Z
      group := GrpObj.ofIso e
      commutative := SchemeTransport.transported_group_commutative A e
      proper := MorphismProperty.of_isPullback (P := @IsProper) h A.proper
      smoothDimension := (smoothOfRelativeDimension_isStableUnderBaseChange (n := g)).of_isPullback
        h A.smoothDimension
      connected := MorphismProperty.of_isPullback (P := @GeometricallyConnected) h A.connected }

/-- 原同构将原来的群概形与输运所得的群概形等同起来。 -/
def Schemes.AbelianScheme.transportIso (A : Schemes.AbelianScheme g S) {Z : Over S} (e : A.scheme ≅ Z) :
    A.scheme ≅ (A.transport e).scheme := e

instance Schemes.AbelianScheme.transportIso_preservesGroup (A : Schemes.AbelianScheme g S) {Z : Over S}
    (e : A.scheme ≅ Z) : IsMonHom (A.transportIso e).hom :=
  isMonHom_ofIso e

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian
