import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded.PullbackIdentity
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 拉回的复合 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded

noncomputable section

/-! 嵌入极化对象及其等价类预层沿复合态射的基变换。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {P : Over S} {g N : ℕ} {δ : Fin g → ℕ} {T U V : Over S}

/-- 新基上到测试环境概形的映射由相应的到原环境概形的映射决定。 -/
theorem PullbackComposition.embeddedAmbient_hom_ext (f : T ⟶ U) {Z : Over T.left}
    (a b : Z ⟶ FamilyFunctor.embeddedFamilyAmbient P T)
    (h : a.left ≫ FamilyFunctor.embeddedFamilyAmbientMap P f = b.left ≫ FamilyFunctor.embeddedFamilyAmbientMap P f) : a = b := by
  apply Over.OverMorphism.ext
  exact (FamilyFunctor.embeddedFamilyAmbient_isPullback P f).hom_ext h (a.w.trans b.w.symm)

/-- 迭代拉回与沿复合态射的拉回之间的比较保持嵌入。 -/
def PolarizedIsomorphisms.EmbeddedLevelIso.pullbackComp (A : PolarizedObjects.EmbeddedPolarizedObject P g δ N V)
    (f : U ⟶ V) (h : T ⟶ U) :
    PolarizedIsomorphisms.EmbeddedLevelIso ((A.pullback f).pullback h) (A.pullback (h ≫ f)) where
  iso := Moduli.Isomorphisms.LevelPreservingIso.pullbackComp A.object f.left h.left
  embedding := by
    change (A.object.abelian.pullbackCompIso f.left h.left).inv ≫ (A.pullback (h ≫ f)).embedding =
      ((A.pullback f).pullback h).embedding
    apply PullbackComposition.embeddedAmbient_hom_ext (h ≫ f)
    let e := (A.object.abelian.pullbackCompIso f.left h.left).inv.left
    let q := pullback.fst A.object.abelian.scheme.hom (h.left ≫ f.left)
    let qf := pullback.fst A.object.abelian.scheme.hom f.left
    let qh := pullback.fst (A.object.abelian.pullback f.left).scheme.hom h.left
    have he : e ≫ q = qh ≫ qf := A.object.abelian.pullbackCompIso_inv_left_fst f.left h.left
    have h₀ := (A.pullback_embedding_isPullback (h ≫ f)).w
    have h₁ := (A.pullback_embedding_isPullback f).w
    have h₂ := ((A.pullback f).pullback_embedding_isPullback h).w
    have hstart : (e ≫ (A.pullback (h ≫ f)).embedding.left) ≫
        FamilyFunctor.embeddedFamilyAmbientMap P (h ≫ f) = (qh ≫ qf) ≫ A.embedding.left :=
      ((Category.assoc _ _ _).trans (congrArg (fun p => e ≫ p) h₀)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun p => p ≫ A.embedding.left) he))
    have hmiddle : (qh ≫ qf) ≫ A.embedding.left =
        (((A.pullback f).pullback h).embedding.left ≫ FamilyFunctor.embeddedFamilyAmbientMap P h) ≫
          FamilyFunctor.embeddedFamilyAmbientMap P f :=
      ((Category.assoc _ _ _).trans (congrArg (fun p => qh ≫ p) h₁.symm)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun p => p ≫ FamilyFunctor.embeddedFamilyAmbientMap P f) h₂.symm))
    have hend : (((A.pullback f).pullback h).embedding.left ≫ FamilyFunctor.embeddedFamilyAmbientMap P h) ≫
        FamilyFunctor.embeddedFamilyAmbientMap P f =
          ((A.pullback f).pullback h).embedding.left ≫ FamilyFunctor.embeddedFamilyAmbientMap P (h ≫ f) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun p => ((A.pullback f).pullback h).embedding.left ≫ p)
          (PullbackIdentity.embeddedFamilyAmbientMap_comp P h f).symm)
    exact hstart.trans (hmiddle.trans hend)

theorem PolarizedIsomorphisms.EmbeddedPolarizedClasses.pullback_comp (f : U ⟶ V) (h : T ⟶ U)
    (q : PolarizedIsomorphisms.EmbeddedPolarizedClasses P g δ N V) :
    q.pullback (h ≫ f) = (q.pullback f).pullback h := by
  induction q using Quotient.inductionOn with
  | h A => exact Quotient.sound ⟨(PolarizedIsomorphisms.EmbeddedLevelIso.pullbackComp A f h).symm⟩

/-- 带满水平结构的嵌入极化对象的同构类在测试概形上构成预层。 -/
def PullbackComposition.embeddedPolarizedFunctor (P : Over S) (g : ℕ) (δ : Fin g → ℕ) (N : ℕ) :
    (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := PolarizedIsomorphisms.EmbeddedPolarizedClasses P g δ N T.unop
  map f := TypeCat.ofHom (PolarizedIsomorphisms.EmbeddedPolarizedClasses.pullback f.unop)
  map_id T := by
    ext q
    exact PolarizedIsomorphisms.EmbeddedPolarizedClasses.pullback_id q
  map_comp f h := by
    ext q
    exact PolarizedIsomorphisms.EmbeddedPolarizedClasses.pullback_comp f.unop h.unop q

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Embedded
