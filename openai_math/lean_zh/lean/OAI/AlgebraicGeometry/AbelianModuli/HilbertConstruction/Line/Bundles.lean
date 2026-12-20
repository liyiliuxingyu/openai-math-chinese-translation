import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 线丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

noncomputable section

/-!
任意概形上的线丛及其同构类构成的反变函子。
这里的线丛是局部同构于结构层的实际模层，
并非抽象的极化参数。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

/-- 将结构层视为其自身上的模层。 -/
abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- 拉回保持结构模。 -/
def structureModulePullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  have : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal CategoryTheory.Limits.isTerminalTop
  have : (Functor.fromPUnit.{0} (⊤ : X.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal CategoryTheory.Limits.isTerminalTop
  have : ((Functor.fromPUnit.{0} (⊤ : Y.Opens)) ⋙
      TopologicalSpace.Opens.map f.base).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit.{0} (⊤ : X.Opens))
      (Discrete.natIso (fun _ => Iso.refl _))
  have : (TopologicalSpace.Opens.map f.base).Final :=
    Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : Y.Opens)) _
  have := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom
  exact (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :
    (SheafOfModules.pullback f.toRingCatSheafHom).obj
        (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf)

/-- 任意概形上的代数线丛。 -/
structure LineBundle (X : Scheme.{u}) where
  sheaf : X.Modules
  locallyTrivial : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj sheaf ≅ structureModule U.toScheme)

namespace LineBundle

variable {X Y Z : Scheme.{u}}

/-- 平凡线丛。 -/
def trivial (X : Scheme.{u}) : LineBundle X where
  sheaf := structureModule X
  locallyTrivial x := ⟨⊤, by trivial, ⟨structureModulePullbackIso _⟩⟩

/-- 线丛的基变换。将标架拉回到各平凡化开集的原像上，
由此证明局部平凡性。 -/
def pullback (f : X ⟶ Y) (L : LineBundle Y) : LineBundle X where
  sheaf := (Scheme.Modules.pullback f).obj L.sheaf
  locallyTrivial x := by
    obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyTrivial (f x)
    refine ⟨f ⁻¹ᵁ U, hx, ⟨?_⟩⟩
    exact (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app L.sheaf ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app L.sheaf ≪≫
      (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app L.sheaf ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫
      structureModulePullbackIso (f ∣_ U)

/-- 线丛的同构就是其模层之间的同构。 -/
def isoSetoid (X : Scheme.{u}) : Setoid (LineBundle X) where
  r L M := Nonempty (L.sheaf ≅ M.sheaf)
  iseqv := {
    refl L := ⟨Iso.refl L.sheaf⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩ }

/-- 实际代数线丛的同构类。 -/
def IsoClass (X : Scheme.{u}) := Quotient (isoSetoid X)

/-- 一个线丛的同构类。 -/
def classOf (L : LineBundle X) : IsoClass X := Quotient.mk _ L

/-- 结构层的类。 -/
def trivialClass (X : Scheme.{u}) : IsoClass X := Quotient.mk _ (LineBundle.trivial X)

/-- 同构类的拉回与代表元的选取无关。 -/
def pullbackClass (f : X ⟶ Y) : IsoClass Y → IsoClass X :=
  Quotient.map (LineBundle.pullback f) (fun _ _ ⟨e⟩ =>
    ⟨(Scheme.Modules.pullback f).mapIso e⟩)

@[simp]
theorem pullbackClass_trivial (f : X ⟶ Y) :
    pullbackClass f (trivialClass Y) = trivialClass X := by
  apply Quotient.sound
  exact ⟨structureModulePullbackIso f⟩

@[simp]
theorem pullbackClass_id (q : IsoClass X) : pullbackClass (𝟙 X) q = q := by
  refine Quotient.inductionOn q (fun L => ?_)
  apply Quotient.sound
  exact ⟨(Scheme.Modules.pullbackId X).app L.sheaf⟩

theorem pullbackClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) (q : IsoClass Z) :
    pullbackClass (f ≫ g) q = pullbackClass f (pullbackClass g q) := by
  refine Quotient.inductionOn q (fun L => ?_)
  apply Quotient.sound
  exact ⟨(Scheme.Modules.pullbackComp f g).symm.app L.sheaf⟩

/-- 沿同构拉回给出线丛同构类之间的等价。 -/
def pullbackIso (e : X ≅ Y) : IsoClass Y ≃ IsoClass X where
  toFun := pullbackClass e.hom
  invFun := pullbackClass e.inv
  left_inv q := (pullbackClass_comp e.inv e.hom q).symm.trans
    ((congrArg (fun f : Y ⟶ Y => pullbackClass f q) e.inv_hom_id).trans
      (pullbackClass_id q))
  right_inv q := (pullbackClass_comp e.hom e.inv q).symm.trans
    ((congrArg (fun f : X ⟶ X => pullbackClass f q) e.hom_inv_id).trans
      (pullbackClass_id q))

end LineBundle

/-- 线丛同构类的反变函子。 -/
def lineBundleClassFunctor : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj X := LineBundle.IsoClass X.unop
  map f := TypeCat.ofHom (LineBundle.pullbackClass f.unop)
  map_id X := by
    ext q
    exact LineBundle.pullbackClass_id q
  map_comp f g := by
    ext q
    exact LineBundle.pullbackClass_comp g.unop f.unop q

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
