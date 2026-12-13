/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.

This file has been modified.
-/
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

namespace OAI.CategoryTheory.Sites.SheafCohomologyPair

open _root_.CategoryTheory
open _root_.CategoryTheory.Sheaf

/-!
# 对的层上同调

设 `f : U ⟶ V` 是景（site） `(C, J)` 中的单态射，`ℤ[U] ⟶ ℤ[V]` 为所诱导的
自由阿贝尔层之间的态射。以阿贝尔层 `F` 为系数的对 `(V, U)` 的
上同调为 `Ext (ℤ[V, U]) F n`，其中 `ℤ[V, U]` 是 `ℤ[U] ⟶ ℤ[V]` 的余核。
短正合列 `0 → ℤ[U] → ℤ[V] → ℤ[V, U] → 0` 给出长正合列
 `… → H^n(V, U; F) → H^n(V; F) → H^n(U; F) → H^(n+1)(V, U; F) → …`。
-/

noncomputable section

open _root_.CategoryTheory Limits Abelian Opposite

universe w v u

section
namespace Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

/-- `U ↦ ℤ[U]`，即由 `U` 所表示的集合预层生成的自由阿贝尔层。 -/
def freeAbelianSheaf : C ⥤ Sheaf J AddCommGrpCat.{v} :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf J _

instance {U V : C} (f : U ⟶ V) [Mono f] : Mono ((freeAbelianSheaf J).map f) := by
  dsimp [freeAbelianSheaf]; infer_instance

variable {J}

/-- `ℤ[U]` 在 `U` 上的截面 `[𝟙 U]`。 -/
def freeAbelianSheafGenerator (U : C) : ((freeAbelianSheaf J).obj U).obj.obj (op U) :=
  (toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U) (FreeAbelianGroup.of (𝟙 U))

/-- 态射 `ℤ[U] ⟶ F` 由 `[𝟙 U]` 的像确定，该像为 `F` 在 `U` 上的截面。 -/
def freeAbelianSheafHomAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    ((freeAbelianSheaf J).obj U ⟶ F) ≃+ F.obj.obj (op U) where
  toEquiv := ((sheafificationAdjunction J _).homEquiv _ _).trans <|
    ((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).homEquiv _ _).trans yonedaEquiv
  map_add' _ _ := rfl

lemma freeAbelianSheafHomAddEquiv_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (φ : (freeAbelianSheaf J).obj U ⟶ F) :
    freeAbelianSheafHomAddEquiv U F φ = φ.hom.app (op U) (freeAbelianSheafGenerator U) := rfl

lemma freeAbelianSheafHomAddEquiv_comp {U : C} {F G : Sheaf J AddCommGrpCat.{v}}
    (φ : (freeAbelianSheaf J).obj U ⟶ F) (g : F ⟶ G) :
    freeAbelianSheafHomAddEquiv U G (φ ≫ g) =
      g.hom.app (op U) (freeAbelianSheafHomAddEquiv U F φ) := rfl

lemma freeAbelianSheafHomAddEquiv_map_comp {U V : C} (f : U ⟶ V) (F : Sheaf J AddCommGrpCat.{v})
    (φ : (freeAbelianSheaf J).obj V ⟶ F) :
    freeAbelianSheafHomAddEquiv U F ((freeAbelianSheaf J).map f ≫ φ) =
      F.obj.map f.op (freeAbelianSheafHomAddEquiv V F φ) := by
  have e1 := Adjunction.homEquiv_naturality_left (sheafificationAdjunction J AddCommGrpCat.{v})
    (((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map (yoneda.map f)) φ
  have e2 := Adjunction.homEquiv_naturality_left (Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj)
    (yoneda.map f) ((sheafificationAdjunction J _).homEquiv _ _ φ)
  have e3 := yonedaEquiv_naturality
    ((Adjunction.whiskerRight Cᵒᵖ AddCommGrpCat.adj).homEquiv _ _
      ((sheafificationAdjunction J _).homEquiv _ _ φ)) f
  exact (congrArg yonedaEquiv ((congrArg _ e1).trans e2)).trans e3.symm

/-- `ℤ[V, U]` 是单态射 `f : U ⟶ V` 所对应的 `ℤ[U] ⟶ ℤ[V]` 的余核。 -/
abbrev pairSheaf {U V : C} (f : U ⟶ V) : Sheaf J AddCommGrpCat.{v} :=
  cokernel ((freeAbelianSheaf J).map f)

/-- 短复形 `ℤ[U] ⟶ ℤ[V] ⟶ ℤ[V, U]`。 -/
def pairShortComplex {U V : C} (f : U ⟶ V) : ShortComplex (Sheaf J AddCommGrpCat.{v}) :=
  ShortComplex.cokernelSequence ((freeAbelianSheaf J).map f)

lemma pairShortComplex_shortExact {U V : C} (f : U ⟶ V) [Mono f] :
    (pairShortComplex (J := J) f).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    change Mono ((freeAbelianSheaf J).map f)
    infer_instance
  epi_g := by dsimp [pairShortComplex]; infer_instance

/-- 态射 `ℤ[V, U] ⟶ G` 对应于 `G` 在 `V` 上限制到 `U` 为零的截面。 -/
def pairSheafHomAddEquiv {U V : C} (f : U ⟶ V) (G : Sheaf J AddCommGrpCat.{v}) :
    (pairSheaf (J := J) f ⟶ G) ≃+ (G.obj.map f.op).hom.ker where
  toFun φ := ⟨freeAbelianSheafHomAddEquiv V G (cokernel.π _ ≫ φ), by
    rw [AddMonoidHom.mem_ker, ← freeAbelianSheafHomAddEquiv_map_comp, cokernel.condition_assoc,
      zero_comp, map_zero]⟩
  invFun s := cokernel.desc _ ((freeAbelianSheafHomAddEquiv V G).symm s.1) (by
    apply (freeAbelianSheafHomAddEquiv U G).injective
    rw [freeAbelianSheafHomAddEquiv_map_comp, AddEquiv.apply_symm_apply, map_zero]
    exact s.2)
  left_inv φ := by
    apply (cancel_epi (cokernel.π ((freeAbelianSheaf J).map f))).1
    rw [cokernel.π_desc, AddEquiv.symm_apply_apply]
  right_inv s := by
    ext
    simp only [cokernel.π_desc, AddEquiv.apply_symm_apply]
  map_add' φ ψ := by
    ext
    simp only [Preadditive.comp_add, map_add, AddSubgroup.coe_add]

/-- 映射 `ℤ[V', U'] ⟶ ℤ[V, U]`，由边为 `U' ⟶ U` 和 `V' ⟶ V` 的交换方块诱导。 -/
def pairSheafMap {U V U' V' : C} (f : U ⟶ V) (f' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : f' ≫ b = a ≫ f) : pairSheaf (J := J) f' ⟶ pairSheaf (J := J) f :=
  cokernel.map _ _ ((freeAbelianSheaf J).map a) ((freeAbelianSheaf J).map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])

lemma pairSheafHomAddEquiv_pairSheafMap_comp {U V U' V' : C} (f : U ⟶ V) (f' : U' ⟶ V')
    (a : U' ⟶ U) (b : V' ⟶ V) (w : f' ≫ b = a ≫ f) (G : Sheaf J AddCommGrpCat.{v})
    (φ : pairSheaf (J := J) f ⟶ G) :
    (pairSheafHomAddEquiv f' G (pairSheafMap f f' a b w ≫ φ) : G.obj.obj (op V')) =
      G.obj.map b.op (pairSheafHomAddEquiv f G φ) := by
  change freeAbelianSheafHomAddEquiv V' G (cokernel.π _ ≫ pairSheafMap f f' a b w ≫ φ) =
    G.obj.map b.op (freeAbelianSheafHomAddEquiv V G (cokernel.π _ ≫ φ))
  rw [pairSheafMap, cokernel.π_desc_assoc, Category.assoc, freeAbelianSheafHomAddEquiv_map_comp]

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- `H^n(V, U; F)` 表示对 `(V, U)` 以 `F` 为系数的上同调。 -/
abbrev relH (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) {U V : C} (f : U ⟶ V) : Type w :=
  Ext (pairSheaf (J := J) f) F n

namespace relH

variable (F : Sheaf J AddCommGrpCat.{v}) {U V : C} (f : U ⟶ V)

/-- 映射 `H^n(V, U; F) → H^n(V; F)`。 -/
def forget (n : ℕ) : _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n f →+ F.H' n V :=
  (Ext.mk₀ (cokernel.π ((_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.freeAbelianSheaf J).map f))).precomp F (zero_add n)

/-- 连接映射 `H^n(U; F) → H^(n+1)(V, U; F)`。 -/
def δ [Mono f] (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) : F.H' n₀ U →+ _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n₁ f :=
  (_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.pairShortComplex_shortExact f).extClass.precomp F h

/-- 层态射在对的上同调上诱导的映射。 -/
def map {F G : Sheaf J AddCommGrpCat.{v}} (g : F ⟶ G) (n : ℕ) : _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n f →+ _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH G n f :=
  (Ext.mk₀ g).postcomp _ (add_zero n)

/-- 映射 `H^n(V, U; F) → H^n(V', U'; F)` 由对之间的映射 `(V', U') → (V, U)` 诱导。 -/
def restrict {U' V' : C} (f' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V) (w : f' ≫ b = a ≫ f) (n : ℕ) :
    _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n f →+ _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.relH F n f' :=
  (Ext.mk₀ (_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.pairSheafMap f f' a b w)).precomp F (zero_add n)

/-- 对 `(V, U)` 的长正合列。 -/
lemma sequence_exact [Mono f] (n₀ n₁ : ℕ) (h : 1 + n₀ = n₁) :
    (Ext.contravariantSequence (_root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Sheaf.pairShortComplex_shortExact (J := J) f) F n₀ n₁ h).Exact :=
  Ext.contravariantSequence_exact _ _ _ _ _

end relH

section Terminal

variable {T : C} (hT : IsTerminal T)

/-- 对终对象 `T`，有 `ℤ[T] ≅ ℤ`。 -/
def freeAbelianSheafTerminalIso :
    (freeAbelianSheaf J).obj T ≅
      (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (presheafToSheaf J _).mapIso <| NatIso.ofComponents
    (fun U =>
      letI : Unique (U.unop ⟶ T) := ⟨⟨hT.from _⟩, fun _ => hT.hom_ext _ _⟩
      ((FreeAbelianGroup.uniqueEquiv (U.unop ⟶ T)).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (by
      intro U V g
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro h
      rfl)

/-- 与同构预合成给出 `Ext` 群之间的加性等价。 -/
def _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Abelian.Ext.precompAddEquiv {A B : Sheaf J AddCommGrpCat.{v}} (e : A ≅ B)
    (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) : Ext B F n ≃+ Ext A F n where
  toFun := (Ext.mk₀ e.hom).precomp F (zero_add n)
  invFun := (Ext.mk₀ e.inv).precomp F (zero_add n)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp

/-- 对终对象 `T`，有 `H^n(T; F) ≃ H^n(F)`。 -/
def H'.addEquivTerminal (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) : F.H' n T ≃+ F.H n :=
  _root_.OAI.CategoryTheory.Sites.SheafCohomologyPair.Abelian.Ext.precompAddEquiv (freeAbelianSheafTerminalIso hT).symm F n

end Terminal

end Sheaf
end

end

end OAI.CategoryTheory.Sites.SheafCohomologyPair
