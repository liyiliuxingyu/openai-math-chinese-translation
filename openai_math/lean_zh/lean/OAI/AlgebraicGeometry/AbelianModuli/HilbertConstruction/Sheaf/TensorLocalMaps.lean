/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
This file has been modified.
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SheafificationLocalEquivalences
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量积的局部映射 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.TensorLocalMaps.SheafTensorLocalization

noncomputable section

/-!
局部满射的张量积仍是局部满射，且可通过预合成局部满射的张量积来判别
到层的映射。

## 来源

本文件中的声明改编自 AINTLIB 的
`projects/ModularCurves/ModularCurves/ForMathlib/SheafOfModulesMonoidal.lean`。
-/

universe v v' u u'

open _root_.CategoryTheory MonoidalCategory _root_.PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]

variable {S : Cᵒᵖ ⥤ CommRingCat.{u}}
  {M₁ M₂ N₁ N₂ : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)}

omit [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat] in
/-- [GAP1-W-MONO] 张量稳定性子结论中关于局部满射的部分。模预层的局部满射
之张量积仍局部满射。张量积预层的截面是简单张量的有限和。
每个因子都局部有原像，且有限多个像筛的交
是一个覆盖筛。 -/
lemma isLocallySurjective_tensorHom (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    [Presheaf.IsLocallySurjective J ((toPresheaf _).map f)]
    [Presheaf.IsLocallySurjective J ((toPresheaf _).map g)] :
    Presheaf.IsLocallySurjective J ((toPresheaf _).map (f ⊗ₘ g)) := by
  constructor
  intro U t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
      refine J.superset_covering ?_ (J.intersection_covering
        (Presheaf.imageSieve_mem J ((toPresheaf _).map f) m)
        (Presheaf.imageSieve_mem J ((toPresheaf _).map g) n))
      rintro V p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a ⊗ₜ b, ?_⟩
      have ha' : f.app (Opposite.op V) a = M₂.map p.op m := ha
      have hb' : g.app (Opposite.op V) b = N₂.map p.op n := hb
      show (f ⊗ₘ g).app (Opposite.op V) (a ⊗ₜ b) = (M₂ ⊗ N₂).map p.op (m ⊗ₜ n)
      erw [PresheafOfModulesOfCommRing.Monoidal.tensorHom_app, ModuleCat.MonoidalCategory.tensorHom_tmul,
        PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
      rw [ha', hb']
      rfl
  | add t₁ t₂ h₁ h₂ =>
      refine J.superset_covering ?_ (J.intersection_covering h₁ h₂)
      rintro V p ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨x₁ + x₂, ?_⟩
      have hx₁' : (f ⊗ₘ g).app (Opposite.op V) x₁ = (M₂ ⊗ N₂).map p.op t₁ := hx₁
      have hx₂' : (f ⊗ₘ g).app (Opposite.op V) x₂ = (M₂ ⊗ N₂).map p.op t₂ := hx₂
      show (f ⊗ₘ g).app (Opposite.op V) (x₁ + x₂) = (M₂ ⊗ N₂).map p.op (t₁ + t₂)
      erw [map_add, map_add]
      rw [hx₁', hx₂']
      rfl

omit [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat] in
/-- **([W-MONO-inj])** 与局部满射的张量积预合成，对以某个模预层为终域的态射
给出单射，条件是该模预层的底预层是层。若两个从张量积出发的映射
与 `f ⊗ₘ g` 复合后相等，则它们在简单张量上局部相等，
因而由分离性知它们相等。 -/
theorem tensorHom_precomp_injective (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    [Presheaf.IsLocallySurjective J ((toPresheaf _).map f)]
    [Presheaf.IsLocallySurjective J ((toPresheaf _).map g)]
    {P : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)}
    (hP : Presheaf.IsSheaf J P.presheaf) :
    Function.Injective (fun (ψ : M₂ ⊗ N₂ ⟶ P) => (f ⊗ₘ g) ≫ ψ) := by
  intro ψ₁ ψ₂ h
  refine hom_ext (fun U => ?_)
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul m n =>
      have key : ∀ (ψ : M₂ ⊗ N₂ ⟶ P) {V : C} (p : V ⟶ U.unop)
          (a : M₁.obj (Opposite.op V)) (b : N₁.obj (Opposite.op V))
          (ha : f.app (Opposite.op V) a = M₂.map p.op m)
          (hb : g.app (Opposite.op V) b = N₂.map p.op n),
          P.map p.op (ψ.app U (m ⊗ₜ n)) =
            ((f ⊗ₘ g) ≫ ψ).app (Opposite.op V) (a ⊗ₜ b) := by
        intro ψ V p a b ha hb
        have hnat : ∀ x, P.map p.op (ψ.app U x) =
            ψ.app (Opposite.op V) ((M₂ ⊗ N₂).map p.op x) :=
          fun x => (CategoryTheory.congr_fun (ψ.naturality p.op) x).symm
        have hres : (M₂ ⊗ N₂).map p.op (m ⊗ₜ n) =
            (f ⊗ₘ g).app (Opposite.op V) (a ⊗ₜ b) := by
          erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul, PresheafOfModulesOfCommRing.Monoidal.tensorHom_app,
            ModuleCat.MonoidalCategory.tensorHom_tmul]
          rw [ha, hb]
          rfl
        exact (hnat (m ⊗ₜ n)).trans (congrArg (ψ.app (Opposite.op V)) hres)
      obtain ⟨U⟩ := U
      apply hP.isSeparated _ _ (J.intersection_covering
        (Presheaf.imageSieve_mem J ((toPresheaf _).map f) m)
        (Presheaf.imageSieve_mem J ((toPresheaf _).map g) n))
      rintro V p ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha' : f.app (Opposite.op V) a = M₂.map p.op m := ha
      have hb' : g.app (Opposite.op V) b = N₂.map p.op n := hb
      exact (key ψ₁ p a b ha' hb').trans ((congrArg (fun φ => φ.app (Opposite.op V)
        (a ⊗ₜ b)) h).trans (key ψ₂ p a b ha' hb').symm)
  | add s t hs ht =>
      erw [map_add, map_add]
      rw [hs, ht]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.TensorLocalMaps.SheafTensorLocalization
