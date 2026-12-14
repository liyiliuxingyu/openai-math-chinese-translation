import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.CechPushforward
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # Čech 复形推前的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.CechPushforwardNaturality

noncomputable section

/-! 逆像覆盖的比较对任意加性预层态射都具有自然性，这也包括原有 Čech 构造中各开集因子上的限制映射。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace _root_.AlgebraicGeometry Opposite
universe u

variable {X P : Scheme.{u}} (a : P ⟶ X)
variable {F G : P.Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (e : F ⟶ G)
variable {ι : Type u} (U : ι → X.Opens)

theorem additiveCechPushforwardFactorIso_naturality (n : ℕ) (i : Fin (n + 1) → ι) :
    e.app (op (∏ᶜ fun k => a ⁻¹ᵁ U (i k))) ≫ (CechPushforward.additiveCechPushforwardFactorIso a G U n i).hom =
      (CechPushforward.additiveCechPushforwardFactorIso a F U n i).hom ≫
        e.app (op (a ⁻¹ᵁ (∏ᶜ fun k => U (i k)))) :=
  (e.naturality (eqToIso (CoefficientCech.PushforwardFactors.preimageCechIntersection a U n i)).op.hom).symm

theorem additiveCechPushforwardComplexIso_naturality :
    (cechComplexFunctor (fun i => a ⁻¹ᵁ U i)).map e ≫
        (CechPushforward.additiveCechPushforwardComplexIso a G U).hom =
      (CechPushforward.additiveCechPushforwardComplexIso a F U).hom ≫
        (cechComplexFunctor U).map (Functor.whiskerLeft (Opens.map a.base).op e) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change CategoryTheory.Limits.Pi.map (fun i : Fin (n + 1) → ι => e.app (op (∏ᶜ fun k => a ⁻¹ᵁ U (i k)))) ≫
      CategoryTheory.Limits.Pi.map (fun i : Fin (n + 1) → ι => (CechPushforward.additiveCechPushforwardFactorIso a G U n i).hom) =
    CategoryTheory.Limits.Pi.map (fun i : Fin (n + 1) → ι => (CechPushforward.additiveCechPushforwardFactorIso a F U n i).hom) ≫
      CategoryTheory.Limits.Pi.map (fun i : Fin (n + 1) → ι => e.app (op (a ⁻¹ᵁ (∏ᶜ fun k => U (i k)))))
  rw [CategoryTheory.Limits.Pi.map_comp_map, CategoryTheory.Limits.Pi.map_comp_map]
  apply congrArg CategoryTheory.Limits.Pi.map
  funext i
  exact additiveCechPushforwardFactorIso_naturality a e U n i

theorem additiveCechPushforwardComplexIso_inv_naturality :
    (cechComplexFunctor U).map (Functor.whiskerLeft (Opens.map a.base).op e) ≫
        (CechPushforward.additiveCechPushforwardComplexIso a G U).inv =
      (CechPushforward.additiveCechPushforwardComplexIso a F U).inv ≫
        (cechComplexFunctor (fun i => a ⁻¹ᵁ U i)).map e := by
  apply (cancel_epi (CechPushforward.additiveCechPushforwardComplexIso a F U).hom).mp
  rw [← Category.assoc, ← additiveCechPushforwardComplexIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Additive.CechPushforwardNaturality
