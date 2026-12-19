import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 联合满的余积族 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EpimorphicCoproductFamilies

noncomputable section

/-! 保持余积的函子和源标架的同构均保持态射族的联合满性。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits

theorem epi_sigmaDesc_map {C D : Type*} [Category* C] [Category* D]
    {ι : Type*} (F : C ⥤ D) (M : ι → C) {N : C} (s : ∀ i, M i ⟶ N)
    [HasCoproduct M] [HasCoproduct (fun i => F.obj (M i))]
    [PreservesColimit (Discrete.functor M) F] [Epi (F.map (Sigma.desc s))] :
    Epi (Sigma.desc (fun i => F.map (s i))) := by
  have h : Sigma.desc (fun i => F.map (s i)) = sigmaComparison F M ≫ F.map (Sigma.desc s) := by
    ext i
    simp
  rw [h]
  infer_instance

theorem epi_sigmaDesc_precomp_iso {C : Type*} [Category* C] {ι : Type*}
    (M N : ι → C) {P : C} (e : ∀ i, M i ≅ N i) (s : ∀ i, N i ⟶ P)
    [HasCoproductsOfShape ι C] [Epi (Sigma.desc s)] :
    Epi (Sigma.desc (fun i => (e i).hom ≫ s i)) := by
  have h : Sigma.desc (fun i => (e i).hom ≫ s i) =
      (Sigma.mapIso e).hom ≫ Sigma.desc s := by
    ext i
    simp
  rw [h]
  infer_instance

theorem epi_sigmaDesc_postcomp_iso {C : Type*} [Category* C] {ι : Type*}
    (M : ι → C) {N P : C} (s : ∀ i, M i ⟶ N) (e : N ≅ P)
    [HasCoproduct M] [Epi (Sigma.desc s)] :
    Epi (Sigma.desc (fun i => s i ≫ e.hom)) := by
  have h : Sigma.desc (fun i => s i ≫ e.hom) = Sigma.desc s ≫ e.hom := by
    ext i
    simp
  rw [h]
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EpimorphicCoproductFamilies
