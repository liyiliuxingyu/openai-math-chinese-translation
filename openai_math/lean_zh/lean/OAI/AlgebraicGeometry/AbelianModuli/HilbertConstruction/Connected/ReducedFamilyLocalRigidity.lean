import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedFamilyAffineRigidity
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.FiberContainment
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Family.SectionRestriction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 约化族的局部刚性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedFamilyLocalRigidity

noncomputable section

/-! 带截面的固有族若全空间约化且纤维几何连通、几何约化，则在映射为常值的纤维附近具有局部刚性。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X S Y : Scheme.{u}}

theorem connectedReducedFamily_rigidity_on_affineTube (p : X ⟶ S) [IsReduced X]
    [UniversallyClosed p] [GeometricallyConnected p] [GeometricallyReduced p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (f : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U) :
    (p ⁻¹ᵁ Proper.FiberContainment.properFiberContainmentOpen p f U).ι ≫ f =
      (p ⁻¹ᵁ Proper.FiberContainment.properFiberContainmentOpen p f U).ι ≫ (p ≫ σ ≫ f) := by
  let V := Proper.FiberContainment.properFiberContainmentOpen p f U
  let s := Family.SectionRestriction.familySectionRestrict p σ hσ V
  let F := Proper.FiberContainment.properFiberContainmentFactor p f U
  let : IsAffine U.toScheme := hU
  have : IsReduced (p ⁻¹ᵁ V).toScheme := isReduced_of_isOpenImmersion (p ⁻¹ᵁ V).ι
  have hs : s ≫ (p ∣_ V) = 𝟙 _ := Family.SectionRestriction.familySectionRestrict_projection p σ hσ V
  have hsi : s ≫ (p ⁻¹ᵁ V).ι = V.ι ≫ σ := Family.SectionRestriction.familySectionRestrict_inclusion p σ hσ V
  have hF : F ≫ U.ι = (p ⁻¹ᵁ V).ι ≫ f := Proper.FiberContainment.properFiberContainmentFactor_comp p f U
  have H : F = (p ∣_ V) ≫ s ≫ F := ReducedFamilyAffineRigidity.connectedReducedFamily_affineMap_eq (p ∣_ V) s hs F
  calc
    _ = F ≫ U.ι := hF.symm
    _ = ((p ∣_ V) ≫ s ≫ F) ≫ U.ι := congrArg (fun a => a ≫ U.ι) H
    _ = (p ∣_ V) ≫ (V.ι ≫ σ) ≫ f := by
      simp only [Category.assoc]
      rw [hF, ← Category.assoc s, hsi, Category.assoc]
    _ = ((p ∣_ V) ≫ V.ι) ≫ σ ≫ f := by simp only [Category.assoc]
    _ = _ := (congrArg (fun a => a ≫ σ ≫ f) (morphismRestrict_ι p V)).trans (Category.assoc _ _ _)

theorem connectedReducedFamily_localRigidity (p : X ⟶ S) [IsReduced X]
    [UniversallyClosed p] [GeometricallyConnected p] [GeometricallyReduced p] (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (f : X ⟶ Y) (s : S) (y : Y) (hy : ∀ x : X, p x = s → f x = y) :
    ∃ V : S.Opens, s ∈ V ∧ (p ⁻¹ᵁ V).ι ≫ f = (p ⁻¹ᵁ V).ι ≫ (p ≫ σ ≫ f) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  refine ⟨Proper.FiberContainment.properFiberContainmentOpen p f U, ?_, connectedReducedFamily_rigidity_on_affineTube p σ hσ f U hU⟩
  apply (Proper.FiberContainment.mem_properFiberContainmentOpen_iff p f U s).mpr
  intro x hx
  exact hy x hx ▸ hyU

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Connected.ReducedFamilyLocalRigidity
