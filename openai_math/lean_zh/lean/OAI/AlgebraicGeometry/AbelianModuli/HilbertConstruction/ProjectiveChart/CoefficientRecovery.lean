import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.GlobalSectionMap
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Field.CoefficientEuler
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.SpecGlobalSectionIdentities
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 系数的恢复 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.CoefficientRecovery

noncomputable section

/-! 归一化的射影坐标图的系数环映射可由其
结构态射恢复。通过谱的整体截面同构
即可恢复原生的 appTop 系数映射。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u
variable {R : Type u} [CommRing R] {T : Scheme.{u}} {n : ℕ}

theorem schemeCoefficientMap_toSpec_map (c : R →+* Γ(T, ⊤)) :
    Coefficient.ModulePresheaf.schemeCoefficientMap (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) = c := by
  rw [Field.CoefficientEuler.schemeCoefficientMap_specMap_comp, SpecGlobalSectionIdentities.schemeCoefficientMap_toSpecΓ, RingHom.id_comp]

theorem projectiveChartMap_structural_coefficients
    (c : R →+* Γ(T, ⊤)) (v : Fin (n + 1) → Γ(T, ⊤)) (i : Fin (n + 1)) (hi : v i = 1) :
    Coefficient.ModulePresheaf.schemeCoefficientMap (Evaluation.projectiveChartMap c v i hi ≫ (Projective.ProjectivePresentations.affineProjectiveSpace R n).hom) = c := by
  rw [Evaluation.projectiveChartMap_over]
  exact schemeCoefficientMap_toSpec_map c

theorem schemeCoefficientMap_comp_specGlobalIso (p : T ⟶ Spec (.of R)) :
    (Coefficient.ModulePresheaf.schemeCoefficientMap p).comp (Scheme.ΓSpecIso (.of R)).hom.hom = p.appTop.hom := by
  ext r
  change p.appTop ((Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom r)) = p.appTop r
  exact congrArg p.appTop (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id r)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.CoefficientRecovery
