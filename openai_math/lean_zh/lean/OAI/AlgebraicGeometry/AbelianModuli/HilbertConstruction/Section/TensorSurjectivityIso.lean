import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.TensorSheafNaturality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cartesian.ModuleTensorComparison
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 张量积满射性的同构不变性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.TensorSurjectivityIso

noncomputable section

/-! 模层同构保持实际截面张量积比较映射的满射性。借此可将 Poincaré 丛沿复合态射的拉回与逐次拉回等同，而无须替换这两个比较映射中的任何一个。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped TensorProduct
universe u

theorem moduleSectionTensorComparisonApp_surjective_of_iso
    {X Y : Scheme.{u}} {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : Y ⟶ X) (c : R →+* Γ(X, ⊤)) (q : B →+* Γ(Y, ⊤))
    (hq : q.comp (algebraMap R B) = a.appTop.hom.comp c)
    {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (h : Function.Surjective (Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c M q hq U)) :
    Function.Surjective (Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c N q hq U) := by
  let eS := ((Coefficient.ModulePresheafFunctor.coefficientModulePresheafFunctor c).mapIso e).app (op U)
  let eT := ((Coefficient.ModulePresheafFunctor.coefficientModulePresheafFunctor c).mapIso
    ((Scheme.Modules.pushforward a).mapIso ((Scheme.Modules.pullback a).mapIso e))).app (op U)
  let F := Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c M q hq U
  let G := Module.SectionTensorComparison.moduleSectionTensorComparisonApp a c N q hq U
  let σ := TensorProduct.congr (LinearEquiv.refl R B) eS.toLinearEquiv
  have hc : G.comp σ.toLinearMap = eT.toLinearEquiv.toLinearMap.comp F := by
    apply TensorProduct.ext'
    intro b x
    exact Module.TensorSheafNaturality.moduleSectionTensorComparisonApp_sheaf_natural a c q hq e.hom U b x
  intro y
  obtain ⟨x, hx⟩ := h (eT.inv y)
  refine ⟨σ x, ?_⟩
  exact (LinearMap.congr_fun hc x).trans
    ((congrArg eT.hom hx).trans (eT.toLinearEquiv.apply_symm_apply y))

theorem baseChangeModuleTensorComparison_surjective_of_iso
    {S X Y P : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (H : IsPullback a b f g) {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (h : Function.Surjective ((Cartesian.ModuleTensorComparison.baseChangeModuleTensorComparison H M).app (op U))) :
    Function.Surjective ((Cartesian.ModuleTensorComparison.baseChangeModuleTensorComparison H N).app (op U)) :=
  moduleSectionTensorComparisonApp_surjective_of_iso (B := Affine.TensorSectionComparison.morphismGlobalAlgebra g)
    a f.appTop.hom b.appTop.hom (Affine.TensorSectionComparison.cartesianGlobalCoefficient_compatibility H) e U h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Section.TensorSurjectivityIso
