import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProperFlat.SectionsProjective
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.ResidueCohomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 截面模的投射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在诺特仿射基概形上，若全水平结构的级数至少为三且可逆，则典范图像丛每个正次幂的整体截面都构成有限生成投射模。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
universe u

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_positivePower_sections_finite_projective
    {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S, ⊤)]
    {g N : ℕ} {δ : Fin g → ℕ} (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N S)
    (hN : 3 ≤ N) (hunit : IsUnit (N : Γ(S, ⊤))) (m : ℕ) (hm : 0 < m) :
    Module.Finite Γ(S, ⊤) ((Coefficient.ModulePresheaf.coefficientModulePresheaf A.abelian.scheme.hom.appTop.hom
      (A.graphBundle.tensorPower m).sheaf).obj (op ⊤)) ∧
    Module.Projective Γ(S, ⊤) ((Coefficient.ModulePresheaf.coefficientModulePresheaf A.abelian.scheme.hom.appTop.hom
      (A.graphBundle.tensorPower m).sheaf).obj (op ⊤)) :=
  ProperFlat.SectionsProjective.properFlat_sections_finite_projective_of_fiber_H1_vanishing A.abelian.scheme.hom
    (A.graphBundle.tensorPower m)
    (fun x => A.graphBundle_residueFiber_positivePower_cohomology_subsingleton hN hunit x m hm 0)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
