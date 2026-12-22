import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Isogeny.KernelGeometricPoints
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Geometric.UnramifiedFieldCriterion
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 核的非分歧性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对于指定的正极化类型，实际的有限平坦核在原来的任意基底上都是形式非分歧的。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem Abelian.Schemes.AbelianScheme.Isogeny.HasPolarizationType.kernel_formallyUnramified
    {S : Scheme.{u}} {g : ℕ} {A B : Abelian.Schemes.AbelianScheme g S} {p : Abelian.Schemes.AbelianScheme.Isogeny A B} {δ : Fin g → ℕ}
    (hp : p.HasPolarizationType δ) (hδ : ∀ i, 0 < δ i) : FormallyUnramified p.kernelScheme.hom := by
  apply Geometric.UnramifiedFieldCriterion.formallyUnramified_of_geometricFieldPullbacks p.kernelScheme.hom
  intro K _ _ s
  have := hp.kernel_geometricBaseChange_etale hδ K s
  infer_instance

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
