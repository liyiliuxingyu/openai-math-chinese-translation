import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ProjectiveCriterion
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Graph.FieldPullbackEquality
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.BoundedHomFieldDetection
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 利用域检测同态 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.HomFieldDetection

noncomputable section

/-! 在诺特局部环上，若两个阿贝尔概形的乘积带有给定的嵌入，则可用域上的纤维检测二者之间的所有原有同态。所需的图像多项式由平坦性得到。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory

universe u

theorem localAbelianHom_eq_of_fieldPullbacks
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g h n : ℕ}
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of R))) (B : Abelian.Schemes.AbelianScheme h (Spec (.of R)))
    (j : A.scheme ⊗ B.scheme ⟶ Projective.ProjectivePresentations.projectiveSpaceOver (Spec (.of R)) n)
    [IsClosedImmersion j.left] (f q : A.scheme ⟶ B.scheme) [IsMonHom f] [IsMonHom q]
    (h : ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec (.of R)),
      (Over.pullback s).map f = (Over.pullback s).map q) : f = q := by
  obtain ⟨P, hP⟩ := ((MorphismGraphFamilies.morphismGraphFamily f).reembed j).exists_localFieldHilbertPolynomial
  have hf : Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial j P f := hP
  have hq : Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial j P q := hf.of_fieldPullback_eq j P h
  exact Intrinsic.BoundedHomFieldDetection.nativeBoundedAbelianHom_eq_of_fieldPullbacks A B j P f q hf hq h

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.HomFieldDetection
