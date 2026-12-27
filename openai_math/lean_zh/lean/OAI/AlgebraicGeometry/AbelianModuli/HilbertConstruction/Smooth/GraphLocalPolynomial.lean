import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.RelativeLocalPolynomial
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Graph.FieldPullbackEquality
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 图像在局部环上的多项式 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.GraphLocalPolynomial

noncomputable section

/-! 从任意局部环上的光滑射影族出发的态射都有唯一的实际嵌入图像 Hilbert 多项式。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
universe u

theorem smoothGraph_exists_localHilbertPolynomial
    {R : Type u} [CommRing R] [IsLocalRing R] {A B : Over (Spec (.of R))} {n : ℕ}
    [Smooth A.hom] [IsSeparated B.hom]
    (j : A ⊗ B ⟶ Projective.ProjectivePresentations.projectiveSpaceOver (Spec (.of R)) n) [IsClosedImmersion j.left]
    (f : A ⟶ B) : ∃ P : Polynomial ℚ, Embedded.GraphHilbertBaseChange.HasEmbeddedGraphHilbertPolynomial j P f := by
  let F := (MorphismGraphFamilies.morphismGraphFamily f).reembed j
  let e : A ≅ F.scheme := MorphismGraphFamilies.morphismGraphFamilyIso f ≪≫ (MorphismGraphFamilies.morphismGraphFamily f).reembedIso j
  have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  have hS : Smooth (e.inv.left ≫ A.hom) := inferInstance
  have : Smooth F.scheme.hom := (congrArg Smooth e.inv.w).mp hS
  exact F.smooth_exists_localFieldHilbertPolynomial

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Smooth.GraphLocalPolynomial
