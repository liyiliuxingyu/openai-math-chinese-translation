import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.MonoidUniqueness
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Intrinsic.FamilyOperationData
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 族上群结构的唯一性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 对于具有射影表示且各纤维几何连通的光滑族，
在局部诺特基底上，单位元决定了
交换群的运算。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

theorem FamilyGroup.Operations.FamilyGroupOperations.eq_of_unit_eq_projective
    {S : Scheme.{u}} [IsLocallyNoetherian S] {g : ℕ} {X : Over S}
    [SmoothOfRelativeDimension g X.hom] [GeometricallyConnected X.hom]
    (P : Projective.ProjectivePresentations.ProjectivePresentation X) (D E : FamilyGroup.Operations.FamilyGroupOperations X)
    (hD : D.Laws) (hE : E.Laws) (hu : D.unit = E.unit) : D = E := by
  let A : Abelian.Schemes.AbelianScheme g S :=
    { scheme := X
      group := D.groupObj hD
      commutative := D.groupObj_comm hD
      proper := P.proper
      smoothDimension := inferInstance
      connected := inferInstance }
  have hm : E.mul = D.mul :=
    Projective.MonoidUniqueness.projectiveAbelian_monoid_multiplication_unique A P (E.groupObj hE).toMonObj hu.symm
  have hg : D.groupObj hD = E.groupObj hE :=
    GrpObj.ext _ _ (MonObj.ext _ _ hm.symm)
  exact FamilyGroup.Operations.FamilyGroupOperations.ext D E hu hm.symm
    (congrArg (fun G : GrpObj X => G.inv) hg)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
