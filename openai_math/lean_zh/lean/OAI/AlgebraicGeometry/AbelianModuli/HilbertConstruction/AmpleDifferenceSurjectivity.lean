import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DifferenceTwistFieldVanishing
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 丰沛线丛的差映射的满射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AmpleDifferenceSurjectivity.Theta.Geometric

noncomputable section

/-! 在任意特征下，射影阿贝尔簇上的一个丰沛线丛可通过平移实现
每一个齐性线丛。若有某个线丛不在像中，就会使所有扭转后的
差线丛上同调都消没，这与某个合适的正张量幂的
Euler 示性数非零矛盾。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.DifferenceTwistFieldVanishing

variable {k : Type} [Field k] [IsAlgClosed k] {g : ℕ}
    (A : Abelian.Schemes.AbelianScheme g (Spec (.of k))) (L N : Line.Bundles.LineBundle A.scheme.left)

theorem algebraic_ampleDifference_realizes_homogeneous_line
    (hL : L.IsAmple) (hN : ReferenceFamily.HomogeneousLinePowers.IsHomogeneousLineClass A (Line.Bundles.LineBundle.classOf N)) :
    Picard.ThetaConstruction.DifferenceParameterTransport.Geometric.HasDifferenceParameter A L N := by
  by_contra hne
  let P := hL.projectivePresentation A.scheme.hom
  obtain ⟨m, _, hm⟩ := DifferenceTwistEuler.differenceTwistedLine_exists_nonzero_euler A L hL N.reciprocalFrameBundle
  apply hm
  let F := DifferenceTwistEuler.differenceTwistedLine A (L.tensorPower m) N.reciprocalFrameBundle
  have hv (q : ℕ) : Subsingleton (Zariski.Cohomology.ZariskiCohomology.H F.sheaf q) :=
    DifferenceTwistFieldVanishing.differenceTwistedLine_cohomology_vanish_of_no_parameter A P L N hN hne m q
  rw [External.AcyclicEuler.coefficientEulerCharacteristic_eq_finrank_zero (A.scheme ⊗ A.scheme).hom F.sheaf
    (fun q => hv (q + 1))]
  have : Subsingleton ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor
      (Coefficient.ModulePresheaf.schemeCoefficientMap (A.scheme ⊗ A.scheme).hom) 0).obj F.sheaf) := hv 0
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.AmpleDifferenceSurjectivity.Theta.Geometric
