import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ExpandingLineBundleCohomology
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CanonicalGraph.Quadratic
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LevelMultiplication.LineTrace
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@d8a83e9。
/-! # 上同调消失 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 在代数闭域上，若全水平结构的水平可逆，则典范极化图像丛的每个正张量幂的正次数上同调都消失。 -/
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

theorem PolarizationData.PolarizedAbelianWithFullLevel.graphBundle_positivePower_cohomology_vanishes
    {K : Type u} [Field K] [IsAlgClosed K] {g N : ℕ} {δ : Fin g → ℕ}
    (A : PolarizationData.PolarizedAbelianWithFullLevel g δ N (Spec (.of K)))
    (hN : 3 ≤ N) (hunit : IsUnit (N : Γ(Spec (.of K), ⊤))) (m : ℕ) (hm : 0 < m) (q : ℕ) :
    IsZero ((Zariski.CohomologyFunctor.ZariskiCohomology.coefficientCohomologyFunctor (Coefficient.ModulePresheaf.schemeCoefficientMap A.abelian.scheme.hom)
      (q + 1)).obj (A.graphBundle.tensorPower m).sheaf) := by
  have : NeZero N := ⟨by omega⟩
  have := A.abelian.fullLevel_multiplication_isFinite A.level
  have hsep : A.abelian.scheme.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from A.abelian.scheme.hom]
    infer_instance
  have hd : 1 < N * N := by
    have hh := Nat.mul_le_mul hN hN
    omega
  exact ExpandingLineBundleCohomology.ample_lineBundle_allPowers_vanish_of_expanding_pullback A.abelian.scheme.hom
    (A.abelian.multiplication N).left (A.abelian.multiplication N).w A.graphBundle
    A.graphBundle_isAmple_overAlgClosed hd
    (A.graphBundle_multiplication_iso N).some
    (fun L => A.abelian.fullLevel_multiplication_lineBundleUnit_splitMono A.level hunit L) m hm q

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
