import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.LevelParameter
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Balanced.FramePointBaseChange
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 标记点的自然性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.MarkedPointNaturality.StableHilbertLevel

noncomputable section

/-! 稳定 Hilbert 坐标片的指定标记只依赖于其实际构型点，
在任意测试概形拉回后也如此。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
universe u

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {n m : ℕ}
    (i : Fin m) (j : Stable.BalancedFrameIndex.StableBalancedFrameIndex.{u} (n + 1) m)
    (D : ℕ) (P : Polynomial ℚ)
    (hP : HilbertScheme.Presentations.BoundedHilbert.DegreeLocus.GradedHilbert.RankProfileRealizes.{u} n D (HilbertScheme.Presentations.Polynomial.DegreeRankProfile.GradedHilbert.polynomialDegreeRankProfile.{u} n D P) P)
    (g : ℕ) (Pm Pi : Polynomial ℚ) (N : ℕ) [NeZero N]

theorem markedPoint_eq_baseChange (k : Fin m) :
    LevelParameter.StableHilbertLevel.markedPoint R i j D P hP g Pm Pi N k =
      Projective.SectionBaseChange.projectiveSectionBaseChange
        (Balanced.FrameChartProjectivePoints.balancedFrameChartUniversalPoint R i j.frame j.additional j.coordinate j.exponent
          j.complement j.balanced j.complete k)
        (LevelParameter.StableHilbertLevel.toCoefficientChart R i j D P hP g Pm Pi N).left :=
  (Balanced.FramePointBaseChange.balancedFrameChartUniversalPoint_baseChange R i j.frame j.additional j.coordinate j.exponent
    j.complement j.balanced j.complete (LevelParameter.StableHilbertLevel.toCoefficientChart R i j D P hP g Pm Pi N).left k).symm

theorem markedPoint_baseChange_eq_of_toChart_eq
    {T : Over (Spec (.of R))}
    (a b : T ⟶ LevelParameter.StableHilbertLevel.base R i j D P hP g Pm Pi N)
    (h : a ≫ LevelParameter.StableHilbertLevel.toChart R i j D P hP g Pm Pi N = b ≫ LevelParameter.StableHilbertLevel.toChart R i j D P hP g Pm Pi N)
    (k : Fin m) :
    Projective.SectionBaseChange.projectiveSectionBaseChange (LevelParameter.StableHilbertLevel.markedPoint R i j D P hP g Pm Pi N k) a.left =
      Projective.SectionBaseChange.projectiveSectionBaseChange (LevelParameter.StableHilbertLevel.markedPoint R i j D P hP g Pm Pi N k) b.left := by
  let q := Stable.ConfigurationLocus.stableConfigurationHilbertRankInclusion R i j D P ≫
    Stable.ConfigurationPolynomialRankLocus.stableConfigurationPolynomialRankInclusion R i j D (Stable.ConfigurationLocus.configurationHilbertRank D P)
  have hq : a ≫ LevelParameter.StableHilbertLevel.toCoefficientChart R i j D P hP g Pm Pi N =
      b ≫ LevelParameter.StableHilbertLevel.toCoefficientChart R i j D P hP g Pm Pi N :=
    (Category.assoc a (LevelParameter.StableHilbertLevel.toChart R i j D P hP g Pm Pi N) q).symm.trans
      ((congrArg (fun z => z ≫ q) h).trans
        (Category.assoc b (LevelParameter.StableHilbertLevel.toChart R i j D P hP g Pm Pi N) q))
  let s := Balanced.FrameChartProjectivePoints.balancedFrameChartUniversalPoint R i j.frame j.additional j.coordinate j.exponent
    j.complement j.balanced j.complete k
  have he := markedPoint_eq_baseChange R i j D P hP g Pm Pi N k
  exact (congrArg (fun z => Projective.SectionBaseChange.projectiveSectionBaseChange z a.left) he).trans
    ((Projective.SectionBaseChange.projectiveSectionBaseChange_eq_of_comp_eq s
      (LevelParameter.StableHilbertLevel.toCoefficientChart R i j D P hP g Pm Pi N).left a.left b.left
      (congrArg Over.Hom.left hq)).trans
      (congrArg (fun z => Projective.SectionBaseChange.projectiveSectionBaseChange z b.left) he).symm)

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.StableHilbert.MarkedPointNaturality.StableHilbertLevel
