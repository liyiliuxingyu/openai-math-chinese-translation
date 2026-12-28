/-
源自 AINTLIB 的下列文件
  projects/ModularCurves/ModularCurves/ForMathlib/TotalComplexUpNatHorizontalEdgeHigher.lean
上游 AINTLIB 仓库采用 Apache 2.0 许可证。
本文件已经修改。
-/
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.Row
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.PositiveCycleHomology
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
/-! # 同调映射的满射性 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.HomologySurjectivity

noncomputable section

/-! 水平边缘映射在每个正次数的同调上都是满射。 -/

open _root_.CategoryTheory _root_.CategoryTheory.Limits

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Positive.PositiveCycleHomology.TotalComplex.CycleHomology

universe u

variable (K : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ))
    [K.HasTotal (.up ℕ)]

/-- 增广行的正合性使水平边缘映射在实际总复形的
每个正次数同调群上都是满射。 -/
theorem horizontal_edge_homology_surjective
    (A : CochainComplex AddCommGrpCat.{u} ℕ)
    (e : ∀ q, A.X q ⟶ (K.X q).X 0)
    (he : ∀ q q', (ComplexShape.up ℕ).Rel q q' →
      e q ≫ (K.d q q').f 0 = A.d q q' ≫ e q')
    (w : ∀ q, e q ≫ (K.X q).d 0 1 = 0)
    (haug : ∀ q, (ShortComplex.mk (e q) ((K.X q).d 0 1) (w q)).Exact)
    (hmono : ∀ q, Mono (e q)) (hrows : CycleNormalization.RowsExact K) (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap
      (HorizontalEdge.totalUpNatHorizontalEdge K A e he w) (n + 1)) := by
  let T := K.total (.up ℕ)
  let edge := HorizontalEdge.totalUpNatHorizontalEdge K A e he w
  intro ξ
  have hπ : Function.Surjective (T.homologyπ (n + 1)) :=
    (AddCommGrpCat.epi_iff_surjective (T.homologyπ (n + 1))).mp inferInstance
  obtain ⟨xc, rfl⟩ := hπ ξ
  let x : T.X (n + 1) := T.iCycles (n + 1) xc
  have hx : T.d (n + 1) (n + 2) x = 0 := by
    have h := congrArg (fun g => g xc) (T.iCycles_d (n + 1) (n + 2))
    simpa only [x, ConcreteCategory.comp_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply] using h
  obtain ⟨a, ha, z, haz⟩ := Row.exists_horizontal_cycle_lift K A e he w haug hmono hrows n x hx
  have hedgeCycle : T.d (n + 1) (n + 2) (edge.f (n + 1) a) = 0 := by
    have h := congrArg (fun g => g a) (edge.comm (n + 1) (n + 2))
    simpa only [ConcreteCategory.comp_apply, ha, map_zero] using h
  have hdiff : x - edge.f (n + 1) a = T.d n (n + 1) z := by
    change x - (HorizontalEdge.totalUpNatHorizontalEdge K A e he w).f (n + 1) a = _
    rw [haz]
    abel
  have hxc : Positive.PositiveCycleHomology.TotalComplex.CycleHomology.abCyclesMk n T x hx = xc := by
    apply (AddCommGrpCat.mono_iff_injective (T.iCycles (n + 1))).mp inferInstance
    simp only [Positive.PositiveCycleHomology.TotalComplex.CycleHomology.i_abCyclesMk, x]
  refine ⟨A.homologyπ (n + 1) (Positive.PositiveCycleHomology.TotalComplex.CycleHomology.abCyclesMk n A a ha), ?_⟩
  calc
    HomologicalComplex.homologyMap edge (n + 1)
        (A.homologyπ (n + 1) (Positive.PositiveCycleHomology.TotalComplex.CycleHomology.abCyclesMk n A a ha)) =
        T.homologyπ (n + 1) (Positive.PositiveCycleHomology.TotalComplex.CycleHomology.abCyclesMk n T (edge.f (n + 1) a) hedgeCycle) :=
      Positive.PositiveCycleHomology.TotalComplex.CycleHomology.homologyMap_abCyclesMk n edge a ha hedgeCycle
    _ = T.homologyπ (n + 1) (Positive.PositiveCycleHomology.TotalComplex.CycleHomology.abCyclesMk n T x hx) :=
      (Positive.PositiveCycleHomology.TotalComplex.CycleHomology.homologyπ_cyclesMk_eq_of_sub_eq_boundary n T x (edge.f (n + 1) a) hx
        hedgeCycle z hdiff).symm
    _ = T.homologyπ (n + 1) xc := by rw [hxc]

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TotalComplex.HomologySurjectivity
