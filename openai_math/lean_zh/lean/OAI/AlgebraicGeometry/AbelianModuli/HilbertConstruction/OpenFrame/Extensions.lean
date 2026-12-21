import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Common.DegreeChartExtensions
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 延拓 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-! 实际仿射开子集的有限族上的同次延拓。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u v

variable {Y : Scheme.{u}} {L : Y.Modules}

/-- 对有限个带标架的仿射开集，可在同一个正次数上取到局部分子。 -/
theorem OpenFrame.Extensions.affine_open_common_extension {ι : Type v} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (frames : ∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj L ≅
      Line.Bundles.structureModule (U i).toScheme))
    (s : Line.Bundles.structureModule Y ⟶ L) (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    ∃ (n : ℕ) (_ : 0 < n)
      (t : ∀ i, Line.Bundles.structureModule (U i).toScheme ⟶
        (Scheme.Modules.pullback (U i).ι).obj (TensorPower.PowerSheaf.tensorPowerModule L n)),
      ∀ i, Common.DegreeChartExtensions.ChartPowerExtends (U i).ι s r n (t i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hlocal (i : ι) := @Uniform.AffineChartExtension.affine_chart_section_extension_eventually (U i).toScheme Y
    (U i).ι inferInstance L (hU i) (frames i).some.inv inferInstance s
      ((NonvanishingRestrictionMap.sectionNonvanishingMap (U i).ι s).appTop r)
  choose n _hn h using hlocal
  let m := Finset.univ.sup n + 1
  have hm (i : ι) : n i ≤ m :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (Nat.le_succ _)
  choose t ht using fun i => h i m (hm i)
  exact ⟨m, Nat.zero_lt_succ _, t, ht⟩

/-- 拟紧线丛有有限的仿射标架覆盖，且在该覆盖上
有同次的坐标卡延拓。 -/
theorem Line.Bundles.LineBundle.exists_common_degree_open_extensions (L : Line.Bundles.LineBundle Y) [CompactSpace Y]
    (s : Line.Bundles.structureModule Y ⟶ L.sheaf) (r : Γ((Ample.LineBundles.sectionNonvanishing s).toScheme, ⊤)) :
    ∃ (k : ℕ) (U : Fin k → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj L.sheaf ≅
        Line.Bundles.structureModule (U i).toScheme)) ∧
      (∀ y : Y, ∃ i, y ∈ U i) ∧
      ∃ (n : ℕ) (_ : 0 < n)
        (t : ∀ i, Line.Bundles.structureModule (U i).toScheme ⟶
          (Scheme.Modules.pullback (U i).ι).obj (TensorPower.PowerSheaf.tensorPowerModule L.sheaf n)),
        ∀ i, Common.DegreeChartExtensions.ChartPowerExtends (U i).ι s r n (t i) := by
  obtain ⟨k, U, hU, frames, cover⟩ := L.exists_finite_affine_frames
  exact ⟨k, U, hU, frames, cover, OpenFrame.Extensions.affine_open_common_extension U hU frames s r⟩

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
