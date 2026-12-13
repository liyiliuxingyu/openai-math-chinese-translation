import OAI.AlgebraicGeometry.PlaneCurves.FixedCurveSections
import OAI.AlgebraicGeometry.PlaneCurves.FullTarget
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 复平面上甚一般点构型的 Nagata 不等式以及齐次坐标表述与有效代数循环表述的等价性
-/

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry Nagata.W16
open scoped BigOperators

/-- 对实际的非零有效曲线循环同时成立的完整严格不等式。
不要求点数为完全平方数或各点重数相等，也不对次数或约化性附加限制。 -/
def FullNagataCurves : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ C : EffectivePlaneCurve, ∀ m : Fin r → ℕ,
          (∀ i, curveMultiplicityAtLeast C (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (curveDegree C : ℝ) * Real.sqrt (r : ℝ)

/-- 两种完整表述使用完全相同的例外集之并，使结论能同时成立。
证明利用已证的循环对应关系传递次数和所有局部阶数。 -/
theorem fullNagata_iff_effectiveCurves : Nagata.FullNagata ↔ FullNagataCurves := by
  constructor
  · intro h r hr
    obtain ⟨E, hclosed, hnonempty, hbound⟩ := h r hr
    refine ⟨E, hclosed, hnonempty, ?_⟩
    intro p hp C m hm
    exact hbound p hp (curveDegree C) (curveDegree_pos C)
      (curveEquation C) (curveEquation_nonzero C) (curveEquation_homogeneous C) m hm
  · intro h r hr
    obtain ⟨E, hclosed, hnonempty, hbound⟩ := h r hr
    refine ⟨E, hclosed, hnonempty, ?_⟩
    intro p hp d hd F hF hhom m hm
    let form : NonzeroHomogeneousForm d := ⟨F, hhom, hF⟩
    let C := curveOfForm form hd
    have hcycle : Nagata.Workers.W30.equationIdealCycle F = C.val :=
      (curveOfForm_cycle form hd).symm
    have hmult : ∀ i, curveMultiplicityAtLeast C (p.val i) (m i) := by
      intro i
      exact (curveMultiplicityAtLeast_iff_equation C hF hcycle (p.val i) (m i)).mpr (hm i)
    have hb := hbound p hp C m hmult
    simpa only [C, curveOfForm_degree] using hb

end Nagata.Workers.W10

end
end

section

noncomputable section
namespace Nagata.Workers.W10
open Nagata.ProjectiveGeometry
open scoped BigOperators

/-- 同一个例外集之并适用于每条实际的有效曲线以及各分量
无须相等的所有非负重数向量。结论覆盖所有正次数，也包括可约曲线
以及带重分支的曲线。 -/
def FullNagataEffectiveCurves : Prop :=
  ∀ r : ℕ, 10 ≤ r →
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ C : EffectivePlaneCurve, ∀ m : Fin r → ℕ,
          (∀ i, m i ≤ Nagata.W15.curveOrdinaryMultiplicity C (p.val i)) →
          (∑ i, (m i : ℝ)) < (curveDegree C : ℝ) * Real.sqrt (r : ℝ)

theorem fullNagataCurves_iff_ordinary : FullNagataCurves ↔ FullNagataEffectiveCurves := by
  unfold FullNagataCurves FullNagataEffectiveCurves
  simp only [Nagata.W15.curveMultiplicityAtLeast_iff_le_ordinaryMultiplicity]

theorem fullNagata_iff_genuineEffectiveCurves :
    Nagata.FullNagata ↔ FullNagataEffectiveCurves :=
  fullNagata_iff_effectiveCurves.trans fullNagataCurves_iff_ordinary

end Nagata.Workers.W10

end
end

section

/-!
# 完整的 Nagata 定理的最终源码整合
-/
noncomputable section
namespace Nagata.W13

/-- 保持原样的完整坐标表述适用于所有满足 `r≥10` 的完全平方数和非平方数、
所有正次数及各分量无须相等的所有非负重数向量。
结论已无须以几何构造或普遍排除条件为前提。 -/
theorem nagata_full : Nagata.FullNagata := by
  apply fullNagata_of_genuine_source_construction
  intro r hr _hns d m _hd _hm _hlow _hupp hU
    n _delta x _hn _hdelta _hdeltahalf hxinj hxbounds _hxsum
    _hfirst _hsecond _hnonempty
  exact CoefficientSpaces.source_fixed_scaled_construction
    (le_trans (by decide : 9 ≤ 10) hr) hU n x hxinj hxbounds
    (3 * (Real.sqrt r - 3))

/-- 对非零平面齐次方程，用普通重数的数值给出完整表述，
保留了相同的同时量化方式。 -/
theorem nagata_full_ordinary : FullNagataOrdinary :=
  fullNagata_iff_ordinary.mp nagata_full

/-- 对非零方程按非零标量倍关系划分所得的等价类，用普通重数的数值给出
完整表述，并保留可约和非约化结构。 -/
theorem nagata_full_classOrdinary : FullNagataClassOrdinary :=
  fullNagata_iff_classOrdinary.mp nagata_full

/-- 对实际的非零有效平面曲线循环成立的完整严格定理，
其中采用循环本身的次数和普通重数的数值。 -/
theorem nagata_full_effectiveCurves : Workers.W10.FullNagataEffectiveCurves :=
  Workers.W10.fullNagata_iff_genuineEffectiveCurves.mp nagata_full

end Nagata.W13

end
end

section

/-!
# 复平面上任意多个甚一般点的 Nagata 猜想

下文的有效曲线是由平面齐次素理想构成的非零有限代数循环。
其次数和局部普通重数不依赖于表示该循环的方程。
重复出现的分支保留其系数。
已证明坐标表述与该表述等价。
-/
noncomputable section
namespace Nagata
open ProjectiveGeometry
open scoped BigOperators

/-- 取可数多个真闭集之并为例外集，即可同时处理所有非零有效平面曲线
以及各分量无须相等的所有非负重数向量。 -/
theorem nagata_conjecture :
    ∀ r : ℕ, 10 ≤ r →
      ∃ E : ℕ → Set (OrderedDistinctPoints r),
        (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
        (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
        ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
          ∀ C : Workers.W10.EffectivePlaneCurve, ∀ m : Fin r → ℕ,
            (∀ i, m i ≤ W15.curveOrdinaryMultiplicity C (p.val i)) →
            (∑ i, (m i : ℝ)) <
              (Workers.W10.curveDegree C : ℝ) * Real.sqrt (r : ℝ) :=
  W13.nagata_full_effectiveCurves

/-- 原始的完整坐标表述，涵盖每个次数 d≥1、
所有非零齐次方程和所有非负重数界。 -/
theorem nagata_conjecture_coordinates : FullNagata := W13.nagata_full

end Nagata

end
end

end OAI
