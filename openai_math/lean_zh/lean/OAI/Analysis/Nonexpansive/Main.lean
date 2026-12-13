import OAI.Analysis.Nonexpansive.OriginalNorm
import OAI.Analysis.Nonexpansive.Reduction
import OAI.Analysis.Nonexpansive.NormalizedContradiction
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

/-!
# 原范数下的不动点

从反例出发作归约，构造出具体的归一化极小数据。
再结合自适应树、有限切换见证以及整个球上的分支论证，
从这些数据导出矛盾。对外给出的命题使用原实 Banach 空间上
给定的范数，涵盖零空间及不可分空间的情形。
-/

noncomputable section

namespace ReflexiveFixedPoints

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- 实自反 Banach 空间在给定范数下具有非扩张映射不动点性质。
这里的自反性指到连续双对偶空间的典范映射是满射。 -/
theorem hasNonexpansiveFixedPointProperty_of_canonicallyReflexive
    (hX : CanonicallyReflexive X) : HasNonexpansiveFixedPointProperty X := by
  intro C hne hclosed hbounded hconvex F hF
  by_contra hnone
  have hno : ∀ x : C, F x ≠ x := by
    intro x hx
    exact hnone ⟨x, hx⟩
  obtain ⟨D⟩ := exists_normalizedMinimalData_of_counterexample
    hX hne hclosed hbounded hconvex F
    ((nonexpansiveOn_iff_lipschitzWith_one C F).mp hF) hno
  exact normalizedMinimalData_false D

/-- 非空有界闭凸集上的每个非扩张自映射都确有一个不动点，
其中非扩张性按原来的范数表述。 -/
theorem exists_fixedPoint_of_canonicallyReflexive
    (hX : CanonicallyReflexive X) (C : Set X)
    (hne : C.Nonempty) (hclosed : IsClosed C)
    (hbounded : Bornology.IsBounded C) (hconvex : Convex ℝ C)
    (F : C → C)
    (hF : ∀ a b : C, ‖(F a : X) - (F b : X)‖ ≤ ‖(a : X) - (b : X)‖) :
    ∃ a : C, F a = a :=
  hasNonexpansiveFixedPointProperty_of_canonicallyReflexive hX
    C hne hclosed hbounded hconvex F hF

/-- 等价的度量表述中，Lipschitz 常数为一。 -/
theorem exists_fixedPoint_of_lipschitzWith_one
    (hX : CanonicallyReflexive X) (C : Set X)
    (hne : C.Nonempty) (hclosed : IsClosed C)
    (hbounded : Bornology.IsBounded C) (hconvex : Convex ℝ C)
    (F : C → C) (hF : LipschitzWith 1 F) :
    ∃ a : C, F a = a :=
  exists_fixedPoint_of_canonicallyReflexive hX C hne hclosed hbounded hconvex
    F ((nonexpansiveOn_iff_lipschitzWith_one C F).mpr hF)

/-- 用环境空间上的映射表述时，结论断言存在一个属于给定集合的点，
它满足原映射的不动点方程。 -/
theorem exists_ambient_fixedPoint_of_canonicallyReflexive
    (hX : CanonicallyReflexive X) (C : Set X)
    (hne : C.Nonempty) (hclosed : IsClosed C)
    (hbounded : Bornology.IsBounded C) (hconvex : Convex ℝ C)
    (F : X → X) (hmap : Set.MapsTo F C C)
    (hF : ∀ a ∈ C, ∀ b ∈ C, ‖F a - F b‖ ≤ ‖a - b‖) :
    ∃ a ∈ C, F a = a :=
  ambient_fixedPoint_of_property
    (hasNonexpansiveFixedPointProperty_of_canonicallyReflexive hX)
    C hne hclosed hbounded hconvex F hmap hF

end ReflexiveFixedPoints

end

end OAI
