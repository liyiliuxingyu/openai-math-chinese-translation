import Mathlib
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
namespace OAI

noncomputable section

universe level

namespace RelativeGeneration

variable {Hilbert : Type level} [NormedAddCommGroup Hilbert]
  [InnerProductSpace ℂ Hilbert] [CompleteSpace Hilbert]

/-- 具体含幺星子代数在弱算子拓扑下的闭性。 -/
def WOTClosed (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)) : Prop :=
  IsClosed {operator : Hilbert →WOT[ℂ] Hilbert | operator.toCLM ∈ algebra}

/-- 由一组算子生成的弱闭含幺星代数。 -/
def wstar (operators : Set (Hilbert →L[ℂ] Hilbert)) :
    StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert) :=
  sInf {algebra | WOTClosed algebra ∧ operators ⊆ algebra}

/-- 非零、弱闭、有限、无极小投影且中心仅由标量组成的代数。 -/
structure IsII1Factor (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)) : Prop where
  nonzero : (0 : Hilbert →L[ℂ] Hilbert) ≠ 1
  weaklyClosed : WOTClosed algebra
  factor : ∀ element : algebra, (∀ other : algebra, other * element = element * other) →
    ∃ scalar : ℂ, element = algebraMap ℂ algebra scalar
  finite : ∀ isometry : algebra, star isometry * isometry = 1 → isometry * star isometry = 1
  diffuse : ∀ projection : algebra, IsStarProjection projection → projection ≠ 0 →
    ∃ subprojection : algebra, IsStarProjection subprojection ∧ subprojection ≠ 0 ∧
      subprojection ≠ projection ∧ projection * subprojection = subprojection ∧
      subprojection * projection = subprojection

/-- 与原代数处于同一类型宇宙的可分 Banach 预对偶空间，采用共轭线性对偶的约定。
这并不要求 Hilbert 空间表示或算子范数拓扑具有可分性。 -/
def HasSeparablePredual (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)) : Prop :=
  ∃ (Banach : Type level) (_ : NormedAddCommGroup Banach) (_ : NormedSpace ℂ Banach)
    (_ : CompleteSpace Banach) (_ : TopologicalSpace.SeparableSpace Banach),
    Nonempty (StrongDual ℂ Banach ≃ₗᵢ⋆[ℂ] algebra)

/-- 超弱拓扑由绝对可和的向量泛函级数生成。 -/
abbrev ultraweakTopology (Hilbert : Type level) [NormedAddCommGroup Hilbert]
    [InnerProductSpace ℂ Hilbert] [CompleteSpace Hilbert] :
    TopologicalSpace (Hilbert →L[ℂ] Hilbert) :=
  ⨅ (left : ℕ → Hilbert) (right : ℕ → Hilbert)
    (_ : Summable (fun index => ‖left index‖ * ‖right index‖)),
    TopologicalSpace.induced
      (fun operator : Hilbert →L[ℂ] Hilbert =>
        ∑' index, inner ℂ (left index) (operator (right index))) inferInstance

/-- 具体代数赋予诱导的超弱拓扑。 -/
abbrev algebraUltraweakTopology (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)) :
    TopologicalSpace algebra :=
  TopologicalSpace.induced (fun operator : algebra => (operator : Hilbert →L[ℂ] Hilbert))
    (ultraweakTopology Hilbert)

/-- 忠实、正规且归一化的迹。这里不对包含关系添加额外假设。 -/
structure IsNormalizedTrace (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert))
    (trace : algebra →L[ℂ] ℂ) : Prop where
  normalized : trace 1 = 1
  positive : ∀ element : algebra, 0 ≤ (trace (star element * element)).re
  star_preserving : ∀ element : algebra, trace (star element) = star (trace element)
  tracial : ∀ left right : algebra, trace (left * right) = trace (right * left)
  faithful : ∀ element : algebra, trace (star element * element) = 0 → element = 0
  normal : @Continuous algebra ℂ (algebraUltraweakTopology algebra) inferInstance trace

/-- 原代数中的酉元之间由归一化迹给出的二范数距离。 -/
def traceDistance (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert))
    (trace : algebra →L[ℂ] ℂ) (left right : unitary algebra) : ℝ :=
  Real.sqrt (trace (star ((left : algebra) - (right : algebra)) *
    ((left : algebra) - (right : algebra)))).re

/-- 由迹二范数距离球生成的拓扑，区别于从算子范数拓扑继承的子空间拓扑。 -/
abbrev traceTopology (algebra : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert))
    (trace : algebra →L[ℂ] ℂ) : TopologicalSpace (unitary algebra) :=
  TopologicalSpace.generateFrom {ball | ∃ center : unitary algebra, ∃ radius : ℝ,
    0 < radius ∧ ball = {point | traceDistance algebra trace center point < radius}}

/-- 原酉群中所有相对生成元组成的集合。 -/
def relativeGeneratorLocus (small large : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)) :
    Set (unitary large) :=
  {element | wstar ((small : Set (Hilbert →L[ℂ] Hilbert)) ∪
    {((element : large) : Hilbert →L[ℂ] Hilbert)}) = large}

/-- 对具体的 II₁ 型因子之间的每个不可约包含，只要较大的因子有可分预对偶，
则在归一化迹的二范数拓扑下，全体相对生成元就构成稠密的 Gδ 集。
此处断言存在归一化的忠实正规迹，且不额外假定表示、输运、
循环性或扰动方面的任何条件。 -/
def MainTarget : Prop :=
  ∀ (Hilbert : Type level) [NormedAddCommGroup Hilbert] [InnerProductSpace ℂ Hilbert]
    [CompleteSpace Hilbert] (small large : StarSubalgebra ℂ (Hilbert →L[ℂ] Hilbert)),
    IsII1Factor small → IsII1Factor large → ∀ inclusion : small ≤ large,
      (∀ element : large,
        (∀ member : small, StarSubalgebra.inclusion inclusion member * element =
          element * StarSubalgebra.inclusion inclusion member) →
        ∃ scalar : ℂ, element = algebraMap ℂ large scalar) →
      HasSeparablePredual large →
      ∃ trace : large →L[ℂ] ℂ, IsNormalizedTrace large trace ∧
        @IsGδ (unitary large) (traceTopology large trace) (relativeGeneratorLocus small large) ∧
        @Dense (unitary large) (traceTopology large trace) (relativeGeneratorLocus small large)

theorem main_theorem : MainTarget.{level} := by
  sorry

end RelativeGeneration

end

end OAI
